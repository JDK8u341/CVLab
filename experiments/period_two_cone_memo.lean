import CVLab.PeriodTwoFrontierPreimage

open CVLab CVLab.PeriodicColumns CVLab.PeriodicColumns.ReceiverPreimage
open CVLab.PeriodicColumns.ConeMemo (Cache RowValue)

private def sameProgram (a b : Option FrontierProgram) : Bool :=
  match a,b with
  | none,none => true
  | some a,some b => a.pins == b.pins && a.witness.toList == b.witness.toList
  | _,_ => false

private def pattern (row : Int) (lane : Fin 2) : Bool :=
  let bit := (row*row*row+29*row+73*(lane.val : Int)+197)%257
  bit < 103

private def checkPackedReuse : Bool :=
  let first : Signal 1 := fun row lane => -1 ≤ row && row ≤ 1 && lane.val == 0
  let offset : Int := (2 : Int)^160
  let translated : Signal 1 := fun row lane => first (row-offset) lane
  let changed : Signal 1 := fun row lane => row != offset && translated row lane
  let (a,afterA) := (Cache.empty 16).readRow first 0 1
  let (b,afterB) := afterA.readRow translated offset 1
  let (c,afterC) := afterB.readRow changed offset 1
  a == (true,true) && b == a && c == (false,false) &&
    afterA.entries == 1 && afterB.entries == 1 && afterC.entries == 2 &&
    afterB.statistics.hits == 1 &&
    c.at 0 == step highLife (place changed) (0,offset) &&
    c.at 1 == step highLife (place changed) (1,offset)

private def checkWindows : IO Unit := do
  let requests : List (Int × Nat) := (List.range 24).map fun (j : Nat) => ((j : Int)-12,12)
  let (coldResults,cold) := (Cache.empty 0).readRows pattern requests
  let (results,warm) := (Cache.empty 4096).readRows pattern requests
  let reference := runBand (encoding true) 24 12 (crop (-24) (expandedHeight 24 12) pattern)
  let expected := (List.finRange 24).map fun row => (reference[row][0],reference[row][1])
  unless results == expected && results == coldResults &&
    cold.entries == 0 && cold.statistics.bandFallbacks == 24 && cold.statistics.rowUpdates == 3456 &&
    warm.statistics.bandFallbacks == 0 && warm.statistics.rowUpdates == 404 && warm.statistics.hits > 0 do
    throw (IO.userError "overlapping read windows gave the wrong rows or work counts")
  let sample : List (Int × Nat) := [(-4,4),(-5,2),(-3,2),(1,1),(1,0)]
  let (limited,after) := (Cache.empty 3).readRows pattern sample
  unless limited == sample.map (fun (y,age) =>
    let plane := evolve highLife age (place pattern)
    (plane (0,y),plane (1,y))) && after.entries == 3 && after.statistics.bandFallbacks > 0 do
    throw (IO.userError "capacity fallback gave a wrong planar read")
  IO.println s!"24 overlapping age-12 rows: {cold.statistics.rowUpdates} to {warm.statistics.rowUpdates} row updates, {warm.statistics.hits} hits, {warm.entries} stored rows."

private def wordFor (mask : Nat) : List (List (Reading 0)) :=
  [[⟨0,0,0,mask.testBit 0⟩,⟨0,1,1,mask.testBit 1⟩],
    [⟨0,0,0,mask.testBit 2⟩,⟨0,1,0,mask.testBit 3⟩,⟨0,0,1,mask.testBit 4⟩,⟨0,1,1,mask.testBit 5⟩]]

private def checkReusedSolver : IO Unit := do
  let mut cache := Cache.empty 128
  let mut keyedCache := Cache.empty 128
  let mut found := 0
  for mask in List.range 64 do
    let word := wordFor mask
    let (memo,updated) := compileMemoFrontier cache (-1) word
    let keyed := compileKeyedFrontier keyedCache (-1) word
    unless sameProgram memo (compileOrderedFrontier (-1) word) && sameProgram keyed.program memo &&
        updated.statistics.rowUpdates == keyed.cache.statistics.rowUpdates &&
        updated.statistics.hits == keyed.cache.statistics.hits do
      throw (IO.userError s!"memo solver changed the witness for target mask {mask}")
    cache := updated
    keyedCache := keyed.cache
    if memo.isSome then found := found+1
  unless found == 49 && cache.statistics.hits > 0 && cache.entries ≤ 128 do
    throw (IO.userError "reused search cache changed admission")
  let contradictory : List (List (Reading 15)) := [[⟨0,0,0,true⟩,⟨0,0,0,false⟩,⟨0,1,16,true⟩]]
  let (rejected,after) := compileMemoFrontier (Cache.empty 1) 0 contradictory
  let keyed := compileKeyedFrontier (Cache.empty 1) 0 contradictory
  unless rejected.isNone && after.statistics.rowUpdates == 0 && keyed.program.isNone &&
      keyed.work.checked == 2 && keyed.work.materialized == 1 do
    throw (IO.userError "contradictory pins did not stop before a large unconstrained cone")
  IO.println s!"Reused the same cache across 64 target masks and recovered all 49 original witnesses ({cache.statistics.hits} cache hits)."

private def ageTwoWord : List (List (Reading 7)) :=
  [(List.finRange 8).map fun row =>
    ⟨row,0,2,evolve highLife 2 (place pattern) (0,(-8 : Int)+row.val)⟩]

private def compareSearch (timed : Bool) : IO Unit := do
  let word := ageTwoWord
  let start ← IO.monoNanosNow
  let (coldResult,cold) := compileMemoFrontier (Cache.empty 0) (-1) word
  let middle ← IO.monoNanosNow
  let (memoResult,memo) := compileMemoFrontier (Cache.empty 2048) (-1) word
  let finish ← IO.monoNanosNow
  let keyed := compileKeyedFrontier (Cache.empty 2048) (-1) word
  let finishKeyed ← IO.monoNanosNow
  let some witness := memoResult | throw (IO.userError "missing joint age-two witness")
  let future := evolve highLife 2 witness.decode
  unless sameProgram coldResult memoResult && sameProgram memoResult keyed.program &&
    word.all (fun block => block.all (fun q => future (0,(-8 : Int)+q.row.val) == q.value)) &&
    memo.statistics.rowUpdates < cold.statistics.rowUpdates && memo.statistics.bandFallbacks == 0 &&
    keyed.cache.statistics.rowUpdates == memo.statistics.rowUpdates && keyed.cache.statistics.hits == memo.statistics.hits &&
    orderedFrontierProfile (-1) word == [(0,10)] ++ List.replicate 7 (8,2) &&
    keyed.work.checked == 6868 && keyed.work.materialized == 4048 do
    throw (IO.userError "memo changed the joint witness or failed to reduce local work")
  IO.println s!"Eight coupled age-two requests: {cold.statistics.rowUpdates} to {memo.statistics.rowUpdates} row updates, {memo.statistics.hits} hits, {memo.entries} stored rows."
  IO.println s!"Routed solver checked {keyed.work.checked} assignments and built {keyed.work.materialized} candidate witnesses."
  if timed then
    let startOriginal ← IO.monoNanosNow
    let original := compileOrderedFrontier (-1) word
    let finishOriginal ← IO.monoNanosNow
    unless sameProgram original memoResult do
      throw (IO.userError "memoized compilation disagreed with plain row-ordered search")
    IO.println s!"Compiler with band fallback {middle-start} ns, with memoization {finish-middle} ns, with routing {finishKeyed-finish} ns, original {finishOriginal-startOriginal} ns."

private def time (run : Unit → α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let result := run ()
  let finish ← IO.monoNanosNow
  return (result,finish-start)

private def benchmarkRouting : IO Unit := do
  let word := ageTwoWord
  for trial in List.range 4 do
    let base := (-1 : Int)-(trial : Int)
    let memo := fun () => (compileMemoFrontier (Cache.empty 2048) base word).1
    let routed := fun () => (compileKeyedFrontier (Cache.empty 2048) base word).program
    let ((old,oldTime),(new,newTime)) ← if trial%2 == 0 then do
        let plain ← time memo
        let staged ← time routed
        pure (plain,staged)
      else do
        let staged ← time routed
        let plain ← time memo
        pure (plain,staged)
    unless old.isSome && sameProgram old new do
      throw (IO.userError "timed runs did not return the same witness")
    IO.println s!"Trial {trial+1}: memo {oldTime} ns, memo with routing {newTime} ns."

def main (args : List String) : IO Unit := do
  if args == ["routing"] then
    benchmarkRouting
    return
  if args == ["benchmark"] then
    compareSearch true
    return
  unless checkPackedReuse do
    throw (IO.userError "same translated cone failed to hit or an edited cone reused the wrong row")
  checkWindows
  checkReusedSolver
  compareSearch false
