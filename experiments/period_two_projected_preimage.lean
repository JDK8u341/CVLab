import CVLab.PeriodTwoFrontierPreimage
import CVLab.PeriodTwoReceiverConflict

open CVLab CVLab.PeriodicColumns CVLab.PeriodicColumns.ReceiverPreimage

private def requested (mask : Nat) : List (List (Reading 0)) :=
  [[⟨0,0,0,mask.testBit 0⟩,⟨0,1,1,mask.testBit 1⟩],
   [⟨0,0,0,mask.testBit 2⟩,⟨0,1,0,mask.testBit 3⟩,⟨0,0,1,mask.testBit 4⟩,⟨0,1,1,mask.testBit 5⟩]]

private def profile (seed : Config) : Nat :=
  let later := step highLife seed
  let bits := #[seed (0,-1),later (1,-1),seed (0,0),seed (1,0),later (0,0),later (1,0)]
  packBits (fun i => bits[i]?.getD false) 0 6

private def checkProfiles : Bool :=
  (List.range 64).all fun mask =>
    let word := requested mask
    let baseline := (compile 0 (-1) word).isSome
    let projected := match compileProjected 0 (-1) word with
      | none => !baseline
      | some program => baseline && profile program.decode == mask
    let frontier := match compileFrontier (-1) word with
      | none => !baseline
      | some program => baseline && profile program.decode == mask
    let ordered := match compileOrderedFrontier (-1) word with
      | none => !baseline
      | some program => baseline && profile program.decode == mask
    projected && frontier && ordered

set_option exponentiation.threshold 1024 in
private def hugeHeight : Bool :=
  let k : Nat := 2^400-1
  let high : Fin (k+1) := ⟨k,Nat.lt_succ_self k⟩
  let upper : Reading k := ⟨high,0,1,true⟩
  let lower : Reading k := ⟨0,1,1,true⟩
  let fixed : Reading k := ⟨0,0,0,true⟩
  let word := [[upper,fixed],[lower]]
  let check (seed : Config) :=
    let next := step highLife seed
    next (0,-1) && next (1,0) && seed (0,-((k+1 : Nat) : Int)) && !(seed (0,-100))
  supportSizes k (-1) word == [0,4,4,0] &&
    ((compileProjected k (-1) word).map fun p => check p.decode).getD false &&
    ((compileFrontier (-1) word).map fun p => check p.decode).getD false &&
    ((compileOrderedFrontier (-1) word).map fun p => check p.decode).getD false &&
    (((compileKeyedFrontier (ConeMemo.Cache.empty 128) (-1) word).program).map fun p => check p.decode).getD false

private def pattern : Nat := 0xe8e5b393d

private def ageEightPins (start : Nat) (count : Nat) : List (Reading 7) :=
  (List.finRange 8).flatMap fun row =>
    (List.finRange 2).filterMap fun lane =>
      let ordinal := 2*(start+row.val)+lane.val
      if row.val < count && ordinal != 8 && ordinal != 25 then some ⟨row,lane,0,pattern.testBit ordinal⟩
      else none

private def ageEight (mask : Nat) : List (List (Reading 7)) :=
  [ageEightPins 0 8,[⟨0,0,8,mask.testBit 0⟩,⟨1,1,8,mask.testBit 1⟩]++ageEightPins 8 8,ageEightPins 16 2]

private def checkAgeEight : Bool :=
  (List.range 4).all fun mask =>
    let word := ageEight mask
    let check (result : Option FrontierProgram) := match result with
      | none => mask == 1
      | some p =>
        let rows := sample (p := 1) p.decode
        let band := runBand (encoding true) 2 8 (crop (-8) (expandedHeight 2 8) rows)
        mask != 1 && (band[0][0] == mask.testBit 0) && (band[1][1] == mask.testBit 1)
    supportSizes 7 (-1) word == [0,1,1,0,0] &&
      check (compileFrontier (-1) word) && check (compileOrderedFrontier (-1) word) &&
      match compileProjected 7 (-1) word with
      | none => mask == 1
      | some p =>
        let periodRows := sample (p := 1) p.decode
        let band := runBand (encoding true) 2 8 (crop (-8) (expandedHeight 2 8) periodRows)
        mask != 1 && (band[0][0] == mask.testBit 0) && (band[1][1] == mask.testBit 1) &&
          ((List.range 36).all fun bit =>
            bit == 8 || bit == 25 ||
              p.decode ((bit%2 : Nat),(bit/2 : Nat)- (8 : Int)) == pattern.testBit bit)

private def checkContradiction : Bool :=
  let word : List (List (Reading 0)) := [[⟨0,0,0,true⟩,⟨0,0,0,false⟩]]
  let long : List (List (Reading 15)) := [[⟨0,0,0,true⟩,⟨0,0,0,false⟩,⟨0,1,16,true⟩]]
  supportSizes 0 0 word == [0,0,0] &&
    (compileProjected 0 0 word).isNone && (compileFrontier 0 word).isNone &&
    (compileOrderedFrontier 0 word).isNone &&
    (compileFrontier 0 long).isNone && (compileOrderedFrontier 0 long).isNone

private def checkUnequal : Bool :=
  let word : List (List (Reading 7)) := [[],[⟨3,0,2,true⟩],[⟨0,1,0,true⟩],[]]
  supportSizes 7 0 word == [0,0,10,0,0,0] &&
    pairPoolSizes 7 0 word == [1,1024,1024,1,1] &&
    ((compileProjected 7 0 word).map fun program =>
      program.codes.size == 6 && program.decode (1,16) &&
        evolve highLife 2 program.decode (0,11)).getD false

private def checkLastUse : Bool :=
  let requestedRows : List (Fin 32) := [1,3,9,11,17,19]
  let interleavedRows : List (Fin 32) := [1,9,17,3,11,19]
  let wordFor (rows : List (Fin 32)) : List (List (Reading 31)) :=
    [rows.map fun y => ⟨y,0,1,true⟩]
  let word := wordFor requestedRows
  let interleaved := wordFor interleavedRows
  let profile := frontierProfile 0 word
  let check (program : FrontierProgram) :=
    let future := step highLife program.decode
    requestedRows.all fun y => future (0,y.val)
  supportSizes 31 0 word == [0,30,0] &&
    pairPoolSizes 31 0 word == [2^30,2^30] &&
    profile == [(0,6),(2,4),(0,6),(2,4),(0,6),(2,4)] &&
    FrontierWitness.candidateBound profile == 384 &&
    frontierProfile 0 interleaved == [(0,6),(2,6),(4,6),(6,4),(4,4),(2,4)] &&
    FrontierWitness.candidateBound (frontierProfile 0 interleaved) == 2688 &&
    orderedFrontierProfile 0 interleaved == profile &&
    ((compileFrontier 0 word).map check).getD false &&
    ((compileFrontier 0 interleaved).map check).getD false &&
    ((compileOrderedFrontier 0 interleaved).map check).getD false

private def denseWord (count : Nat) : List (List (Reading 31)) :=
  let rows := (List.finRange 32).filter (fun y => y.val < count)
  let (even,odd) := rows.partition fun y => y.val%2 == 0
  [(even++odd).map fun y => ⟨y,0,1,true⟩]

private def denseFits (count : Nat) (program : FrontierProgram) : Bool :=
  let future := step highLife program.decode
  (List.range count).all fun y => future (0,(y : Int)-32)

private def denseCounts (counts : List (Nat × Nat)) : Nat × Nat :=
  ((counts.map Prod.fst).foldl max 0,FrontierWitness.candidateBound counts)

private def checkDense : Bool :=
  let small := denseWord 8
  let large := denseWord 32
  denseCounts (frontierProfile (-1) small) == (16,139904) &&
    denseCounts (orderedFrontierProfile (-1) small) == (4,512) &&
    denseCounts (frontierProfile (-1) large) == (64,39353054023913710208) &&
    denseCounts (orderedFrontierProfile (-1) large) == (4,2048) &&
    ((compileFrontier (-1) small).map (denseFits 8)).getD false &&
    ((compileOrderedFrontier (-1) small).map (denseFits 8)).getD false &&
    ((compileOrderedFrontier (-1) large).map (denseFits 32)).getD false

private def checkMixedAges : Bool :=
  let word : List (List (Reading 3)) := [[⟨0,0,2,true⟩,⟨1,0,2,true⟩,⟨0,0,1,true⟩]]
  let check (p : FrontierProgram) :=
    let first := step highLife p.decode
    let second := step highLife first
    first (0,0) && second (0,0) && second (0,1)
  FrontierWitness.candidateBound (frontierProfile 0 word) == 2112 &&
    FrontierWitness.candidateBound (orderedFrontierProfile 0 word) == 2304 &&
    ((compileFrontier 0 word).map check).getD false &&
    ((compileOrderedFrontier 0 word).map check).getD false

private def timeDense (name : String)
    (compiler : Int → List (List (Reading 31)) → Option FrontierProgram) : IO Unit := do
  let word := denseWord 8
  let start ← IO.monoNanosNow
  let result := compiler (-1) word
  let finish ← IO.monoNanosNow
  unless (result.map (denseFits 8)).getD false do
    throw (IO.userError "timed compiler lost a receiver")
  IO.println s!"Eight dense readings ({name}): {finish-start} ns for compilation."

def main (args : List String) : IO Unit := do
  if args == ["benchmark"] then
    timeDense "input order" compileFrontier
    timeDense "row order" compileOrderedFrontier
    return
  unless checkProfiles do
    throw (IO.userError "projected masks disagreed with the dense window solver")
  unless hugeHeight do
    throw (IO.userError "declared block height leaked into projected coordinates or alphabet")
  unless checkAgeEight && checkContradiction do
    throw (IO.userError "fixed inputs lost an independent bit or accepted a conflicting pin")
  unless checkUnequal do
    throw (IO.userError "unequal block supports gave the wrong pool sizes or witness")
  unless checkLastUse do
    throw (IO.userError "last-use compilation lost a shared bit or kept an expired address")
  unless checkDense && checkMixedAges do
    throw (IO.userError "row scheduling changed a receiver or gave the wrong candidate bound")
  IO.println "64 local receiver profiles matched the dense, projected, last-use and row-ordered solvers and direct replay."
  IO.println "Blocks of height 2^400 used at most four unknown bits per block."
  IO.println "At age eight, 34 fixed sites left two shared unknowns in separate blocks. Three of four output pairs were possible."
  IO.println "One locally wide block used pair pools of [1, 1024, 1024, 1, 1] bits and retained the age-two witness."
  IO.println "Six unpinned age-one readings in one block needed at most two carried bits, with 384 candidate checks as an upper bound."
  IO.println "Interleaving those same readings gave a six-bit frontier and a candidate bound of 2688."
  IO.println "For 8 and 32 dense readings, sorting reduced candidate bounds from 139904 and 39353054023913710208 to 512 and 2048."
  IO.println "On a mixed-age example the bound rose from 2112 to 2304, with a valid witness in both orders."
