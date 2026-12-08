import CVLab.PeriodicFrontMinimum

open CVLab CVLab.PeriodicColumns CVLab.PeriodicColumns.FrontInverse

private def observation (slot : Nat) (mask : Nat) : Reading :=
  let time := ([0,1,2,3,0,1] : List Nat)[slot]!
  let column := ([-3,0,2,-1,7,4] : List Int)[slot]!
  ⟨column,time,mask.testBit slot,slot % 2 == 0⟩

private def referenceMinimum (p : Nat) (requests : List Reading) : Option Nat :=
  (List.range (2^(p+1))).foldl (fun best bits =>
    let row : Row p := fun i => bits.testBit i.val
    if requests.all (fun q => leadingRow row q.age q.column == q.live) then
      let holes := zeroCount row
      some (best.elim holes (min holes))
    else best) none

private def smallCheck (p : Nat) : IO Nat := do
  let origin : Int := -7
  let mut admitted := 0
  for mask in [:64] do
    let requests := (List.range 6).map (fun i => observation i mask)
    unless candidates p requests == candidatesByCheck p requests do
      throw (IO.userError s!"The ordered sweep changed endpoint order at period {p+1} and mask {mask}")
    let best := referenceMinimum p requests
    let feasible := compile p origin requests
    let optimal := compileMin p origin requests
    unless feasible.isSome == best.isSome && optimal.isSome == best.isSome do
      throw (IO.userError s!"Feasibility mismatch for period {p+1} and mask {mask}")
    let swept := solveMin p requests
    unless swept == solveMinDoubling p requests && swept == solveMinGraph p requests &&
        swept == solveMinJump p requests && swept == solveMinJumpAll p requests &&
        swept == solveMinCircular p requests && swept == solveMinSorted p requests && swept == solveMinReference p requests do
      throw (IO.userError s!"The sweep changed the returned witness for period {p+1} and mask {mask}")
    unless swept.map List.length == best && minimumDeadCount p requests == best &&
        minimumDeadCountGraph p requests == best && minimumDeadCountDoubling p requests == best do
      throw (IO.userError s!"Minimum mismatch for period {p+1} and mask {mask}")
    if best.isSome then
      let requested := requests.map Reading.live
      let future : List Reading := [⟨-12,4,false,true⟩,⟨9,1,false,false⟩,⟨1,0,false,true⟩]
      let reads := requests ++ future
      for program in [feasible,optimal,compileMinDoubling p origin requests].filterMap id do
        unless replay program requests == requested do
          throw (IO.userError "The admitted seed missed one of its requested bits")
        for high in [false,true] do
          let direct := reads.map (fun q => evolve (planarRule high) q.age program.initial (q.site origin))
          unless replay program reads == direct do
            throw (IO.userError "The endpoint witness disagreed with planar evolution")
      admitted := admitted + 1
  return admitted

private def sharedHoleCheck : IO Unit := do
  let requests : List Reading := [⟨0,1,false,true⟩,⟨2,1,false,false⟩,⟨1,1,false,true⟩]
  unless (solve 8 requests).map (List.map Fin.val) == some [0,1,0] &&
      (solveMin 8 requests).map (List.map Fin.val) == some [1] do
    throw (IO.userError "The three overlapping arcs should share residue 1")
  let withLive : List Reading := ⟨1,0,true,true⟩ :: requests
  unless (solveMin 8 withLive).map List.length == some 2 && referenceMinimum 8 withLive == some 2 do
    throw (IO.userError "Forbidding the common residue should force two dead sites")
  unless solveMin 8 [] == some [] do
    throw (IO.userError "An empty request should leave every site live")
  IO.println "Overlapping wraparound arcs used one dead residue instead of two. Forbidding that residue restored the minimum of two."

private def nestedHoleCheck : IO Unit := do
  let p := 2^90-1
  let requested := 64
  let center := requested-1
  let requests : List Reading := (List.range requested).map fun i =>
    ⟨Int.ofNat center,center-i,false,i % 2 == 0⟩
  unless (solve p requests).map (List.map Fin.val) == some (List.range requested) do
    throw (IO.userError "The feasibility solver should select each distinct left endpoint")
  unless (solveMin p requests).map (List.map Fin.val) == some [center] do
    throw (IO.userError "All nested arcs should share their unique common residue")
  IO.println s!"At period 2^90, {requested} nested reads reduced from {requested} distinct dead residues to one."

private def hugeCheck : IO Unit := do
  let period := 2^90
  let p := period-1
  let farAge := 10^100+31
  let origin : Int := -(10^70)
  let requests : List Reading :=
    [⟨-1,1,true,true⟩,⟨Int.ofNat (period/2),(period-6)/2,true,false⟩,⟨2,0,true,false⟩,
     ⟨1,0,false,false⟩,⟨-(10^80),farAge,false,true⟩]
  unless (solve p requests).map (List.map Fin.val) == some [1,1] do
    throw (IO.userError "The feasibility solver should select residue 1 for both dead reads")
  let some holes := solveMin p requests
    | throw (IO.userError "The huge interval system should admit the single dead residue")
  unless holes.map Fin.val == [1] do
    throw (IO.userError "The endpoints did not identify the only allowed dead residue")
  let some jumps := compileMinDoubling p origin requests
    | throw (IO.userError "Compiling the huge witness through the jump index failed")
  let start ← IO.monoNanosNow
  let some program := compileMin p origin requests
    | throw (IO.userError "Compiling the huge witness failed")
  let solved ← IO.monoNanosNow
  let probes := requests ++ [⟨-2,0,false,true⟩,⟨-(10^81),farAge+1,false,false⟩]
  let expected := requests.map Reading.live ++ [true,false]
  let readback := replay program probes
  let timed ← IO.monoNanosNow
  unless readback == expected && replay jumps probes == expected &&
      (compileMinJump p origin (⟨0,farAge,true,false⟩ :: requests)).isNone do
    throw (IO.userError "The far-future readout or saturated conflict disagreed")
  for high in [false,true] do
    let actual := probes.map fun q => (program.advance q.age).read high (q.site origin)
    unless actual == expected do
      throw (IO.userError "The full decoder disagreed on a distant front position")
  IO.println s!"Period 2^90, ages above 10^100, one minimum dead residue. Solve and compile {(solved-start)/1000} μs. Seven direct reads {(timed-solved)/1000} μs."

private def sweepBenchmark (count : Nat) : IO Unit := do
  let p := 2^90-1
  let singletons : List Reading := (List.range count).map fun i => ⟨Int.ofNat (3*i),0,false,i % 2 == 0⟩
  let requests : List Reading := ⟨0,p,false,true⟩ :: singletons
  let start ← IO.monoNanosNow
  let shared := solveMinCircular p requests
  let sharedEnd ← IO.monoNanosNow
  let sorted := solveMinSorted p requests
  let sortedEnd ← IO.monoNanosNow
  let reference := solveMinReference p requests
  let referenceEnd ← IO.monoNanosNow
  unless shared == sorted && shared == reference && shared.map List.length == some count do
    throw (IO.userError "The sweep changed a forced singleton witness")
  IO.println s!"{count} forced singleton residues. Shared sort {(sharedEnd-start)/1000} μs. Sorting each cut {(sortedEnd-sharedEnd)/1000} μs. Filtering {(referenceEnd-sortedEnd)/1000} μs."

private def cutEndpointCheck : IO Unit := do
  -- The exclusive right endpoint of [1,4) is the cut at residue 4.
  -- It shares its endpoint with a repeated reading and the shorter [3,4).
  let requests : List Reading :=
    [⟨4,0,false,true⟩,⟨2,1,false,true⟩,⟨9,1,false,false⟩,⟨3,0,false,false⟩,
     ⟨0,1,false,true⟩,⟨1,0,true,true⟩]
  let solved := solveMin 6 requests
  unless solved == solveMinJump 6 requests && solved == solveMinSorted 6 requests &&
      solved.map List.length == referenceMinimum 6 requests &&
      solved.map (List.map Fin.val) == some [4,0,3] do
    throw (IO.userError "An exclusive right endpoint at the cut changed the witness")

private def predecessorCheck : IO Unit := do
  let arc : Reading := ⟨6,0,false,false⟩
  let requests : List Reading := [⟨3,0,false,true⟩,arc]
  unless (solveMinJump 6 requests).map (List.map Fin.val) == some [3,6] do
    throw (IO.userError "The predecessor of right residue zero should wrap to residue six")
  let blocked := requests ++ [{arc with live := true}]
  unless (solveMinJump 6 blocked).isNone && (solveMinCircular 6 blocked).isNone do
    throw (IO.userError "A wrapped predecessor outside the arc must not count as a hit")

private def countSelectionCheck : IO Unit := do
  -- Cut zero needs two holes. Cuts two and three both yield one.
  let requests : List Reading := [⟨2,2,false,true⟩,⟨4,2,false,false⟩,⟨7,4,false,true⟩]
  let expected := some [2]
  unless (solveMinJump 6 requests).map (List.map Fin.val) == expected &&
      (solveMinJumpAll 6 requests).map (List.map Fin.val) == expected &&
      minimumDeadCount 6 requests == some 1 do
    throw (IO.userError "The count-first selector must replace cut zero and keep the first tied optimum at cut two")
  unless minimumDeadCount 6 [] == some 0 && (minimumDeadCount 6 [⟨1,0,false,true⟩,⟨1,0,true,false⟩]).isNone do
    throw (IO.userError "The count-only entry must distinguish the all-live witness from infeasibility")

private def graphCheck : IO Unit := do
  let fixed : List Reading := [⟨8,0,false,true⟩,⟨9,0,false,true⟩,⟨0,0,false,false⟩,⟨1,0,false,true⟩]
  unless (solveMinGraph 9 fixed).map (List.map Fin.val) == some [8,9,0,1] &&
      minimumDeadCountGraph 9 fixed == some 4 do
    throw (IO.userError "An ordinal transition should cross residue zero and stop before reusing the initial cut")
  let conflict := fixed ++ [⟨0,0,true,false⟩]
  unless (solveMinGraph 9 conflict).isNone && (minimumDeadCountGraph 9 conflict).isNone do
    throw (IO.userError "A blocked second selection should remain a conflict when its endpoint is within the cut")

private def doublingCheck : IO Unit := do
  let rows : BoundedOrdinalJump.Table := #[some ⟨2,some 1⟩,some ⟨8,some 2⟩,some ⟨4,none⟩,none]
  let index := BoundedOrdinalJump.Index.prepare rows 3
  have capacity : index.capacity = 8 := BoundedOrdinalJump.Index.prepare_capacity rows 3
  let restricted := index.longest 7 3 (by rw [capacity]; decide) (some 0)
  let all := index.longest 8 3 (by rw [capacity]; decide) (some 0)
  let budget := index.longest 8 2 (by rw [capacity]; decide) (some 0)
  unless (restricted.count,restricted.target) == (1,some 1) && (all.count,all.target) == (3,none) &&
      (budget.count,budget.target) == (2,some 2) do
    throw (IO.userError "The doubled summary must retain a large intermediate endpoint and respect the budget")
  let requests : List Reading := [⟨8,0,false,true⟩,⟨9,0,false,true⟩,⟨0,0,false,false⟩,⟨1,0,false,true⟩]
  unless (solveMinDoubling 9 requests).map (List.map Fin.val) == some [8,9,0,1] &&
      minimumDeadCountDoubling 9 requests == some 4 &&
      (minimumDeadCountDoubling 9 (requests ++ [⟨1,0,true,false⟩])).isNone do
    throw (IO.userError "The periodic entry must distinguish crossing zero, reaching a cut, and hitting a conflict")

private def candidateCheck : IO Unit := do
  let requests : List Reading :=
    [⟨0,1,true,true⟩,⟨2,0,false,false⟩,⟨4,1,false,true⟩,⟨4,0,true,false⟩,⟨2,0,false,true⟩]
  let prepared := candidates 7 requests
  unless prepared.map Fin.val == [2,2,3,3,6,5,2,3] && prepared == candidatesByCheck 7 requests do
    throw (IO.userError "Candidate preparation must retain the original order, duplicate occurrences, and half-open boundaries")
  unless (candidates 7 (⟨0,5,true,true⟩ :: requests)).isEmpty && (candidates 0 []).map Fin.val == [0] do
    throw (IO.userError "Candidate preparation should handle a saturated live arc and the length-one ring")

private def nearestBenchmark (count : Nat) : IO Unit := do
  let p := 2^90-1
  let singletons : List Reading := (List.range count).map fun i => ⟨Int.ofNat (3*i),0,false,i % 2 == 0⟩
  let requests : List Reading := ⟨0,p,false,true⟩ :: singletons
  let start ← IO.monoNanosNow
  let cached := solveMin p requests
  let cachedEnd ← IO.monoNanosNow
  let perCut := solveMinCircular p requests
  let perCutEnd ← IO.monoNanosNow
  unless cached == perCut && cached.map List.length == some count do
    throw (IO.userError "Sharing circular predecessors changed a forced witness")
  IO.println s!"{count} forced singleton residues. Shared predecessors {(cachedEnd-start)/1000} μs. Per-cut cursors {(perCutEnd-cachedEnd)/1000} μs."

private def indexedBenchmark (count : Nat) (dense : Bool) : IO Unit := do
  let p := 2^90-1
  let probes : List Reading := (List.range count).map fun i =>
    if dense then ⟨Int.ofNat (3*i),0,false,i % 2 == 0⟩
    else ⟨Int.ofNat count,count-1-i,false,i % 2 == 0⟩
  let requests := ⟨0,p,false,true⟩ :: probes
  let expected := if dense then count else 1
  let start ← IO.monoNanosNow
  let indexed := solveMinJumpAll p requests
  let indexedEnd ← IO.monoNanosNow
  let scanned := solveMin p requests
  let scannedEnd ← IO.monoNanosNow
  unless indexed == scanned && indexed.map List.length == some expected do
    throw (IO.userError "The jump index changed the optimum or the chosen witness")
  IO.println s!"{count+1} arcs, optimum {expected}. Indexed {(indexedEnd-start)/1000} μs. Scanned {(scannedEnd-indexedEnd)/1000} μs."

private def countBenchmark (count : Nat) (dense : Bool) : IO Unit := do
  let p := 2^90-1
  let probes : List Reading := (List.range count).map fun i =>
    if dense then ⟨Int.ofNat (3*i),0,false,i % 2 == 0⟩
    else ⟨0,i,false,i % 2 == 0⟩
  let requests := ⟨0,p,false,true⟩ :: probes
  let expected := if dense then count else 1
  let start ← IO.monoNanosNow
  let best := minimumDeadCount p requests
  let counted ← IO.monoNanosNow
  let chosen := solveMinJump p requests
  let replayed ← IO.monoNanosNow
  let all := solveMinJumpAll p requests
  let materialized ← IO.monoNanosNow
  unless best == some expected && chosen == all && chosen.map List.length == best do
    throw (IO.userError "Bounded comparison changed the best length or the exact witness")
  IO.println s!"{count+1} arcs, optimum {expected}. Count only {(counted-start)/1000} μs. Count and replay {(replayed-counted)/1000} μs. All witnesses {(materialized-replayed)/1000} μs."

private def graphBenchmark (count : Nat) (dense : Bool) : IO Unit := do
  let p := 2^90-1
  let probes : List Reading := (List.range count).map fun i =>
    if dense then ⟨Int.ofNat (3*i),0,false,i % 2 == 0⟩
    else ⟨0,i,false,i % 2 == 0⟩
  let requests := ⟨0,p,false,true⟩ :: probes
  let expected := if dense then count else 1
  let start ← IO.monoNanosNow
  let reference := solveMinJump p requests
  let scanned ← IO.monoNanosNow
  let graph := solveMinGraph p requests
  let linked ← IO.monoNanosNow
  unless graph == reference && graph.map List.length == some expected do
    throw (IO.userError "Sharing ordinal transitions changed the chosen witness")
  IO.println s!"{count+1} arcs, optimum {expected}. Threshold queries {(scanned-start)/1000} μs. Shared transitions {(linked-scanned)/1000} μs."

private def doublingBenchmark (count : Nat) (dense : Bool) : IO Unit := do
  let p := 2^90-1
  let probes : List Reading := (List.range count).map fun i =>
    if dense then ⟨Int.ofNat (3*i),0,false,i % 2 == 0⟩
    else ⟨0,i,false,i % 2 == 0⟩
  let requests := ⟨0,p,false,true⟩ :: probes
  let expected := if dense then count else 1
  let start ← IO.monoNanosNow
  let paired := minimumDeadCountGraph p requests
  let counted ← IO.monoNanosNow
  let powers := minimumDeadCountDoubling p requests
  let doubled ← IO.monoNanosNow
  unless paired == some expected && powers == paired && solveMinDoubling p requests == solveMinGraph p requests do
    throw (IO.userError "Binary lifting changed the optimal count or the original witness order")
  IO.println s!"{count+1} arcs, optimum {expected}. Two-step summaries {(counted-start)/1000} μs. Doubling {(doubled-counted)/1000} μs."

private def preparationBenchmark (pairs : Nat) : IO Unit := do
  let p := 2^90-1
  let live : List Reading := (List.range pairs).map fun i => ⟨Int.ofNat (4*i),0,true,true⟩
  let dead : List Reading := (List.range pairs).map fun i => ⟨Int.ofNat (4*i+1),0,false,false⟩
  let requests := live ++ dead
  let start ← IO.monoNanosNow
  let pointwise := candidatesByCheck p requests
  let checked ← IO.monoNanosNow
  let swept := candidates p requests
  let prepared ← IO.monoNanosNow
  let oldCount := minimumDeadCountDoublingByCheck p requests
  let oldDone ← IO.monoNanosNow
  let newCount := minimumDeadCountDoubling p requests
  let newDone ← IO.monoNanosNow
  unless pointwise == swept && pointwise.length == 3*pairs && oldCount == some pairs && newCount == oldCount do
    throw (IO.userError "Endpoint preparation changed the candidate order or the exact minimum")
  IO.println s!"{2*pairs} readings, {swept.length} candidate records, optimum {pairs}. Preparation by checks {(checked-start)/1000} μs. Preparation by sweep {(prepared-checked)/1000} μs. Full count by checks {(oldDone-prepared)/1000} μs. Full count by sweep {(newDone-oldDone)/1000} μs."

def main (args : List String) : IO Unit := do
  if args == ["preparation"] then
    for pairs in [128,256] do
      preparationBenchmark pairs
    return
  if args == ["doubling"] then
    doublingBenchmark 192 false
    doublingBenchmark 192 true
    doublingBenchmark 384 true
    return
  if args == ["graph"] then
    for dense in [false,true] do
      graphBenchmark 192 dense
    return
  if args == ["count"] then
    for dense in [false,true] do
      countBenchmark 192 dense
    return
  if args == ["jump"] then
    for dense in [false,true] do
      indexedBenchmark 192 dense
    return
  if args == ["nearest"] then
    for count in [192,384] do
      nearestBenchmark count
    return
  if args == ["sweep"] then
    for count in [48,96,192] do
      sweepBenchmark count
    return
  let mut admitted := 0
  for p in [:6] do
    admitted := admitted + (← smallCheck p)
  IO.println s!"384 finite request sets agreed with exhaustive minima. For {admitted} feasible sets, the compiled witnesses replayed under both rules."
  cutEndpointCheck
  predecessorCheck
  countSelectionCheck
  graphCheck
  doublingCheck
  candidateCheck
  sharedHoleCheck
  nestedHoleCheck
  hugeCheck
