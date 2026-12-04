import CVLab.FiniteCutProgram

open CVLab.FiniteCapacityFlow

private def span : Nat := 2^128

private def fixedTail (amount scale : Nat) : ArcProgram 5 4 :=
  (((ArcProgram.copies 1 ⟨2,1,amount⟩ (by simp [WeightedArc.bounded])).join
    (.copies 1 ⟨2,0,scale⟩ (by simp [WeightedArc.bounded]))).join
    (.copies 1 ⟨2,2,8*scale⟩ (by simp [WeightedArc.bounded]))).join
    (.copies 1 ⟨3,4,0⟩ (by simp [WeightedArc.bounded]))

private def sample (count scale : Nat) : ArcProgram 5 (count+4) :=
  (ArcProgram.copies count ⟨0,2,2*scale⟩ (by simp [WeightedArc.bounded])).join (fixedTail (2*count*scale) scale)

private def flat (count scale : Nat) : List WeightedArc :=
  List.replicate count ⟨0,2,2*scale⟩ ++ [⟨2,1,2*count*scale⟩,⟨2,0,scale⟩,⟨2,2,8*scale⟩,⟨3,4,0⟩]

private theorem flat_bounded (count scale : Nat) : ∀ a ∈ flat count scale, a.bounded 5 := by
  intro a used
  simp only [flat,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with ⟨_,rfl⟩ | rfl | rfl | rfl | rfl <;> simp [WeightedArc.bounded]

private def checkSmall : IO Unit := do
  let mut edited := 0
  for copies in [0,1,2,32,128] do
    let program := sample copies 3
    let raw := flat copies 3
    let state := program.prepare (source := 0) (sink := 1) (by decide) (by decide) (by decide)
    let reference := CutReuse.start 5 raw (flat_bounded copies 3) (source := 0) (sink := 1)
      (by decide) (by decide) (by decide)
    unless decide (program.decode = raw) && state.flow.minimum == reference.minimum &&
        state.flow.run.augmentations == reference.run.augmentations && (List.range 5).all (fun i =>
          state.flow.run.cut.reached i == reference.run.cut.reached i && state.flow.rows.vertices i == reference.rows.vertices i &&
          (List.range 5).all fun j => state.flow.run.residual.capacity i j == reference.run.residual.capacity i j) do
      throw (IO.userError "the run program did not reproduce the flat cold start")
    for cut in List.range 32 do
      unless (program.aggregate.map (·.crossing cut.testBit)).sum == (raw.map (·.crossing cut.testBit)).sum do
        throw (IO.userError "an aggregate capacity changed a cut price")
    for i in List.range (copies+5) do
      let found := raw[i]?
      unless decide (program.read i = found) do
        throw (IO.userError "direct ordinal read differed from the flat list")
      match found with
      | none => unless (state.decrease i 0).isNone do throw (IO.userError "an absent ordinal was accepted")
      | some a =>
        unless (state.decrease i (a.capacity+1)).isNone do throw (IO.userError "an excessive decrease was accepted")
        for amount in [0,a.capacity/2,a.capacity] do
          let some next := state.decrease i amount | throw (IO.userError "a bounded decrease was rejected")
          let expected := raw.set i {a with capacity := a.capacity-amount}
          if exactList : next.program.decode = expected then
            let cold := CutReuse.start 5 expected (by rw [← exactList]; exact next.program.decode_bounded)
              (source := 0) (sink := 1) (by decide) (by decide) (by decide)
            unless next.flow.minimum == cold.minimum do
              throw (IO.userError "the warm edit changed the optimal value")
            edited := edited+1
          else throw (IO.userError "the warm edit changed another ordinal")
  IO.println s!"160 explicit cuts and {edited} validated single-occurrence decreases matched flat references."

private def benchmark : IO Unit := do
  let copies := 8192
  let program := sample copies span
  let raw := flat copies span
  let before ← IO.monoNanosNow
  let expanded ← IO.mkRef (CutReuse.startCompact 5 raw (flat_bounded copies span) (source := 0) (sink := 1)
    (by decide) (by decide) (by decide))
  let middle ← IO.monoNanosNow
  let compressed ← IO.mkRef (program.start (source := 0) (sink := 1) (by decide) (by decide) (by decide))
  let after ← IO.monoNanosNow
  let old ← expanded.get
  let new ← compressed.get
  unless old.minimum == new.minimum && new.minimum == 2*copies*span do
    throw (IO.userError "the run-based benchmark changed the minimum")
  IO.println s!"{copies+4} occurrences. Flat-inventory and run-program cold starts took {(middle-before)/1000} and {(after-middle)/1000} µs."

private def sharedLarge : IO Unit := do
  let arc : WeightedArc := ⟨0,2,span⟩
  let block := ArcProgram.copies span arc (n := 5) ⟨by decide,by decide⟩
  let count := span+span
  let cost := count*span
  let program := (block.join block).join (fixedTail cost span)
  let state := program.prepare (source := 0) (sink := 1) (by decide) (by decide) (by decide)
  let target := span+7
  let some edited := state.decrease target span | throw (IO.userError "the shared run lost its second logical address")
  let some twice := edited.decrease 7 1 | throw (IO.userError "the first logical address was changed by the second")
  let some fork := state.decrease count (3*span) | throw (IO.userError "the tail ordinal was renumbered")
  let some covered := state.decrease (count+1) span | throw (IO.userError "the reverse capacity edit failed")
  unless program.nodes == 11 && program.aggregate.length == 6 &&
      state.flow.minimum == cost && edited.flow.minimum == cost-span && twice.flow.minimum == cost-span-1 &&
      fork.flow.minimum == cost-3*span && covered.flow.minimum == cost && covered.flow.run.augmentations == 0 &&
      decide (state.program.read target = some arc) && decide (edited.program.read 7 = some arc) &&
      decide (edited.program.read target = some {arc with capacity := 0}) &&
      decide (twice.program.read 7 = some {arc with capacity := span-1}) &&
      decide (twice.program.read target = some {arc with capacity := 0}) && (twice.program.read (count+4)).isNone do
    throw (IO.userError "persistent edits changed an unrelated occurrence or a cold-start value")
  IO.println "A tree of 11 node uses shared one run and represented 2^129+4 occurrences. Four warm decreases exercised independent ordinals, a fork, and the covered path."

private def balancedExplicit : IO Unit := do
  for count in [0,1,2,7,257,2049] do
    let arcs : List WeightedArc := (List.range count).map fun i => ⟨0,1,i⟩
    let encoded := ArcProgram.ofArcs (n := 2) arcs (by
      intro a used
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
      simp [WeightedArc.bounded])
    let h := CVLab.NamedBalancedFold.levels count+1
    unless encoded.val.height == h && decide (encoded.val.decode = arcs) &&
        (encoded.val.read count).isNone do
      throw (IO.userError "the balanced explicit inventory changed order or exceeded its height bound")
    for i in List.range count do
      unless encoded.val.readVisits i ≤ h && (encoded.val.read i).map (·.capacity) == some i do
        throw (IO.userError "an original arc ordinal changed after balancing")
  IO.println "Ordered explicit inventories of up to 2,049 arcs matched every original ordinal at logarithmic height."

def main : IO Unit := do
  checkSmall
  benchmark
  sharedLarge
  balancedExplicit
