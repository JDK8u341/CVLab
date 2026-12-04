import CVLab.ThresholdCutNetwork
import CVLab.FiniteCutDetour

namespace CVLab.ThresholdCuts

open ThresholdSeamClosure
open FiniteCapacityFlow (Network SparseNetwork WeightedArc)
open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

private def span : Nat := 2^128

private def cutoffs : List Nat := [0,1,span,span+1]

private def wideFrontiers : Nat × Nat × Nat :=
  (frontier cutoffs (fun p => decide (0 < p)),
   frontier cutoffs (fun p => decide (span-1 < p)),
   frontier cutoffs (fun p => decide (span < p)))

private theorem wide_frontiers : wideFrontiers = (0,1,2^128) := by decide +kernel

private def wideSeam : Seam (fun _ : Fin 2 => span) :=
  ⟨0,⟨0,by decide⟩,1,⟨span-1,by decide⟩⟩

private def seamFits (a b : Nat) : Bool :=
  !(decide (a ≤ wideSeam.trigger.val)) || decide (b ≤ wideSeam.target.val)

private theorem wide_joint : seamFits 0 (span-1) = true ∧ seamFits 0 span = false ∧
    seamFits wideFrontiers.1 wideFrontiers.2.1 = true := by decide +kernel

private abbrev shortWidths : Fin 2 → Nat := fun _ => 3

private def edges : List (Seam shortWidths) :=
  [⟨0,0,1,0⟩,⟨0,1,1,1⟩,⟨0,2,1,2⟩,⟨1,0,0,0⟩,⟨1,1,0,1⟩,⟨1,2,0,2⟩,⟨0,2,0,0⟩]

private def shortPrizes (weight : Nat) : List (Prize shortWidths) :=
  [⟨0,0,2,by decide,by decide,weight⟩,⟨0,2,4,by decide,by decide,2⟩,
   ⟨1,1,3,by decide,by decide,3⟩,⟨1,3,4,by decide,by decide,4⟩,
   ⟨1,2,2,by decide,by decide,5⟩,⟨0,0,4,by decide,by decide,1⟩]

private def shortT (a b : Fin 4) (i : Fin 2) : Fin (shortWidths i+1) := if i = 0 then a else b

private def fits (seams : List (Seam widths)) (t : IndependentGliderQueries.Thresholds widths) : Bool :=
  seams.all fun e => !(decide ((t e.src).val ≤ e.trigger.val)) || decide ((t e.dst).val ≤ e.target.val)

private def exhaustive : IO Unit := do
  let candidates := (List.finRange 4).flatMap fun a => (List.finRange 4).map (shortT a)
  for mask in List.range (2^edges.length) do
    let seams := ((edges.zipIdx).filter (fun (_,i) => mask.testBit i)).map Prod.fst
    for weight in [0,7] do
      let prizes := shortPrizes weight
      let reference := compile seams prizes
      let numbered := compileNumbered seams prizes
      let solved := solve seams prizes
      let best := ((candidates.filter (fits seams)).map (reward prizes)).foldl max 0
      unless numbered.vertexCount == reference.vertexCount && decide (numbered.arcs = reference.arcs) do
        throw (IO.userError s!"arc ordinals or endpoints changed under numbered compilation at {mask}, {weight}")
      unless fits seams solved.threshold && solved.value == best && reward prizes solved.threshold == best &&
          solved.cutCapacity+best == totalPrize prizes do
        throw (IO.userError s!"cut disagreed with the complete threshold reference at {mask}, {weight}")
  IO.println "256 numbered graphs matched the original arc inventories, and their cut optima matched exhaustive threshold vectors."

private def numberedCompilation : IO Unit := do
  for count in [128,512,2048] do
    let widths : Fin 1 → Nat := fun _ => count*span
    let prizes : List (Prize widths) := (List.finRange count).map fun i =>
      ⟨0,i.val*span,(i.val+1)*span,
        Nat.le_trans (Nat.mul_le_mul_right span i.isLt) (Nat.le_succ _),
        Nat.mul_le_mul_right span (Nat.le_succ _),1⟩
    let start ← IO.monoNanosNow
    let original ← IO.mkRef (compile [] prizes)
    let middle ← IO.monoNanosNow
    let numbered ← IO.mkRef (compileIndexedEndpoints [] prizes)
    let stop ← IO.monoNanosNow
    let reference ← original.get
    let actual ← numbered.get
    unless actual.vertexCount == reference.vertexCount && decide (actual.arcs = reference.arcs) do
      throw (IO.userError "numbered compilation changed the original arc list across long coordinate spans")
    IO.println s!"{actual.arcs.length} arcs over intervals of length 2^128. List and numbered compilation respectively took {(middle-start)/1000} and {(stop-middle)/1000} µs."

private abbrev parallelWidths (count : Nat) : Fin count → Nat := fun _ => span+2

private def groupedCompilation : IO Unit := do
  for count in [0,1,64,256,1024] do
    let lanes := List.finRange count
    let seams : List (Seam (parallelWidths count)) := lanes.map fun i => by
      have room : 0 < (parallelWidths count) i := by change 0 < span+2; decide
      let next : Fin count := ⟨(i.val+1)%count,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      exact ⟨i,⟨0,room⟩,next,⟨0,room⟩⟩
    let prizes : List (Prize (parallelWidths count)) := lanes.flatMap fun i =>
      let same : Prize (parallelWidths count) :=
        ⟨i,1,span+1,Nat.succ_le_succ (Nat.le_succ_of_le (Nat.le_succ span)),by decide,1⟩
      [same,same]
    let start ← IO.monoNanosNow
    let reference ← IO.mkRef (compileIndexedEndpoints seams prizes)
    let middle ← IO.monoNanosNow
    let grouped ← IO.mkRef (compileNumbered seams prizes)
    let stop ← IO.monoNanosNow
    let original ← reference.get
    let actual ← grouped.get
    unless actual.vertexCount == 8*count+2 && actual.vertexCount == original.vertexCount &&
        actual.arcs.length == 14*count && decide (actual.arcs = original.arcs) do
      throw (IO.userError s!"grouping changed arc identity or order on {count} lanes")
    IO.println s!"{count} lanes and {actual.arcs.length} identical arcs. Repeated lane scans took {(middle-start)/1000} µs; batched grouping took {(stop-middle)/1000} µs."

private def longWidths : Fin 1 → Nat := fun _ => 64*span

private def longPrizes : List (Prize longWidths) := (List.finRange 64).map fun i =>
  ⟨0,i.val*span,(i.val+1)*span,by
    have le := Nat.mul_le_mul_right span (Nat.succ_le_of_lt i.isLt)
    exact Nat.le_trans le (Nat.le_succ _),Nat.mul_le_mul_right _ (Nat.le_succ _),i.val+1⟩

private def long : IO Unit := do
  let graph := compile [] longPrizes
  let net := FiniteCapacityFlow.Network.ofArcs graph.vertexCount graph.arcs
  let adjacency := FiniteCapacityFlow.Network.prepareArcNeighbors _ _ (compile_bounded [] longPrizes)
  let reference := net.prepareNeighbors
  let scanSlots := ((List.range net.size).map (fun i => (adjacency.vertices i).length)).sum
  let solved := solve [] longPrizes
  unless graph.vertexCount == 132 && graph.arcs.length == 259 &&
      (List.range net.size).all (fun i => adjacency.vertices i == reference.vertices i) &&
      scanSlots ≤ 2*graph.arcs.length && scanSlots < graph.vertexCount^2 &&
      solved.residualSlots ≤ 2*graph.arcs.length && solved.residualSlots < graph.vertexCount^2 &&
      reward longPrizes solved.threshold == 64 && solved.threshold 0 == ⟨63*span,by
        exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by decide))⟩ do
    throw (IO.userError "the large interval construction returned the wrong optimum")
  IO.println s!"64 disjoint long intervals used {graph.vertexCount} vertex slots and {graph.arcs.length} arcs. The optimum is 64 after {solved.augmentations} augmentations."
  IO.println s!"The sparse solver stored {solved.residualSlots} capacity slots and at most {scanSlots} adjacency entries per full traversal, compared with {graph.vertexCount^2} matrix entries."

private def reverseArcs : List WeightedArc :=
  [⟨0,2,1⟩,⟨0,3,1⟩,⟨2,4,1⟩,⟨2,5,1⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨5,1,1⟩,
   ⟨2,4,0⟩,⟨4,4,5⟩]

private theorem reverseArcs_bounded : ∀ a ∈ reverseArcs, a.bounded 6 := by
  intro a used
  simp only [reverseArcs,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold WeightedArc.bounded <;> decide

private def reverseArc : IO Unit := do
  let original := Network.ofArcs 6 reverseArcs
  let some full := original.saturate 0 1 | throw (IO.userError "the matrix search failed")
  let some restricted := original.saturateNeighbors 0 1 original.prepareNeighbors
    | throw (IO.userError "the neighbor search failed")
  let some sparse := SparseNetwork.saturateArcs 6 reverseArcs reverseArcs_bounded 0 1
    | throw (IO.userError "the sparse search failed")
  unless original.capacity 4 2 == 0 && restricted.augmentations == 2 && restricted.residual.rowTotal 0 == 0 &&
      restricted.residual.rows == full.residual.rows &&
      sparse.residual.dense.rows == full.residual.rows && sparse.augmentations == full.augmentations &&
      sparse.residual.slotCount == 15 &&
      (List.range original.size).all (fun i => restricted.cut.reached i == full.cut.reached i) do
    throw (IO.userError "the neighbor search lost a reverse residual arc")
  IO.println "The fixed adjacency retained a reverse residual arc needed by the second augmentation."

private def highVertices : Nat := 2^16

private def largeArcs : List WeightedArc :=
  [⟨0,2,span⟩,⟨0,2,span+1⟩,⟨2,1,2*span+1⟩,⟨3,3,0⟩]

private theorem largeArcs_bounded : ∀ a ∈ largeArcs, a.bounded highVertices := by
  intro a used
  simp only [largeArcs,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> unfold WeightedArc.bounded <;> decide

private def largeSparse : IO Unit := do
  let some result := SparseNetwork.saturateArcs highVertices largeArcs largeArcs_bounded 0 1
    | throw (IO.userError "the large sparse network failed to saturate")
  unless result.residual.slotCount == 5 && result.residual.size == highVertices &&
      result.residual.capacity 0 2 == 0 && result.residual.capacity 2 0 == 2*span+1 &&
      result.cut.reached 0 && !result.cut.reached 1 && result.augmentations == 1 do
    throw (IO.userError "the large sparse network changed its endpoint meanings")
  IO.println s!"The {highVertices}-vertex network used {result.residual.slotCount} capacity slots and one 130-bit augmentation."

private def editedBase : List WeightedArc := [⟨0,2,1⟩,⟨2,1,1⟩]

private def edits : List WeightedArc :=
  [⟨0,2,span⟩,⟨2,1,2⟩,⟨0,3,3⟩,⟨3,1,1⟩,⟨2,3,4⟩,⟨3,2,5⟩,⟨2,2,1⟩,⟨1,0,0⟩]

private theorem editedBase_bounded : ∀ a ∈ editedBase, a.bounded 4 := by
  intro a used
  simp only [editedBase,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> unfold WeightedArc.bounded <;> decide

private theorem edits_bounded : ∀ a ∈ edits, a.bounded 4 := by
  intro a used
  simp only [edits,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold WeightedArc.bounded <;> decide

private def selectedArcs (arcs : List WeightedArc) (mask : Nat) : List WeightedArc :=
  ((arcs.zipIdx).filter (fun (_,i) => mask.testBit i)).map Prod.fst

private theorem selectedArcs_bounded (mask : Nat) : ∀ a ∈ selectedArcs edits mask, a.bounded 4 := by
  intro a used
  obtain ⟨entry,present,rfl⟩ := List.mem_map.mp used
  exact edits_bounded _ (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp present).1)

private def capacityChanges : IO Unit := do
  let old := FiniteCapacityFlow.CutReuse.start 4 editedBase editedBase_bounded
    (source := 0) (sink := 1) (by decide) (by decide) (by decide)
  let mut unchanged := 0
  let mut repairedCut := 0
  let mut warmRounds := 0
  let mut coldRounds := 0
  for mask in List.range (2^edits.length) do
    let added := selectedArcs edits mask
    let bound := selectedArcs_bounded mask
    let probe := old.afterAdding added bound
    let fresh := FiniteCapacityFlow.CutReuse.start 4 (editedBase++added)
      (fun arc member => (List.mem_append.mp member).elim (editedBase_bounded arc) (bound arc))
      (source := 0) (sink := 1) (by decide) (by decide) (by decide)
    let resumed := old.appendSolve added bound
    unless (!probe.reached 1) == (fresh.minimum == old.minimum) && old.minimum ≤ fresh.minimum do
      throw (IO.userError s!"incorrect capacity-addition comparison at mask {mask}")
    unless resumed.next.minimum == fresh.minimum && resumed.next.minimum == old.minimum+resumed.gain &&
        ((resumed.next.run.augmentations == 0) == !probe.reached 1) && resumed.next.run.augmentations ≤ resumed.gain &&
        resumed.next.run.residual.slotCount ≤ old.run.residual.slotCount+2*added.length &&
        resumed.gain ≤ ((added.map (fun a => a.crossing old.run.cut.reached)).sum) do
      throw (IO.userError s!"incorrect warm continuation at mask {mask}")
    warmRounds := warmRounds+resumed.next.run.augmentations
    coldRounds := coldRounds+fresh.run.augmentations
    if !probe.reached 1 then
      unless probe.reached 0 && ((editedBase++added).map (fun a => a.crossing probe.reached)).sum == old.minimum do
        throw (IO.userError s!"incorrect replacement cut at mask {mask}")
      unchanged := unchanged+1
      if (added.map (fun a => a.crossing old.run.cut.reached)).sum > 0 then
        repairedCut := repairedCut+1
  unless unchanged > 0 && unchanged < 2^edits.length && repairedCut > 0 do
    throw (IO.userError "the edit test did not exercise acceptance, rejection, and a replacement cut")
  IO.println s!"Of 256 capacity edits, {unchanged} retained the value after one search, including {repairedCut} requiring a replacement cut."
  IO.println s!"The 256 warm continuations used {warmRounds} augmentations, compared with {coldRounds} cold augmentations."

private def resumeBase : List WeightedArc := [⟨5,1,5⟩,⟨0,3,3⟩,⟨2,1,3⟩,⟨3,5,1⟩]
private def resumeFirst : List WeightedArc := [⟨3,2,3⟩]
private def resumeSecond : List WeightedArc := [⟨0,5,5⟩]

private theorem resume_bounded : ∀ a ∈ resumeBase++resumeFirst++resumeSecond, a.bounded 6 := by
  intro a used
  simp only [resumeBase,resumeFirst,resumeSecond,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold WeightedArc.bounded <;> decide

private def reusableBranch : IO Unit := do
  let initial := FiniteCapacityFlow.CutReuse.start 6 resumeBase
    (fun a used => resume_bounded a (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl used)))))
    (source := 0) (sink := 1) (by decide) (by decide) (by decide)
  let firstBound a (used : a ∈ resumeFirst) := resume_bounded a (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr used))))
  let secondBound a (used : a ∈ resumeSecond) := resume_bounded a (List.mem_append.mpr (.inr used))
  let bothBound a (used : a ∈ resumeFirst++resumeSecond) := (List.mem_append.mp used).elim (firstBound a) (secondBound a)
  let first := initial.appendSolve resumeFirst firstBound
  let second := first.next.appendSolve resumeSecond secondBound
  let fork := initial.appendSolve resumeSecond secondBound
  let joint := initial.appendSolve (resumeFirst++resumeSecond) bothBound
  let fresh := FiniteCapacityFlow.CutReuse.start 6 (resumeBase++resumeFirst++resumeSecond) resume_bounded
    (source := 0) (sink := 1) (by decide) (by decide) (by decide)
  unless initial.minimum == 1 && first.next.minimum == 3 && fork.next.minimum == 5 &&
      second.next.minimum == 8 && second.next.minimum == joint.next.minimum && joint.next.minimum == fresh.minimum &&
      joint.next.run.augmentations == 3 && fresh.run.augmentations == 2 &&
      joint.next.run.residual.capacity 3 5 == 1 do
    throw (IO.userError "the persistent branching or extra-augmentation example changed")
  IO.println "Two successive edits and a separate branch preserved their distinct states. One joint warm update took 3 augmentations versus 2 fresh."

private def repeatedArc : WeightedArc := ⟨2,3,1⟩

private def compactInputs (copies scale : Nat) : List WeightedArc :=
  List.replicate copies ⟨0,2,2*scale⟩ ++ [⟨2,1,2*copies*scale⟩,⟨2,0,scale⟩,⟨2,2,8*scale⟩,⟨3,4,0⟩]

private theorem compactInputs_bounded (copies scale : Nat) : ∀ a ∈ compactInputs copies scale, a.bounded 5 := by
  intro a used
  simp only [compactInputs,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with ⟨_,rfl⟩ | rfl | rfl | rfl | rfl <;> simp [WeightedArc.bounded]

private theorem sameCutsDifferentRetirements (side : Nat → Bool) :
    let split : List WeightedArc := [⟨0,1,1⟩,⟨0,1,1⟩]
    let merged : List WeightedArc := [⟨0,1,2⟩]
    (split.map (·.crossing side)).sum = (merged.map (·.crossing side)).sum ∧
    (side 0 = true → side 1 = false →
      ((split.eraseIdx 0).map (·.crossing side)).sum = 1 ∧ ((merged.eraseIdx 0).map (·.crossing side)).sum = 0) := by
  cases root : side 0 <;> cases sink : side 1 <;> simp [WeightedArc.crossing,root,sink]

private def compactColdStart : IO Unit := do
  for copies in [0,1,128,8192] do
    let arcs := compactInputs copies span
    let bounded := compactInputs_bounded copies span
    let beginTime ← IO.monoNanosNow
    let old ← IO.mkRef (FiniteCapacityFlow.CutReuse.start 5 arcs bounded (source := 0) (sink := 1)
      (by decide) (by decide) (by decide))
    let middle ← IO.monoNanosNow
    let compact ← IO.mkRef (FiniteCapacityFlow.CutReuse.startCompact 5 arcs bounded (source := 0) (sink := 1)
      (by decide) (by decide) (by decide))
    let stop ← IO.monoNanosNow
    let reference ← old.get
    let result ← compact.get
    let small := (SparseNetwork.ofArcs 5 arcs).positiveArcs
    let vertices := List.range 5
    unless small.length == (if copies == 0 then 2 else 4) && result.minimum == 2*copies*span &&
        result.minimum == reference.minimum && result.run.augmentations == reference.run.augmentations &&
        result.run.residual.slotCount == reference.run.residual.slotCount &&
        vertices.all (fun i => result.rows.vertices i == reference.rows.vertices i &&
          result.run.cut.reached i == reference.run.cut.reached i && vertices.all (fun j =>
            result.run.residual.capacity i j == reference.run.residual.capacity i j)) do
      throw (IO.userError "the compact cold start changed the reference checkpoint")
    for mask in List.range 32 do
      let side := mask.testBit
      unless (small.map (·.crossing side)).sum == (arcs.map (·.crossing side)).sum do
        throw (IO.userError "a cut price changed under aggregate capacities")
    IO.println s!"{arcs.length} occurrences, {small.length} positive directed pairs, all 32 cuts matched. Cold starts took {(middle-beginTime)/1000} and {(stop-middle)/1000} µs."

private def compactOccurrenceEdit : IO Unit := do
  let arcs := compactInputs 2 1
  let initial := FiniteCapacityFlow.CutReuse.startCompact 5 arcs (compactInputs_bounded 2 1)
    (source := 0) (sink := 1) (by decide) (by decide) (by decide)
  let index := FiniteCapacityFlow.OccurrenceIndex.build 2 arcs
  match found : index.lookup 0 2 with
  | none => throw (IO.userError "the original parallel arcs lost their edit addresses")
  | some entry =>
    have inside := (List.getElem?_eq_some_iff.mp entry.property).choose
    have selected := (List.getElem?_eq_some_iff.mp entry.property).choose_spec
    let edit := FiniteCapacityFlow.CutReuse.DecreaseEdit.atIndex arcs ⟨entry.val,inside⟩ ⟨0,2,2⟩ selected 2
      (by decide) initial.bounded
    let retired := index.retireHead 0 2 entry.val (index.lookup_head 0 2 found) (by decide)
    let changed := initial.decrease edit
    let restored := (changed.appendSolve [edit.removed] (fun a used =>
      (List.mem_singleton.mp used).symm ▸ edit.bounded)).next
    unless entry.val == 1 && (retired.lookup 0 2).map Subtype.val == some 0 && index.count == retired.count &&
        initial.minimum == 4 && changed.minimum == 2 && restored.minimum == 4 && changed.rows.contains 0 2 do
      throw (IO.userError "retiring one original occurrence also changed the other occurrence or the parent branch")
    IO.println "A compact cold start retained both parallel occurrence IDs. Retiring ordinal 1 kept ordinal 0 and changed the cut from 4 to 2."

private def parallelHistory {arcs : List WeightedArc}
    (state : FiniteCapacityFlow.CutReuse.Session 8 arcs 0 1) : Nat → Bool
  | 0 => state.minimum == 1 && state.rows.rowCount == 4 && state.rows.vertices 0 == [1] && state.rows.vertices 1 == [0] &&
      state.rows.vertices 2 == [3] && state.rows.vertices 3 == [2] && state.rows.vertices 4 == []
  | count+1 =>
    let edit := state.appendSolve [repeatedArc] (fun a used => by
      have same := List.mem_singleton.mp used
      subst a
      unfold repeatedArc WeightedArc.bounded
      decide)
    edit.next.run.augmentations == 0 && parallelHistory edit.next count

private def longParallelHistory : IO Unit := do
  let initial := FiniteCapacityFlow.CutReuse.start 8 [⟨0,1,1⟩] (fun a used => by
    have same := List.mem_singleton.mp used
    subst a
    unfold WeightedArc.bounded
    decide) (source := 0) (sink := 1) (by decide) (by decide) (by decide)
  let count := 8192
  unless parallelHistory initial count && initial.rows.rowCount == 2 && initial.rows.vertices 2 == [] do
    throw (IO.userError "parallel edits enlarged the neighbor index or changed the initial branch")
  let high := 2^40
  let base := FiniteCapacityFlow.PersistentNeighbors.ofArcs [⟨1,high,1⟩]
  let left := base.grow [⟨high,1,3⟩,⟨high,high,1⟩,⟨high,7,0⟩]
  let right := base.grow [⟨high,5,1⟩,⟨5,high,1⟩]
  unless base.rowCount == 2 && base.vertices high == [1] && left.rowCount == 2 && left.vertices high == [1,high] &&
      right.rowCount == 3 && right.vertices high == [1,5] && right.contains 5 high && !left.contains high 7 do
    throw (IO.userError "sparse neighbor branches disagreed on ordering, support, or a distant row")
  IO.println s!"{count} warm parallel edits kept four indexed rows, four neighbors and zero additional augmentations."
  IO.println s!"Forked neighbor lookups used the explicit vertex {high}, with a self-loop, reverse arcs and a zero arc."

private def decreaseArc (amount : Nat) : WeightedArc := ⟨0,2,amount⟩

private theorem decreaseArc_bounded (amount : Nat) : (decreaseArc amount).bounded 4 := by
  change 0 < 4 ∧ 2 < 4
  decide

private theorem decreaseFits (rest : List WeightedArc) (fits : ∀ a ∈ rest, a.bounded 4) (amount : Nat) :
    ∀ a ∈ decreaseArc amount :: rest, a.bounded 4 :=
  fun a used =>
    (List.mem_cons.mp used).elim (fun eq => eq.symm ▸ decreaseArc_bounded _) (fits a)

private def decreaseSession (rest : List WeightedArc) (fits : ∀ a ∈ rest, a.bounded 4) (amount : Nat) :
    FiniteCapacityFlow.CutReuse.Session 4 (decreaseArc amount :: rest) 0 1 :=
  FiniteCapacityFlow.CutReuse.start 4 _ (decreaseFits rest fits amount)
    (by decide) (by decide) (by decide)

private def twoRoutes (direct alternate downstream : Nat) :=
  let rest : List WeightedArc := [⟨2,1,5⟩,⟨0,3,alternate⟩,⟨3,2,downstream⟩]
  have fits (a : WeightedArc) (used : a ∈ rest) : a.bounded 4 := by
    simp only [rest,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> simp [WeightedArc.bounded]
  decreaseSession rest fits direct

private theorem separate_decreases_can_conflict :
    (twoRoutes 5 5 5).minimum = 5 ∧ (twoRoutes 0 5 5).minimum = 5 ∧
      (twoRoutes 5 0 5).minimum = 5 ∧ (twoRoutes 0 0 5).minimum = 0 := by decide +kernel

private def decreaseChecks : IO Unit := do
  for alt in [0,3,5] do
    let old := twoRoutes 5 alt alt
    let answer := old.minimumAfterDecrease (decreaseArc 5) (decreaseArc_bounded 5)
    unless old.minimum == 5 && old.run.residual.capacity 0 2 == 0 && answer == alt do
      throw (IO.userError "a reduction failed to distinguish no, partial, and full rerouting")
  let mut covered := 0
  let mut detoured := 0
  let mut loses := 0
  let mut cancelled := 0
  for mask in List.range (2^edits.length) do
    let rest := editedBase++selectedArcs edits mask
    have fits (a : WeightedArc) (used : a ∈ rest) : a.bounded 4 :=
      (List.mem_append.mp used).elim (editedBase_bounded a) (selectedArcs_bounded mask a)
    let old := decreaseSession rest fits 5
    for amount in ([0,1,3,5] : List (Fin 6)) do
      let current := (decreaseSession rest fits (5-amount)).minimum
      let answer := old.minimumAfterDecrease (decreaseArc amount) (decreaseArc_bounded amount)
      let edit := FiniteCapacityFlow.CutReuse.DecreaseEdit.atOccurrence [] rest (decreaseArc 5) (↑amount)
        (Nat.le_of_lt_succ amount.isLt) (decreaseFits rest fits 5)
      let latest := old.decrease edit
      let reusable := old.tryDecreaseCovered edit
      match (old.repairDecrease edit).val with
      | .kept kept _ _ =>
        unless kept.minimum == current && current == old.minimum do
          throw (IO.userError "multi-route repair returned the wrong terminal value")
      | .loses seed _ plan _ =>
        loses := loses+1
        let side := plan.loss.cut.reached
        let score := ((decreaseArc (5-amount)::rest).map (fun arc => arc.crossing side)).sum
        unless current < old.minimum && seed.minimum-plan.loss.amount == current && score == current &&
            side 0 && !side 1 && side 2 == false && latest.minimum == current &&
            latest.run.residual.slotCount == seed.run.residual.slotCount do
          throw (IO.userError "the blocked cut or its exact loss disagreed with the reference")
        if let some reverse := plan.tryReverse then
          cancelled := cancelled+1
          unless reverse.minimum == current && reverse.run.augmentations == 1 do
            throw (IO.userError "a one-path cancellation did not recover a terminal checkpoint")
      let costs := (List.range 4).map fun side =>
        ((decreaseArc (5-amount)::rest).map (fun a => a.crossing (fun i =>
          (i == 0) || (i == 2 && side.testBit 0) || (i == 3 && side.testBit 1)))).sum
      unless answer == current && latest.minimum == answer && old.minimumByRepair edit == answer &&
          costs.all (fun cost => answer ≤ cost) && costs.contains answer &&
          reusable.isSome == decide (↑amount ≤ old.run.residual.capacity 0 2) do
        throw (IO.userError s!"single-arc decrease disagreed with the reference for mask {mask}, amount {amount}")
      if let some trial := reusable then
        covered := covered+1
        unless trial.run.augmentations == 0 && trial.minimum == old.minimum && trial.run.residual.capacity 0 2 ==
            old.run.residual.capacity 0 2-amount do
          throw (IO.userError "the covered reduction changed flow or did not update the residual")
      else if let some trial := old.tryDecreaseDetour edit then
        detoured := detoured+1
        unless trial.minimum == old.minimum && trial.run.residual.capacity 0 2 == 0 do
          throw (IO.userError "a detour did not preserve the minimum or cover the residual shortfall")
  IO.println s!"1024 decreases matched cold solves and explicit cuts. Direct repair handled {covered}, {detoured} allow one detour, and {loses} strictly lose value."
  IO.println s!"One reverse path recovered a decreased terminal checkpoint in {cancelled} of the {loses} loss cases."

private def decreaseBranch : IO Unit := do
  let direct : WeightedArc := ⟨0,1,2⟩
  let middle : WeightedArc := ⟨2,3,4⟩
  let arcs := [direct,middle]
  have bounded (a : WeightedArc) (used : a ∈ arcs) : a.bounded 4 := by
    simp only [arcs,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> simp [direct,middle,WeightedArc.bounded]
  let initial := FiniteCapacityFlow.CutReuse.start 4 arcs bounded (source := 0) (sink := 1)
    (by decide) (by decide) (by decide)
  let erase := FiniteCapacityFlow.CutReuse.DecreaseEdit.atOccurrence [direct] [] middle 4 (by decide) bounded
  let some removed := initial.tryDecreaseCovered erase
    | throw (IO.userError "a completely unused arc could not be removed locally")
  let additions : List WeightedArc := [⟨0,2,3⟩,⟨3,1,3⟩]
  have fits (a : WeightedArc) (used : a ∈ additions) : a.bounded 4 := by
    simp only [additions,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> unfold WeightedArc.bounded <;> decide
  let originalBranch := (initial.appendSolve additions fits).next
  let removedBranch := (removed.appendSolve additions fits).next
  let restored := (removedBranch.appendSolve [middle] (fun a used => by
    have eq := List.mem_singleton.mp used
    subst a
    change 2 < 4 ∧ 3 < 4
    decide)).next
  unless removed.minimum == 2 && removed.run.augmentations == 0 && removed.rows.rowCount == 2 &&
      !removed.rows.contains 2 3 && !removed.rows.contains 3 2 && initial.rows.contains 2 3 &&
      originalBranch.minimum == 5 && removedBranch.minimum == 2 && restored.minimum == 5 &&
      restored.rows.contains 2 3 && restored.rows.contains 3 2 do
    throw (IO.userError "a deletion followed by a branched append failed to preserve endpoint identity")
  IO.println "A covered deletion erased both neighbor entries. The old and reduced branches then reached values 5 and 2; re-adding the pair restored 5."

private def detourBranch : IO Unit := do
  let arc := decreaseArc 5
  let alternative : List WeightedArc := [⟨2,1,5⟩,⟨0,3,5⟩,⟨3,2,5⟩]
  have fits (a : WeightedArc) (used : a ∈ alternative) : a.bounded 4 := by
    simp only [alternative,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> simp [WeightedArc.bounded]
  let old := decreaseSession alternative fits 5
  let edit := FiniteCapacityFlow.CutReuse.DecreaseEdit.atOccurrence [] alternative arc 5 (by decide)
    (decreaseFits alternative fits 5)
  let some detoured := old.tryDecreaseDetour edit
    | throw (IO.userError "the single alternative route should carry the old flow")
  let additions : List WeightedArc := [⟨0,2,2⟩,⟨2,1,2⟩]
  have bounded (a : WeightedArc) (used : a ∈ additions) : a.bounded 4 := by
    simp only [additions,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> simp [WeightedArc.bounded]
  let next := (detoured.appendSolve additions bounded).next
  unless (old.tryDecreaseCovered edit).isNone && old.run.residual.capacity 0 3 == 5 &&
      detoured.run.residual.capacity 0 3 == 0 && detoured.run.residual.capacity 3 0 == 5 &&
      detoured.run.residual.capacity 3 2 == 0 && detoured.run.residual.capacity 2 3 == 5 &&
      !detoured.rows.contains 0 2 && detoured.minimum == 5 && next.minimum == 7 && next.run.augmentations == 1 do
    throw (IO.userError "the rerouted certificate failed subsequent edits")
  IO.println "One detour preserved value 5 and allowed a warm increase to 7."

private def splitDetours (scale : Nat) : IO Unit := do
  let arc := decreaseArc (5*scale)
  let splitRoutes : List WeightedArc :=
    [⟨2,1,5*scale⟩,⟨0,3,3*scale⟩,⟨3,2,3*scale⟩,⟨0,4,3*scale⟩,⟨4,2,3*scale⟩]
  have splitFits (a : WeightedArc) (used : a ∈ arc::splitRoutes) : a.bounded 5 := by
    simp only [arc,decreaseArc,splitRoutes,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [WeightedArc.bounded]
  let split := FiniteCapacityFlow.CutReuse.start 5 (arc::splitRoutes) splitFits (source := 0) (sink := 1)
    (by decide) (by decide) (by decide)
  let splitEdit := FiniteCapacityFlow.CutReuse.DecreaseEdit.atOccurrence [] splitRoutes arc (5*scale) (Nat.le_refl _) splitFits
  let .kept next _ rounds := (split.repairDecrease splitEdit).val
    | throw (IO.userError "two jointly sufficient routes should preserve the value")
  let extra : WeightedArc := ⟨2,1,scale⟩
  let resumed := (next.appendSolve [extra] (fun a used => by
    obtain rfl := List.mem_singleton.mp used
    change 2 < 5 ∧ 1 < 5
    decide)).next
  unless (split.tryDecreaseCovered splitEdit).isNone && (split.tryDecreaseDetour splitEdit).isNone &&
      next.minimum == 5*scale && rounds == 2 && !next.rows.contains 0 2 &&
      next.run.residual.capacity 0 3 == 0 && next.run.residual.capacity 0 4 == scale &&
      resumed.minimum == 6*scale && resumed.run.augmentations == 1 && split.run.residual.capacity 0 3 == 3*scale do
    throw (IO.userError "the last replacement route was not clipped to the remaining need")
  IO.println s!"Two detours preserved {5*scale} units. A warm append used the remaining {scale} capacity."

private def partialDetourLoss (scale : Nat) : IO Unit := do
  let rest : List WeightedArc := [⟨2,1,5*scale⟩,⟨0,3,3*scale⟩,⟨3,2,3*scale⟩]
  have fits (a : WeightedArc) (used : a ∈ rest) : a.bounded 4 := by
    simp only [rest,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> simp [WeightedArc.bounded]
  let old := decreaseSession rest fits (5*scale)
  let edit := FiniteCapacityFlow.CutReuse.DecreaseEdit.atOccurrence [] rest (decreaseArc (5*scale)) (5*scale) (Nat.le_refl _)
    (decreaseFits rest fits (5*scale))
  let .loses _ _ plan rounds := (old.repairDecrease edit).val
    | throw (IO.userError "three rerouted units cannot preserve the value of five")
  let some next := plan.tryReverse
    | throw (IO.userError "the unique loss should be cancellable along one reverse path")
  let resumed := (next.appendSolve [decreaseArc (2*scale)] (fun a used =>
    (List.mem_singleton.mp used).symm ▸ decreaseArc_bounded _)).next
  unless rounds == 1 && plan.loss.amount == 2*scale && (old.decrease edit).minimum == 3*scale &&
      next.minimum == 3*scale && resumed.minimum == 5*scale && resumed.run.augmentations == 1 && old.minimum == 5*scale do
    throw (IO.userError "the cut after a partial reroute failed to certify strict loss")
  IO.println s!"After a partial detour, the cut certified loss {2*scale}. One reverse path repaired the flow and a warm append restored {5*scale}."

private def cancellationNeedsTwoPaths (scale : Nat) : IO Unit := do
  let arc : WeightedArc := ⟨2,3,5*scale⟩
  let rest : List WeightedArc := [⟨0,4,2*scale⟩,⟨4,2,2*scale⟩,⟨0,5,3*scale⟩,⟨5,2,3*scale⟩,⟨3,1,5*scale⟩]
  have fits (a : WeightedArc) (used : a ∈ arc::rest) : a.bounded 6 := by
    simp only [arc,rest,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [WeightedArc.bounded]
  let old := FiniteCapacityFlow.CutReuse.start 6 (arc::rest) fits (source := 0) (sink := 1)
    (by decide) (by decide) (by decide)
  let edit := FiniteCapacityFlow.CutReuse.DecreaseEdit.atOccurrence [] rest arc (5*scale) (Nat.le_refl _) fits
  let .loses _ _ plan rounds := (old.repairDecrease edit).val
    | throw (IO.userError "the interior bottleneck deletion should drop the value")
  let lowered := (plan.cancel).val
  unless rounds == 0 && plan.loss.amount == 5*scale && plan.loss.cut.reached 2 && !plan.loss.cut.reached 3 &&
      plan.tryReverse.isNone && old.minimumByRepair edit == 0 && lowered.minimum == 0 &&
      lowered.run.augmentations == 2 && (old.decrease edit).run.augmentations == 2 &&
      !lowered.rows.contains 2 3 && lowered.run.residual.slotCount == old.run.residual.slotCount do
    throw (IO.userError "the two-path cancellation failed to reuse the old slots and close the cut")
  let smallerEdit := FiniteCapacityFlow.CutReuse.DecreaseEdit.atOccurrence [] rest arc (2*scale)
    (Nat.mul_le_mul_right scale (by decide)) fits
  let .loses _ _ smallerPlan _ := (old.repairDecrease smallerEdit).val
    | throw (IO.userError "even partial reduction of the interior bottleneck should drop the value")
  let some next := smallerPlan.tryReverse
    | throw (IO.userError "an interior decrease of two should fit one reverse path")
  unless next.minimum == 3*scale && next.run.residual.capacity 2 3 == 0 && next.run.residual.capacity 3 2 == 3*scale &&
      next.rows.contains 2 3 && old.minimum == 5*scale do
    throw (IO.userError "partial cancellation incorrectly removed the interior edge or changed the old branch")
  let clippedEdit := FiniteCapacityFlow.CutReuse.DecreaseEdit.atOccurrence [] rest arc (4*scale)
    (Nat.mul_le_mul_right scale (by decide)) fits
  let clipped := old.decrease clippedEdit
  let restored := (clipped.appendSolve [clippedEdit.removed] (fun a used =>
    (List.mem_singleton.mp used).symm ▸ clippedEdit.bounded)).next
  unless clipped.minimum == scale && clipped.run.augmentations == 2 && clipped.run.residual.capacity 2 5 == scale &&
      restored.minimum == 5*scale && old.run.residual.capacity 3 2 == 5*scale do
    throw (IO.userError "clipped cancellation or its subsequent append changed the unedited branch")
  IO.println s!"Two reverse paths cancelled {5*scale} units. A partial cancellation retained {scale}, and a warm append restored the old optimum."

private def detourUsesReverse : IO Unit := do
  let arc := decreaseArc 2
  let routes : List WeightedArc := [⟨2,1,2⟩,⟨0,3,1⟩,⟨0,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨4,5,1⟩,⟨5,2,1⟩,⟨6,2,1⟩]
  have bounded (a : WeightedArc) (used : a ∈ arc::routes) : a.bounded 7 := by
    simp only [arc,decreaseArc,routes,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [WeightedArc.bounded]
  let old := FiniteCapacityFlow.CutReuse.start 7 (arc::routes) bounded (source := 0) (sink := 1)
    (by decide) (by decide) (by decide)
  let edit := FiniteCapacityFlow.CutReuse.DecreaseEdit.atOccurrence [] routes arc 2 (by decide) bounded
  let .kept next _ rounds := (old.repairDecrease edit).val
    | throw (IO.userError "repair lost the value when a reverse route could have recovered it")
  unless next.minimum == 2 && rounds == 2 && next.run.residual.capacity 3 5 == 1 &&
      next.run.residual.capacity 3 6 == 0 && next.run.residual.capacity 4 5 == 0 do
    throw (IO.userError "the second route did not undo the first route's middle edge")
  IO.println "A second detour reversed the first detour's middle edge while preserving both flow units."

private def uniquePrize : Prize shortWidths := ⟨0,1,2,by decide,by decide,1⟩
private def tiedPrize : Prize shortWidths := ⟨0,0,1,by decide,by decide,1⟩

private def localEdit : Seam shortWidths := ⟨0,1,0,0⟩
private def missingEdit : Seam shortWidths := ⟨0,2,0,0⟩

private def seamChanges : IO Unit := do
  let prizes := [tiedPrize,uniquePrize]
  let old := prepareSeams [] prizes
  let oldModel := solve [] prizes
  unless old.score == 1 && !fits [localEdit] oldModel.threshold do
    throw (IO.userError "the tied example needs a different optimum after the edit")
  match old.checkAppend [localEdit] with
  | .keeps t _ _ _ =>
    unless fits [localEdit] t && (t 0).val == 0 && reward prizes t == old.score &&
        (solve [localEdit] prizes).value == old.score do
      throw (IO.userError "seam check returned an invalid replacement threshold")
  | _ => throw (IO.userError "a retained seam should preserve the tied optimum")
  match old.checkAppend [missingEdit] with
  | .missingCuts _ => pure ()
  | _ => throw (IO.userError "an unnamed cutoff should be reported as missing")
  let strict := prepareSeams [] [uniquePrize]
  match strict.checkAppend [localEdit] with
  | .loses _ =>
    unless strict.score == 1 && (solve [localEdit] [uniquePrize]).value == 0 do
      throw (IO.userError "the retained seam should remove the unique optimum")
  | _ => throw (IO.userError "a retained seam with strict change should be rejected for reuse")
  IO.println "Seam edits preserved a tie with a new threshold, detected strict loss, and reported an unretained cut name."

private def sequencePrizes : List (Prize shortWidths) :=
  [tiedPrize,⟨0,1,2,by decide,by decide,2⟩,⟨0,2,3,by decide,by decide,2⟩]

private def firstSeam : Seam shortWidths := ⟨0,2,0,1⟩
private def unstoredSeam : Seam shortWidths := ⟨1,1,0,0⟩

private def historyChanges : IO Unit := do
  let initial := prepareHistory [] sequencePrizes
  let some first := initial.append [firstSeam] | throw (IO.userError "the first seam has retained cutoffs")
  let some second := first.append [localEdit] | throw (IO.userError "the second seam has retained cutoffs")
  let some fork := initial.append [localEdit] | throw (IO.userError "the branch has retained cutoffs")
  let firstModel := first.threshold.val
  let finalModel := second.threshold.val
  let forkModel := fork.threshold.val
  unless initial.value == 2 && first.value == 2 && second.value == 1 && fork.value == 2 &&
      first.augmentations == 0 && second.augmentations > 0 &&
      (firstModel 0).val == 1 && (finalModel 0).val == 0 && (forkModel 0).val == 2 &&
      fits [firstSeam,localEdit] finalModel && reward sequencePrizes finalModel == second.value &&
      second.value == (solve [firstSeam,localEdit] sequencePrizes).value &&
      fork.value == (solve [localEdit] sequencePrizes).value && (first.append [unstoredSeam]).isNone do
    throw (IO.userError "the retained-name history disagreed with a fresh seam solve")
  IO.println s!"Two retained-name edits gave widths 2 then 1, using {first.augmentations} then {second.augmentations} warm augmentations. The independent branch kept width 2."

private def historyDeletions : IO Unit := do
  let initial := [firstSeam,localEdit,localEdit]
  let old := prepareEditableHistory initial sequencePrizes
  let some one := old.eraseAt 1 | throw (IO.userError "a middle duplicate should be addressable")
  let some relaxed := one.eraseAt 1 | throw (IO.userError "the second copy should still be present")
  let some fork := old.eraseAt 0 | throw (IO.userError "a sibling deletion should retain the duplicates")
  let some restored := relaxed.append [localEdit] | throw (IO.userError "deletion lost the physical cut names")
  let checked := relaxed.eraseOccurrence ⟨0,by decide⟩ firstSeam rfl
  let some earliest := checked.append [firstSeam] | throw (IO.userError "the initial-only cut names were not reserved")
  unless old.value == 1 && one.value == 1 && relaxed.value == 2 && fork.value == 2 && restored.value == 1 &&
      relaxed.value == (solve [firstSeam] sequencePrizes).value &&
      checked.value == (solve [] sequencePrizes).value && earliest.value == checked.value &&
      fits [firstSeam] relaxed.threshold.val && !fits [localEdit] relaxed.threshold.val &&
      fits [firstSeam,localEdit] restored.threshold.val && reward sequencePrizes relaxed.threshold.val == relaxed.value &&
      old.vertices == relaxed.vertices && old.vertices == earliest.vertices &&
      ((checked.eraseAt 0).isNone && (old.eraseAt 3).isNone) &&
      one.retired == 1 && relaxed.retired == 2 && restored.retired == 2 &&
      old.flow.run.residual.slotCount == checked.flow.run.residual.slotCount do
    throw (IO.userError "editable seam deletion did not preserve identity, the sibling branch, or the joint optimum")
  IO.println "Deleting one copy kept width 1; deleting the last copy raised it to 2. Re-adding it restored width 1."

private def refineHistory (k : Nat) (positive : 0 < k) : IO Unit := do
  let widths : Fin 2 → Nat := fun _ => k+4
  let prizes : List (Prize widths) :=
    [⟨0,1,k+2,by dsimp [widths]; omega,by omega,4⟩,
     ⟨1,1,3,by dsimp [widths]; omega,by decide,3⟩,
     ⟨1,2,2,by dsimp [widths]; omega,by decide,0⟩]
  let restrictRight : Seam widths :=
    ⟨0,⟨k,by simp [widths]⟩,1,⟨0,by simp [widths]⟩⟩
  let restrictLeft : Seam widths :=
    ⟨1,⟨2,by dsimp [widths]; omega⟩,0,⟨k,by simp [widths]⟩⟩
  let old := prepareHistory [] prizes
  let some gap := old.checkCutGap 0 (k+1) 1 (k+2) | throw (IO.userError "the interior cut should be new")
  let fresh := old.refine gap
  let some right := fresh.append [restrictRight] | throw (IO.userError "the inserted source was not found")
  let some left := fresh.append [restrictLeft] | throw (IO.userError "the inserted target was not found")
  let some both := right.append [restrictLeft] | throw (IO.userError "the new address was lost after an append")
  let decoded := right.threshold.val
  let leftModel := left.threshold.val
  let bothModel := both.threshold.val
  let absent : Seam widths := ⟨0,⟨0,by simp [widths]⟩,1,⟨k+3,by simp [widths]⟩⟩
  unless fresh.value == old.value && fresh.value == 7 && fresh.flow.run.augmentations == 0 &&
      fresh.address (0,k+1) == old.graph.vertexCount && fresh.address (1,2) == old.vertices.idxOf (1,2) + 2 &&
      fresh.address (0,1) == old.vertices.idxOf (0,1) + 2 && fresh.address (0,k+2) == old.vertices.idxOf (0,k+2) + 2 &&
      right.address (0,k+1) == both.address (0,k+1) &&
      right.value == 7 && left.value == 7 && both.value == 4 &&
      (decoded 0).val == k+1 && (leftModel 0).val < k+1 &&
      fits [restrictRight] decoded && fits [restrictLeft] leftModel && fits [restrictRight,restrictLeft] bothModel &&
      reward prizes bothModel == both.value &&
      right.value == (solve [restrictRight] prizes).value && left.value == (solve [restrictLeft] prizes).value &&
      both.value == (solve [restrictRight,restrictLeft] prizes).value &&
      (old.append [restrictRight]).isNone && (fresh.append [absent]).isNone &&
      (old.checkCutGap 1 2 1 3).isNone && (old.checkCutGap 0 (k+1) 0 (k+2)).isNone do
    throw (IO.userError "refinement must preserve names and agree with the rebuilt graph and one joint witness")
  IO.println s!"Inserted {k+1} without augmenting. The two branches scored 7 each and their joint constraints scored 4."

private def repeatedRefinement (k : Nat) (positive : 0 < k) : IO Unit := do
  let widths : Fin 2 → Nat := fun _ => k+5
  let prizes : List (Prize widths) :=
    [⟨0,1,k+4,by dsimp [widths]; omega,by omega,4⟩,
     ⟨1,1,3,by dsimp [widths]; omega,by decide,3⟩,
     ⟨1,2,2,by dsimp [widths]; omega,by decide,0⟩]
  let right : Seam widths := ⟨0,⟨k+1,by simp [widths]⟩,1,⟨0,by simp [widths]⟩⟩
  let left : Seam widths := ⟨1,⟨2,by dsimp [widths]; omega⟩,0,⟨k,by simp [widths]⟩⟩
  let base := (prepareHistory [] prizes).toNamed
  let some above := base.checkGap 0 (k+2) 1 (k+4) | throw (IO.userError "the first gap should be present")
  let highFirst := base.refine above
  let some rightOnly := highFirst.append [right] | throw (IO.userError "the newest upper cut was lost")
  let some below := rightOnly.checkGap 0 (k+1) 1 (k+2) | throw (IO.userError "the fresh upper cut cannot bracket an insertion")
  let highThenLow := rightOnly.refine below
  let some joined := highThenLow.append [left] | throw (IO.userError "the new lower cut was lost")
  let some lower := base.checkGap 0 (k+1) 1 (k+4) | throw (IO.userError "the lower-first branch lost the old gap")
  let lowFirst := base.refine lower
  let some leftOnly := lowFirst.append [left] | throw (IO.userError "the lower-first branch lost its new cut")
  let some upper := leftOnly.checkGap 0 (k+2) (k+1) (k+4) | throw (IO.userError "the fresh lower cut cannot bracket an insertion")
  let lowThenHigh := leftOnly.refine upper
  let some other := lowThenHigh.append [right] | throw (IO.userError "the new upper cut was lost in reverse order")
  let decode := joined.threshold.val
  let reverseDecode := other.threshold.val
  unless base.value == 7 && rightOnly.value == 7 && leftOnly.value == 7 &&
      highFirst.augmentations == 0 && lowFirst.augmentations == 0 &&
      highThenLow.augmentations == 0 && lowThenHigh.augmentations == 0 &&
      highThenLow.value == rightOnly.value && lowThenHigh.value == leftOnly.value &&
      joined.value == 4 && joined.value == other.value && joined.value == (solve [left,right] prizes).value &&
      fits [right] highThenLow.threshold.val && fits [left] lowThenHigh.threshold.val &&
      fits [left,right] decode && fits [left,right] reverseDecode && reward prizes decode == reward prizes reverseDecode &&
      joined.address (0,k+2) == base.size && joined.address (0,k+1) == base.size+1 &&
      other.address (0,k+1) == base.size && other.address (0,k+2) == base.size+1 &&
      joined.address (1,2) == base.address (1,2) && other.address (1,2) == base.address (1,2) &&
      joined.size == base.size+2 && (rightOnly.checkGap 0 (k+1) 1 (k+4)).isNone &&
      (base.append [left,right]).isNone && (leftOnly.append [right]).isNone do
    throw (IO.userError "interleaved refinement changed the stable addresses or the joint optimum")
  IO.println s!"Repeated cuts {k+1}, {k+2} bracketed each other in both schedules, with a joint optimum of 4."

private def longRefinement : IO Unit := do
  let widths : Fin 1 → Nat := fun _ => span+1
  let prizes : List (Prize widths) := [⟨0,1,span+1,by decide,by decide,1⟩]
  let base := (prepareHistory [] prizes).toNamed
  let mut state := base
  for i in List.range 64 do
    let some gap := state.checkGap 0 (i+2) (i+1) (span+1)
      | throw (IO.userError s!"the preceding insertion did not register its name at step {i}")
    let next := state.refine gap
    let oldBit := state.flow.run.cut.reached
    let nextBit := next.flow.run.cut.reached
    unless next.size == base.size+i+1 && next.augmentations == 0 && next.value == 1 &&
        next.flow.run.cut.search.size == base.size && next.flow.run.cut.adjusted.size == i+1 &&
        nextBit state.size == oldBit (state.address (0,i+1)) &&
        (List.range state.size).all (fun j => nextBit j == oldBit j) do
      throw (IO.userError "an insertion changed an old cut bit, replaced its search, or lost value")
    state := next
  let seam : Seam widths := ⟨0,⟨64,by decide⟩,0,⟨0,by decide⟩⟩
  let some next := state.append [seam] | throw (IO.userError "the last cut cannot serve as a trigger")
  let shiftBack : Seam widths := ⟨0,⟨span,by decide⟩,0,⟨64,by decide⟩⟩
  let some searched := state.append [shiftBack] | throw (IO.userError "the upper cutoff or the last inserted cutoff was lost")
  unless (next.threshold.val 0).val == 65 && next.value == (solve [seam] prizes).value &&
      state.address (0,2) == base.size && next.address (0,65) == base.size+63 &&
      state.keys.length == base.keys.length+64 &&
      state.flow.run.residual.slotCount ≤ base.flow.run.residual.slotCount+4*64 &&
      next.flow.run.cut.search.size == base.size && next.flow.run.cut.adjusted.size == 64 &&
      !fits [shiftBack] state.threshold.val && fits [shiftBack] searched.threshold.val &&
      searched.value == (solve [shiftBack] prizes).value && searched.value == state.value &&
      searched.augmentations == 0 && searched.flow.run.cut.search.size == state.size &&
      searched.flow.run.cut.adjusted.isEmpty do
    throw (IO.userError "the long refinement chain lost a stored address or disagreed with a rebuilt solve")
  IO.println s!"64 refinements stored {state.flow.run.cut.adjusted.size} cut bits over the original search. One append reused them at threshold 65; a crossing append searched for a replacement cut without augmenting."

private def refineAndRemoveShortcut (scale : Nat) : IO Unit := do
  let weight := 5*scale
  let shortcut : WeightedArc := ⟨2,3,weight⟩
  let traffic : List WeightedArc := [⟨0,2,2*scale⟩,⟨3,1,3*scale⟩]
  have bounded (a : WeightedArc) (used : a ∈ shortcut::traffic) : a.bounded 4 := by
    simp only [traffic,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> simp [shortcut,WeightedArc.bounded]
  let old := FiniteCapacityFlow.CutReuse.start 4 (shortcut::traffic) bounded (source := 0) (sink := 1)
    (by decide) (by decide) (by decide)
  if obey : old.run.cut.reached 2 = true → old.run.cut.reached 3 = true then
    let full := old.bridgeClosed 2 3 weight (by decide) (by decide) obey
    let links := FiniteCapacityFlow.CutReuse.bridgeArcs 4 2 3 weight
    let edit := FiniteCapacityFlow.CutReuse.DecreaseEdit.atOccurrence [] (traffic++links) shortcut weight (Nat.le_refl _) full.bounded
    let some searched := full.tryDecreaseDetour edit
      | throw (IO.userError "the fresh two-edge bridge should carry the old shortcut flow")
    have room := old.bridgeClosed_capacity weight (by decide : 2 < 4) (by decide : 3 < 4) obey
    let repaired := (full.decreaseThrough edit 4 (by decide) (by change 2 ≠ 4; decide) (by change 4 ≠ 3; decide)
      (Nat.le_trans (Nat.sub_le ..) room.1) (Nat.le_trans (Nat.sub_le ..) room.2)).val
    let doubled := full.append [shortcut] (fun a used => by
      obtain rfl := List.mem_singleton.mp used
      change 2 < 5 ∧ 3 < 5
      decide)
    let removeCopy := FiniteCapacityFlow.CutReuse.DecreaseEdit.atIndex _ ⟨0,by simp [traffic,links]⟩
      shortcut rfl weight (Nat.le_refl _) doubled.bounded
    let single := doubled.tryDecreaseCovered removeCopy
    let some single := single | throw (IO.userError "a second shortcut should cover one deletion")
    let retained := (single.releaseEmptyPair 2 3).val
    for mask in List.range 8 do
      let side := fun i => i == 0 || (i == 2 && mask.testBit 0) || (i == 3 && mask.testBit 1) ||
        (i == 4 && mask.testBit 2)
      let cost (arcs : List WeightedArc) := (arcs.map (fun (a : WeightedArc) => a.crossing side)).sum
      unless min weight (cost (shortcut::(traffic++links))) == min weight (cost (traffic++links)) do
        throw (IO.userError "removing a bridged shortcut changed a cut below the hard weight")
    unless 0 < scale && old.minimum == 2*scale && full.minimum == old.minimum &&
        full.run.residual.capacity 2 3 == 3*scale && repaired.minimum == full.minimum &&
        repaired.run.residual.capacity 2 3 == 0 && repaired.run.residual.capacity 2 4 == 3*scale &&
        repaired.run.residual.capacity 4 3 == 3*scale && !repaired.rows.contains 2 3 &&
        (List.range 5).all (fun i => (List.range 5).all (fun j =>
          repaired.run.residual.capacity i j == searched.run.residual.capacity i j)) &&
        repaired.run.cut.adjusted.size == 1 && repaired.run.cut.search.size == 4 && repaired.run.augmentations == 0 &&
        retained.run.residual.capacity 2 3 == 3*scale && retained.run.residual.capacity 3 2 == 2*scale &&
        retained.rows.contains 2 3 && retained.run.residual.slots.contains (2,3) do
      throw (IO.userError "the shortcut removal did not reuse the bridge or preserve the cut value")
    IO.println s!"At scale {scale}, the specified two hops rerouted {2*scale} units and matched the searched residual on every pair."
  else
    throw (IO.userError "the original minimum cut crossed a shortcut heavier than its total value")

private def successiveReplacements : IO Unit := do
  let widths : Fin 1 → Nat := fun _ => span+2
  let prizes : List (Prize widths) := [⟨0,1,span+1,by decide,by decide,1⟩]
  let base := (prepareHistory [] prizes).toNamed
  let indexed := base.indexShortcuts
  let some gap := base.checkGap 0 2 1 (span+1) | throw (IO.userError "missing initial gap")
  let some first := indexed.lookup gap | throw (IO.userError "missing initial shortcut")
  let kept := indexed.refine gap
  let some keptGap := kept.state.checkGap 0 3 2 (span+1) | throw (IO.userError "the kept branch lost its new gap")
  let some keptSecond := kept.lookup keptGap | throw (IO.userError "the keep branch did not index its new shortcut")
  let some firstBranch := indexed.refineReplacing gap | throw (IO.userError "initial replacement failed")
  let one := firstBranch.state
  let some inner := one.checkGap 0 3 2 (span+1) | throw (IO.userError "missing new gap")
  let some second := firstBranch.lookup inner | throw (IO.userError "missing bridge arc")
  let some secondBranch := firstBranch.refineReplacing inner | throw (IO.userError "second replacement failed")
  let two := secondBranch.state
  let seam : Seam widths := ⟨0,⟨2,by decide⟩,0,⟨0,by decide⟩⟩
  let some joined := two.append [seam] | throw (IO.userError "the retired arc hid a stable cut address")
  let restore : Seam widths := ⟨0,⟨1,by decide⟩,0,⟨span,by decide⟩⟩
  let some restoredBranch := secondBranch.append [restore] | throw (IO.userError "a reclaimed pair could not be reactivated")
  let restored := restoredBranch.state
  let again := (one.address (0,2),one.address (0,span+1))
  let repeated : Seam widths := ⟨0,⟨0,by decide⟩,0,⟨span,by decide⟩⟩
  let some parallel := indexed.append [repeated] | throw (IO.userError "a parallel arc could not be indexed")
  let some parallelGap := parallel.state.checkGap 0 2 1 (span+1) | throw (IO.userError "the parallel arc erased its gap")
  let some duplicate := parallel.lookup parallelGap | throw (IO.userError "the duplicate shortcut was lost")
  let some peeled := parallel.refineReplacing parallelGap | throw (IO.userError "the duplicate could not be retired")
  let old := base.shortcut gap
  unless base.value == one.value && one.value == two.value && joined.value == (solve [seam] prizes).value &&
      (joined.threshold.val 0).val == 3 && !two.flow.rows.contains (base.address (0,1)) (base.address (0,span+1)) &&
      !two.flow.rows.contains (one.address (0,2)) (one.address (0,span+1)) &&
      base.flow.rows.contains (base.address (0,1)) (base.address (0,span+1)) &&
      two.address (0,2) == one.address (0,2) && two.address (0,3) == one.size &&
      two.flow.run.cut.adjusted.size == 2 && two.flow.run.cut.search.size == base.size &&
      two.flow.run.residual.slotCount == base.flow.run.residual.slotCount+4 &&
      !two.flow.run.residual.slots.contains again && !two.flow.run.residual.slots.contains again.swap &&
      restored.flow.run.residual.slots.contains again && restored.flow.run.residual.slots.contains again.swap &&
      restored.value == two.value &&
      (secondBranch.directory.lookup again.1 again.2).isNone &&
      (restoredBranch.directory.lookup again.1 again.2).map (·.val) == some secondBranch.directory.count &&
      duplicate.val == indexed.directory.count &&
      keptSecond.val == second.val && kept.directory.count == firstBranch.directory.count &&
      (kept.directory.lookup old.tail old.head).map (·.val) == some first.val &&
      (peeled.directory.lookup old.tail old.head).map (·.val) == some first.val &&
      (parallel.lookup parallelGap).map (·.val) == some duplicate.val &&
      (base.findShortcut gap).map (·.val) == some first.val &&
      (one.findShortcut inner).map (·.val) == some second.val &&
      ((two.arcs ())[first.val]?).map (·.capacity) == some 0 &&
      ((two.arcs ())[second.val]?).map (·.capacity) == some 0 do
    throw (IO.userError "successive replacements lost a cut identity or left a retired adjacency alive")
  IO.println "Two indexed replacements reclaimed four slots. A reactivated pair received a new ordinal, while retiring a parallel copy preserved the old ordinal."

private def longIndexedRefinement : IO Unit := do
  let widths : Fin 1 → Nat := fun _ => span+2
  let prizes : List (Prize widths) := [⟨0,1,span+1,by decide,by decide,1⟩]
  let original := (prepareHistory [] prizes).toNamed
  let base := prepareIndexed [] prizes
  unless base.thresholdAt 0 == (original.threshold.val 0).val && base.state.value == original.value &&
      base.state.size == original.size && base.state.keys.all (fun p => base.state.address p == original.address p) do
    throw (IO.userError "installing the coordinate tree changed the original threshold")
  let mut indexed := base
  for i in List.range 64 do
    let some found := indexed.findGap 0 (i+2)
      | throw (IO.userError "missing gap on the indexed branch")
    let gap := found.val
    let some entry := indexed.lookup gap | throw (IO.userError "the new shortcut did not enter the directory")
    let some next := indexed.refineReplacing gap | throw (IO.userError "indexed refinement failed")
    unless gap.lower == i+1 && gap.upper == span+1 && (i == 0 || entry.val == base.directory.count + 2*i-1) &&
        next.directory.count == base.directory.count + 2*(i+1) &&
        next.directory.buckets.size == base.directory.buckets.size+i+1 &&
        next.state.value == base.state.value && next.state.augmentations == 0 &&
        next.state.address (0,i+2) == indexed.state.size && (next.findGap 0 (i+2)).isNone do
      throw (IO.userError "indexed replacement renumbered an occurrence or rebuilt the old flow")
    indexed := next
  let seam : Seam widths := ⟨0,⟨64,by decide⟩,0,⟨0,by decide⟩⟩
  let some next := indexed.append [seam] | throw (IO.userError "the last indexed name could not be used")
  let threshold := (next.state.threshold.val 0).val
  unless threshold == 65 && next.thresholdAt 0 == threshold && next.state.value == (solve [seam] prizes).value &&
      next.state.keys.all (fun p => next.cutBit p == some (decide (threshold < p.2))) &&
      (next.cutBit (0,66)).isNone do
    throw (IO.userError "indexed edits did not preserve the jointly decoded threshold")
  let clock := span+1
  unless !next.cellAt clock (Glider.marker clock 0 64) && next.cellAt clock (Glider.marker clock 0 65) do
    throw (IO.userError "the long-time markers did not straddle the recovered threshold")
  IO.println "64 indexed replacements added 64 live pairs. The tree recovered threshold 65, then checked both boundary markers at time 2^128+1."

private def orderedBrackets : IO Unit := do
  let queryPoints := List.range 19 ++ [span-1,span,span+1,span+2]
  let readings : List (CutName 3) := [(0,0),(1,14),(0,3),(0,span+1),(1,3),(0,3),(1,4),(0,11)]
  let addr := fun (p : CutName 3) => p.1.val * (span+12) + p.2
  let index := NameIndex.build addr readings
  let numbered := NameIndex.numbered readings span
  let (grouped,buckets) := NameIndex.numberedWithLanes readings span
  for i in List.finRange 3 do
    let lane := (readings.filter (fun p => p.1 == i)).map Prod.snd
    unless buckets.read i == lane do
      throw (IO.userError s!"grouped occurrences lost names or changed their order on lane {i.val}")
    for c in queryPoints do
      let expected : Option (Nat × Nat) := if lane.contains c then none else do
        let lower ← (lane.filter (fun p => p < c)).max?
        let upper ← (lane.filter (fun p => c < p)).min?
        return (lower,upper)
      let actual := (index.findGap i c).map (fun g => (g.val.lower,g.val.upper))
      unless actual == expected && index.contains (i,c) == lane.contains c do
        throw (IO.userError s!"ordered bracket differs from flat reference on lane {i.val} at {c}")
      let first := if lane.contains c then readings.idxOf (i,c)+span else 0
      unless numbered.read (i,c) == first && grouped.read (i,c) == first do
        throw (IO.userError s!"numbered name differs from first occurrence on lane {i.val} at {c}")
      let last := frontier lane (fun p => decide (c < p))
      unless index.lastFalse (fun v => decide (addr (i,c) < v)) i == last do
        throw (IO.userError s!"ordered cut threshold differs from flat reference on lane {i.val} at {c}")
  for p in readings do
    unless index.read p == addr p do
      throw (IO.userError "an equal coordinate on another lane changed its address")
  IO.println "69 bracket, threshold, and first-address queries each matched flat references across duplicates, an empty lane, and 128-bit gaps."

end CVLab.ThresholdCuts

open CVLab.ThresholdCuts

def main : IO Unit := do
  let (a,b,c) := wideFrontiers
  unless seamFits a b && !seamFits a c do
    throw (IO.userError "the retained cuts lost the shared seam condition")
  IO.println s!"Four cuts per track recovered representative thresholds 0, 1, and {c}. The seam accepted (0, 1) and rejected (0, {c})."
  exhaustive
  numberedCompilation
  groupedCompilation
  long
  reverseArc
  largeSparse
  capacityChanges
  reusableBranch
  compactColdStart
  compactOccurrenceEdit
  longParallelHistory
  decreaseChecks
  decreaseBranch
  detourBranch
  splitDetours 1
  splitDetours span
  partialDetourLoss 1
  partialDetourLoss span
  cancellationNeedsTwoPaths 1
  cancellationNeedsTwoPaths span
  detourUsesReverse
  seamChanges
  historyChanges
  historyDeletions
  refineHistory 1 (by decide)
  refineHistory span (by decide)
  repeatedRefinement 1 (by decide)
  repeatedRefinement span (by decide)
  longRefinement
  refineAndRemoveShortcut 1
  refineAndRemoveShortcut span
  successiveReplacements
  longIndexedRefinement
  orderedBrackets
