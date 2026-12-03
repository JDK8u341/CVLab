import CVLab.ThresholdCutNetwork

namespace CVLab.ThresholdCuts

open ThresholdSeamClosure
open FiniteCapacityFlow (Network SparseNetwork WeightedArc)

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
      let solved := solve seams prizes
      let best := ((candidates.filter (fits seams)).map (reward prizes)).foldl max 0
      unless fits seams solved.threshold && solved.value == best && reward prizes solved.threshold == best &&
          solved.cutCapacity+best == totalPrize prizes do
        throw (IO.userError s!"cut disagreed with the complete threshold reference at {mask}, {weight}")
  IO.println "256 compiled cut problems agreed with exhaustive references of 16 threshold vectors each."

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

end CVLab.ThresholdCuts

open CVLab.ThresholdCuts

def main : IO Unit := do
  let (a,b,c) := wideFrontiers
  unless seamFits a b && !seamFits a c do
    throw (IO.userError "the retained cuts lost the shared seam condition")
  IO.println s!"Four cuts per track recovered representative thresholds 0, 1, and {c}. The seam accepted (0, 1) and rejected (0, {c})."
  exhaustive
  long
  reverseArc
  largeSparse
