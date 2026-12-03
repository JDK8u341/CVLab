import CVLab.FiniteCutReuse

namespace CVLab.FiniteCapacityFlow.CutReuse

variable {n source sink : Nat} {arcs reduced : List WeightedArc}

private def crossingArcs (source sink : Nat) (removed : WeightedArc) : List WeightedArc :=
  [⟨source,removed.tail,removed.capacity⟩,⟨removed.head,sink,removed.capacity⟩]

private theorem crossingArcs_bounded (session : Session n arcs source sink) (removed : WeightedArc)
    (bounded : removed.bounded n) :
    ∀ a ∈ crossingArcs source sink removed, a.bounded n := by
  intro a used
  simp only [crossingArcs,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact ⟨session.sourceBound,bounded.1⟩
  · exact ⟨bounded.2,session.sinkBound⟩

private theorem crossingArcs_cost (session : Session n arcs source sink) (removed : WeightedArc)
    (bounded : removed.bounded n) {side : Nat → Bool} (legal : SourceSide source sink side) :
    (Network.ofArcs n (crossingArcs source sink removed)).cutCost side =
      (if side removed.tail then 0 else removed.capacity) +
      (if side removed.head then removed.capacity else 0) := by
  rw [Network.cutCost_ofArcs n _ (crossingArcs_bounded session removed bounded)]
  cases left : side removed.tail <;> cases right : side removed.head <;>
    simp [crossingArcs,WeightedArc.crossing,legal.1,legal.2,left,right]

@[inline] private def penalties (session : Session n arcs source sink) (removed : WeightedArc) (bounded : removed.bounded n) :
    Addition session (crossingArcs source sink removed) :=
  session.appendSolve _ (crossingArcs_bounded session removed bounded)

@[inline] private def penaltyMinimum (session : Session n arcs source sink)
    (removed : WeightedArc) (bounded : removed.bounded n) : Nat :=
  session.minimum - (removed.capacity - (penalties session removed bounded).gain)

/-- A decrease changes only cuts crossing the edited arc. Two auxiliary arcs isolate
those cuts whenever their extra residual cost is smaller than the decrease. -/
private theorem penaltyMinimum_exact (session : Session n arcs source sink)
    (smaller : Session n reduced source sink) (removed : WeightedArc) (bounded : removed.bounded n)
    (changeCost : ∀ side,
      (Network.ofArcs n arcs).cutCost side = (Network.ofArcs n reduced).cutCost side+removed.crossing side) :
    penaltyMinimum session removed bounded = smaller.minimum := by
  let update := penalties session removed bounded
  let candidate := session.minimum - (removed.capacity - update.gain)
  have updateCost (side : Nat → Bool) (legal : SourceSide source sink side) :
      (Network.ofArcs n (arcs++crossingArcs source sink removed)).cutCost side =
        (Network.ofArcs n arcs).cutCost side+
          ((if side removed.tail then 0 else removed.capacity) +
            (if side removed.head then removed.capacity else 0)) := by
    rw [Network.cutCost_append _ _ _ session.bounded (crossingArcs_bounded session removed bounded),
      crossingArcs_cost session removed bounded legal]
  have lower (side : Nat → Bool) (legal : SourceSide source sink side) :
      candidate ≤ (Network.ofArcs n reduced).cutCost side := by
    have old := session.optimal side legal
    have best := update.next.optimal side legal
    rw [update.minimum_eq,updateCost side legal,changeCost side] at best
    rw [changeCost side] at old
    cases left : side removed.tail <;> cases right : side removed.head <;>
      simp [WeightedArc.crossing,left,right] at old best <;>
      dsimp only [candidate] <;> omega
  have leMinimum := lower smaller.run.cut.reached smaller.terminal
  rw [← smaller.minimum_exact] at leMinimum
  change candidate = smaller.minimum
  apply Nat.le_antisymm leMinimum
  by_cases enough : removed.capacity ≤ update.gain
  · have ub := smaller.optimal session.run.cut.reached session.terminal
    have old := changeCost session.run.cut.reached
    rw [← session.minimum_exact] at old
    dsimp only [candidate]
    omega
  · let side := update.next.run.cut.reached
    have legal : SourceSide source sink side := update.next.terminal
    have best := update.minimum_eq
    rw [update.next.minimum_exact,updateCost side legal] at best
    change (Network.ofArcs n arcs).cutCost side + _ = session.minimum+update.gain at best
    have old := session.optimal side legal
    have upper := smaller.optimal side legal
    have cost := changeCost side
    cases left : side removed.tail <;> cases right : side removed.head <;>
      simp [WeightedArc.crossing,left,right] at best cost <;>
      dsimp only [candidate] <;> omega

/-- Query the exact value after decreasing one directed capacity. A decrease covered by the
residual capacity requires no augmentation. The correctness certificate identifies the old arc. -/
@[inline] def Session.minimumAfterDecrease (session : Session n arcs source sink)
    (removed : WeightedArc) (bounded : removed.bounded n) : Nat :=
  if removed.capacity ≤ session.run.residual.capacity removed.tail removed.head then session.minimum
  else penaltyMinimum session removed bounded

theorem Session.minimumAfterDecrease_exact (session : Session n arcs source sink)
    (smaller : Session n reduced source sink) (removed : WeightedArc) (bounded : removed.bounded n)
    (changeCost : ∀ side,
      (Network.ofArcs n arcs).cutCost side = (Network.ofArcs n reduced).cutCost side+removed.crossing side) :
    session.minimumAfterDecrease removed bounded = smaller.minimum := by
  unfold Session.minimumAfterDecrease
  split
  · rename_i free
    let net := session.run.residual
    let side := smaller.run.cut.reached
    have oldCost := session.conserved.cut_excess (by simpa [Network.size_ofArcs] using session.sourceBound)
      session.terminal.1 session.terminal.2 session.closed smaller.terminal.1 smaller.terminal.2
    change (Network.ofArcs n arcs).cutCost side =
      (Network.ofArcs n arcs).cutCost session.run.cut.reached+net.dense.cutCost side at oldCost
    rw [← session.minimum_exact,changeCost side,← smaller.minimum_exact] at oldCost
    have enough : removed.crossing side ≤ net.dense.cutCost side := by
      have tail : removed.tail < net.size := session.residualSize.symm ▸ bounded.1
      have head : removed.head < net.size := session.residualSize.symm ▸ bounded.2
      cases left : side removed.tail <;> cases right : side removed.head <;>
        simp [WeightedArc.crossing,left,right]
      rw [← net.dense_capacity tail head] at free
      exact Nat.le_trans free (net.dense.capacity_le_cutCost (by simpa) (by simpa) left right)
    have upper := smaller.optimal session.run.cut.reached session.terminal
    have old := changeCost session.run.cut.reached
    rw [← session.minimum_exact] at old
    omega
  · exact penaltyMinimum_exact session smaller removed bounded changeCost

/-- Apply the value query to a designated occurrence, retaining parallel arcs and order. -/
theorem Session.minimumAfterDecrease_occurrence (before after : List WeightedArc) (arc : WeightedArc)
    (amount : Nat) (fits : amount ≤ arc.capacity) (bounded : arc.bounded n)
    (session : Session n (before++arc::after) source sink)
    (smaller : Session n (before++{arc with capacity := arc.capacity-amount}::after) source sink) :
    session.minimumAfterDecrease {arc with capacity := amount} bounded = smaller.minimum := by
  apply session.minimumAfterDecrease_exact smaller
  intro side
  rw [Network.cutCost_ofArcs _ _ session.bounded,Network.cutCost_ofArcs _ _ smaller.bounded]
  simp only [List.map_append,List.map_cons]
  generalize before.map (fun a => a.crossing side) = costs
  induction costs with
  | nil =>
    cases left : side arc.tail <;> cases right : side arc.head <;>
      simp [WeightedArc.crossing,left,right] <;> omega
  | cons c rest ih => simp [ih,Nat.add_assoc]

end CVLab.FiniteCapacityFlow.CutReuse
