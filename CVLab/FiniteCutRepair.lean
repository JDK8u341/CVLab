import CVLab.FiniteCutDecrease

namespace CVLab.FiniteCapacityFlow.CutReuse

variable {n source sink : Nat} {base reduced : List WeightedArc}

/-- A decrease of one directed capacity, retaining all arc slots including zero capacities. -/
structure DecreaseEdit (n : Nat) (base reduced : List WeightedArc) where
  removed : WeightedArc
  bounded : removed.bounded n
  reducedBounded : ∀ a ∈ reduced, a.bounded n
  sameLength : reduced.length = base.length
  capacity : ∀ i j, (Network.ofArcs n base).capacity i j =
    (Network.ofArcs n reduced).capacity i j + (Network.ofArcs n [removed]).capacity i j

/-- Decrease this occurrence. Other occurrences, including any parallel arc, are unchanged. -/
def DecreaseEdit.atOccurrence (beforeArcs suffix : List WeightedArc) (arc : WeightedArc)
    (amount : Nat) (fits : amount ≤ arc.capacity) (bounded : ∀ a ∈ beforeArcs++arc::suffix, a.bounded n) :
    DecreaseEdit n (beforeArcs++arc::suffix) (beforeArcs++{arc with capacity := arc.capacity-amount}::suffix) := by
  have before (a : WeightedArc) (used : a ∈ beforeArcs) := bounded a (List.mem_append.mpr (.inl used))
  have after (a : WeightedArc) (used : a ∈ suffix) := bounded a
    (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ used)))
  have arcBound := bounded arc (List.mem_append.mpr (.inr List.mem_cons_self))
  let less : WeightedArc := {arc with capacity := arc.capacity-amount}
  let removed : WeightedArc := {arc with capacity := amount}
  have lessBound : less.bounded n := arcBound
  have removedBound : removed.bounded n := arcBound
  refine ⟨removed,removedBound,?_,by simp,?_⟩
  · intro a used
    rcases List.mem_append.mp used with old | rest
    · exact before a old
    · exact (List.mem_cons.mp rest).elim (fun eq => eq.symm ▸ lessBound) (after a)
  · intro i j
    rw [Network.capacity_ofArcs_append n beforeArcs (arc::suffix) before,
      Network.capacity_ofArcs_append n beforeArcs (less::suffix) before,
      Network.capacity_ofArcs_cons n arc suffix arcBound,
      Network.capacity_ofArcs_cons n less suffix lessBound,Network.capacity_singleArc n removed removedBound]
    by_cases ports : arc.tail = i ∧ arc.head = j <;> simp [ports,less,removed] <;> omega

/-- Use the supplied occurrence identity. The executable edit payload requires only the selected arc. -/
@[inline] def DecreaseEdit.atIndex (arcs : List WeightedArc) (i : Fin arcs.length) (arc : WeightedArc)
    (selected : arcs.get i = arc) (amount : Nat) (fits : amount ≤ arc.capacity)
    (bounded : ∀ a ∈ arcs, a.bounded n) :
    DecreaseEdit n arcs (arcs.set i.val {arc with capacity := arc.capacity-amount}) := by
  have drop : arcs.drop i.val = arcs.get i :: arcs.drop (i.val+1) := List.drop_eq_getElem_cons i.isLt
  have shape : arcs = arcs.take i.val ++ arc::arcs.drop (i.val+1) := by
    rw [← selected,← drop,List.take_append_drop]
  have changed : arcs.set i.val {arc with capacity := arc.capacity-amount} =
      arcs.take i.val ++ {arc with capacity := arc.capacity-amount}::arcs.drop (i.val+1) := by
    rw [List.set_eq_take_append_cons_drop,if_pos i.isLt]
  let edit := DecreaseEdit.atOccurrence (arcs.take i.val) (arcs.drop (i.val+1)) arc amount fits
    (fun a used => bounded a (shape.symm ▸ used))
  exact ⟨{arc with capacity := amount},edit.bounded,fun a used => edit.reducedBounded a (changed ▸ used),
    by simp,fun a b => by
      refine (congrArg (fun xs => (Network.ofArcs n xs).capacity a b) shape).trans ?_
      rw [changed]
      exact edit.capacity a b⟩

theorem DecreaseEdit.cutCost (edit : DecreaseEdit n base reduced) (side : Nat → Bool) :
    (Network.ofArcs n base).cutCost side =
      (Network.ofArcs n reduced).cutCost side+edit.removed.crossing side := by
  have added (a : WeightedArc) (used : a ∈ [edit.removed]) : a.bounded n :=
    (List.mem_singleton.mp used).symm ▸ edit.bounded
  have expanded : Network.ofArcs n base = Network.ofArcs n (reduced++[edit.removed]) := by
    apply SparseNetwork.dense_ext (x := Network.ofArcs n base)
      (y := Network.ofArcs n (reduced++[edit.removed]))
      (by simp [Network.size_ofArcs]) (@Network.square_ofArcs n base) (@Network.square_ofArcs n _)
    intro i j _ _
    rw [Network.capacity_ofArcs_append n reduced [edit.removed] edit.reducedBounded]
    exact edit.capacity i j
  rw [expanded,Network.cutCost_append _ _ _ edit.reducedBounded added,Network.cutCost_ofArcs _ _ added]
  simp

private theorem pairSupport (arcs : List WeightedArc) (fit : ∀ a ∈ arcs, a.bounded n) (i j : Nat) :
    0 < (Network.ofArcs n arcs).capacity i j+(Network.ofArcs n arcs).capacity j i ↔
      ∃ a ∈ arcs, (a.tail = i ∧ a.head = j ∨ a.tail = j ∧ a.head = i) ∧ 0 < a.capacity := by
  have h := Network.pairActive_ofArcs n arcs fit i j
  change decide (0 < (Network.ofArcs n arcs).capacity i j+(Network.ofArcs n arcs).capacity j i) = true ↔ _ at h
  simpa only [decide_eq_true_eq] using h

private theorem reduced_capacity (net : SparseNetwork) (removed : WeightedArc)
    (bounded : removed.bounded net.size) (i j : Nat) :
    (net.reduce removed).dense.capacity i j = net.dense.capacity i j-(Network.ofArcs net.size [removed]).capacity i j := by
  rw [Network.capacity_singleArc _ _ bounded]
  by_cases inside : i < net.size ∧ j < net.size
  · rw [(net.reduce removed).dense_capacity (by simpa using inside.1) (by simpa using inside.2),
      net.dense_capacity inside.1 inside.2,net.reduce_capacity]
  · have oldOutside : ¬ (i < net.dense.size ∧ j < net.dense.size) := by simpa using inside
    have newOutside : ¬ (i < (net.reduce removed).dense.size ∧ j < (net.reduce removed).dense.size) := by simpa using inside
    rw [Network.capacity_outside (net.reduce removed).dense_square newOutside,
      Network.capacity_outside net.dense_square oldOutside,Nat.zero_sub]

theorem cancel_slot (net : SparseNetwork) (removed : WeightedArc)
    (bounded : removed.bounded net.size) (fits : removed.capacity ≤ net.capacity removed.tail removed.head)
    (i j : Nat) :
    net.dense.capacity i j = (net.reduce removed).dense.capacity i j+(Network.ofArcs net.size [removed]).capacity i j := by
  have small : (Network.ofArcs net.size [removed]).capacity i j ≤ net.dense.capacity i j := by
    rw [Network.capacity_singleArc _ _ bounded]
    by_cases hit : removed.tail = i ∧ removed.head = j
    · obtain ⟨rfl,rfl⟩ := hit
      rwa [if_pos ⟨rfl,rfl⟩,net.dense_capacity bounded.1 bounded.2]
    · simp [hit]
  rw [reduced_capacity net removed bounded]
  omega

@[inline] def decreaseNeighbors (session : Session n base source sink) (edit : DecreaseEdit n base reduced)
    (net : SparseNetwork) (size : net.size = n) (flow : Conserved (Network.ofArcs n reduced) net.dense source sink) :
    PersistentNeighbors reduced := by
  let u := edit.removed.tail
  let v := edit.removed.head
  let drop := decide (net.capacity u v+net.capacity v u = 0)
  apply session.rows.restrictPair u v drop
  intro i j
  rw [← pairSupport reduced edit.reducedBounded,← pairSupport base session.bounded]
  have pair := flow.pairs u v
  rw [net.dense_capacity (size.symm ▸ edit.bounded.1) (size.symm ▸ edit.bounded.2),
    net.dense_capacity (size.symm ▸ edit.bounded.2) (size.symm ▸ edit.bounded.1)] at pair
  have retainedPair : 0 < (Network.ofArcs n reduced).capacity u v+(Network.ofArcs n reduced).capacity v u ↔
      drop = false := by
    rw [← pair]
    simp [drop]
    omega
  have grows (i j : Nat) : 0 < (Network.ofArcs n reduced).capacity i j+(Network.ofArcs n reduced).capacity j i →
      0 < (Network.ofArcs n base).capacity i j+(Network.ofArcs n base).capacity j i := by
    have forward := edit.capacity i j
    have reverse := edit.capacity j i
    omega
  by_cases pairMatches : (u = i ∧ v = j) ∨ (v = i ∧ u = j)
  · have remaining : 0 < (Network.ofArcs n reduced).capacity i j+(Network.ofArcs n reduced).capacity j i ↔
        drop = false := by
      rcases pairMatches with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact retainedPair
      · simpa only [Nat.add_comm] using retainedPair
    constructor
    · intro live
      exact ⟨grows i j live,fun h => by simp [(remaining.mp live)] at h⟩
    · rintro ⟨_,kept⟩
      exact remaining.mpr (Bool.eq_false_iff.mpr (fun h => kept ⟨h,pairMatches⟩))
  · have out : ¬(edit.removed.tail = i ∧ edit.removed.head = j) := fun h => pairMatches (.inl h)
    have back : ¬(edit.removed.tail = j ∧ edit.removed.head = i) := fun h => pairMatches (.inr h.symm)
    have forward := edit.capacity i j
    have reverse := edit.capacity j i
    rw [Network.capacity_singleArc _ _ edit.bounded,if_neg out,Nat.add_zero] at forward
    rw [Network.capacity_singleArc _ _ edit.bounded,if_neg back,Nat.add_zero] at reverse
    simp [pairMatches,forward,reverse]

theorem DecreaseEdit.conserved_reduce (edit : DecreaseEdit n base reduced) (net : SparseNetwork)
    (size : net.size = n) (fits : edit.removed.capacity ≤ net.capacity edit.removed.tail edit.removed.head)
    (conserved : Conserved (Network.ofArcs n base) net.dense source sink) :
    Conserved (Network.ofArcs n reduced) (net.reduce edit.removed).dense source sink := by
  apply conserved.cancel_capacity (delta := Network.ofArcs n [edit.removed])
  · simp [Network.size_ofArcs]
  · simp
  · simp [Network.size_ofArcs]
  · exact edit.capacity
  · intro i j
    simpa only [size] using cancel_slot net edit.removed (size.symm ▸ edit.bounded) fits i j

/-- The old net flow remains feasible when the decrease fits within the old directed residual.
It also remains optimal, with the same separating cut and no search. -/
@[inline] def Session.decreaseCovered (session : Session n base source sink) (edit : DecreaseEdit n base reduced)
    (fits : edit.removed.capacity ≤ session.run.residual.capacity edit.removed.tail edit.removed.head) :
    Session n reduced source sink := by
  let old := session.run.residual
  let net := old.reduce edit.removed
  have size : net.size = n := by simp [net,old,session.residualSize]
  have same : old.size = n := session.residualSize
  have arcBounds : edit.removed.bounded old.size := same.symm ▸ edit.bounded
  have conserved := edit.conserved_reduce old same fits session.conserved
  have shut := (Network.cutCost_zero_iff old.dense_square session.run.cut.reached).mp session.closed
  have closed : net.dense.cutCost session.run.cut.reached = 0 := by
    apply (Network.cutCost_zero_iff net.dense_square _).mpr
    intro i j reached positive
    rw [reduced_capacity old edit.removed arcBounds] at positive
    exact shut i j reached (by omega)
  have unchanged : edit.removed.crossing session.run.cut.reached = 0 := by
    cases left : session.run.cut.reached edit.removed.tail <;>
      cases right : session.run.cut.reached edit.removed.head <;>
      simp [WeightedArc.crossing,left,right]
    apply Nat.eq_zero_of_not_pos
    intro pos
    have val := old.dense_capacity arcBounds.1 arcBounds.2
    have positive : 0 < old.dense.capacity edit.removed.tail edit.removed.head := by
      rw [val]
      exact Nat.lt_of_lt_of_le pos fits
    have hits := shut _ _ left positive
    rw [right] at hits
    contradiction
  refine ⟨edit.reducedBounded,session.sourceBound,session.sinkBound,session.distinct,
    decreaseNeighbors session edit net size conserved,⟨net,session.run.cut,0⟩,conserved,
    old.reduce_symmetric edit.removed session.symmetric,old.reduce_bounded edit.removed session.keysBounded,
    session.terminal,closed,?_,session.minimum,?_⟩
  · simpa [net,old,edit.sameLength] using session.slots_le
  · rw [session.minimum_exact,edit.cutCost,unchanged,Nat.add_zero,Network.cutCost_ofArcs _ _ edit.reducedBounded]

theorem Session.decreaseCovered_minimum (session : Session n base source sink) (edit : DecreaseEdit n base reduced)
    (fits : edit.removed.capacity ≤ session.run.residual.capacity edit.removed.tail edit.removed.head) :
    (session.decreaseCovered edit fits).minimum = session.minimum :=
  rfl

/-- Test for a local update without materializing the old or edited arc list. -/
@[inline] def Session.tryDecreaseCovered (session : Session n base source sink) (edit : DecreaseEdit n base reduced) :
    Option (Session n reduced source sink) :=
  if fits : edit.removed.capacity ≤ session.run.residual.capacity edit.removed.tail edit.removed.head then
    some (session.decreaseCovered edit fits)
  else
    none

theorem Session.tryDecreaseCovered_isSome (session : Session n base source sink) (edit : DecreaseEdit n base reduced) :
    (session.tryDecreaseCovered edit).isSome = true ↔
      edit.removed.capacity ≤ session.run.residual.capacity edit.removed.tail edit.removed.head := by
  unfold tryDecreaseCovered
  split <;> simp_all

/-- The directed net flow is unchanged exactly when the directed residual covers the decrease.
Equality of the signed flows is written as a sum of natural residual capacities. -/
theorem Session.tryDecreaseCovered_complete (session : Session n base source sink) (edit : DecreaseEdit n base reduced) :
    (session.tryDecreaseCovered edit).isSome = true ↔ ∃ next : Session n reduced source sink, ∀ i j,
      session.run.residual.dense.capacity i j = next.run.residual.dense.capacity i j +
        (Network.ofArcs n [edit.removed]).capacity i j := by
  rw [session.tryDecreaseCovered_isSome edit]
  let net := session.run.residual
  have size : net.size = n := session.residualSize
  have bounded : edit.removed.bounded net.size := size.symm ▸ edit.bounded
  constructor
  · intro fits
    refine ⟨session.decreaseCovered edit fits,?_⟩
    intro i j
    change net.dense.capacity i j = (net.reduce edit.removed).dense.capacity i j + _
    simpa only [size] using cancel_slot net edit.removed bounded fits i j
  · rintro ⟨next,capacity⟩
    have equal := capacity edit.removed.tail edit.removed.head
    rw [Network.capacity_singleArc _ _ edit.bounded,if_pos ⟨rfl,rfl⟩,
      net.dense_capacity bounded.1 bounded.2] at equal
    change edit.removed.capacity ≤ net.capacity edit.removed.tail edit.removed.head
    omega

end CVLab.FiniteCapacityFlow.CutReuse
