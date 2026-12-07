import CVLab.IntervalCoverErasure

namespace CVLab.IntervalCover

variable {allowed : Nat → Nat → Prop} {price : Nat → Nat → Nat → Nat} {start length : Nat}

/-- The value can be stored in a chart cell while its attaining plan stays in the proof. -/
def IsMinimumValue (allowed : Nat → Nat → Prop) (price : Nat → Nat → Nat → Nat)
    (s w value : Nat) : Prop := ∃ minimum : Minimum allowed price s w, minimum.value = value

theorem MinimumValue.isMinimum (known : MinimumValue allowed price start length) :
    IsMinimumValue allowed price start length known.value := by
  obtain ⟨tree,exactCost⟩ := known.attained
  exact ⟨⟨⟨tree,known.value,exactCost.symm⟩,known.lowerBound⟩,rfl⟩

def MinimumValue.ofIsMinimum (value : Nat) (known : IsMinimumValue allowed price start length value) :
    MinimumValue allowed price start length :=
  ⟨value,by obtain ⟨minimum,rfl⟩ := known; exact ⟨minimum.tree,minimum.exactCost.symm⟩,
    by obtain ⟨minimum,rfl⟩ := known; exact minimum.minimal⟩

theorem MinimumValue.value_eq_of_allowed_iff {after : Nat → Nat → Prop}
    (a : MinimumValue allowed price start length) (b : MinimumValue after price start length)
    (same : ∀ s w, allowed s w ↔ after s w) : a.value = b.value := by
  obtain ⟨left,leftCost⟩ := a.attained
  obtain ⟨right,rightCost⟩ := b.attained
  apply Nat.le_antisymm
  · simpa only [mapCaches_cost,rightCost] using
      a.lowerBound (right.mapCaches (fun s w hit => (same s w).mpr (right.cacheLeaves_allowed hit)))
  · simpa only [mapCaches_cost,leftCost] using
      b.lowerBound (left.mapCaches (fun s w hit => (same s w).mp (left.cacheLeaves_allowed hit)))

private theorem cost_cast (tree : IntervalCover allowed s w) (sameStart : s = t) (sameWidth : w = v) :
    (sameWidth ▸ sameStart ▸ tree : IntervalCover allowed t v).cost price = tree.cost price := by
  cases sameStart
  cases sameWidth
  rfl

/-- Compare all cuts using numeric child minima. The attaining tree and split
comparison certificates are erased from the executable fold. -/
def minimumFromSplits (price : Nat → Nat → Nat → Nat) (s d : Nat)
    (children : (i : Fin (d+1)) →
      {a // IsMinimumValue allowed price s (i.val+1) a} ×
        {b // IsMinimumValue allowed price (s+(i.val+1)) (d-i.val+1) b})
    (absent : ¬ allowed s (d+2)) : {value // IsMinimumValue allowed price s (d+2) value} :=
  let score (i : Fin (d+1)) :=
    let (a,b) := children i
    a.val+b.val+price s (i.val+1) (d-i.val+1)
  let first : Fin (d+1) := ⟨0,by omega⟩
  let others := (List.finRange d).map Fin.succ
  let best := others.foldl (fun value i => min value (score i)) (score first)
  ⟨best,by
    have minimum : ((first :: others).map score).min? = some best := by
      simp only [List.map_cons,List.min?_cons',List.foldl_map,best,Function.comp_apply]
    have ⟨attained,smallest⟩ := List.min?_eq_some_iff'.mp minimum
    have everyCut (i : Fin (d+1)) : best ≤ score i := by
      apply smallest
      apply List.mem_map_of_mem
      by_cases zero : i.val = 0
      · have same : i = first := Fin.ext zero
        simp [same]
      · have bound := i.isLt
        let previous : Fin d := ⟨i.val-1,by omega⟩
        have same : previous.succ = i := Fin.ext (by dsimp [previous]; omega)
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨previous,by simp [List.finRange],same⟩)
    obtain ⟨i,_,tie⟩ := List.mem_map.mp attained
    obtain ⟨left,leftEq⟩ := (children i).1.property
    obtain ⟨right,rightEq⟩ := (children i).2.property
    have width : (i.val+1)+(d-i.val+1) = d+2 := by have := i.isLt; omega
    let plan : IntervalCover allowed s (d+2) := width ▸ IntervalCover.join left.tree right.tree
    have computes : best = plan.cost price := by
      unfold plan
      rw [cost_cast (IntervalCover.join left.tree right.tree) rfl width,cost,← left.exactCost,← right.exactCost,leftEq,rightEq]
      exact tie.symm
    refine ⟨⟨⟨plan,best,computes⟩,fun other => ?_⟩,rfl⟩
    have all {n : Nat} (tree : IntervalCover allowed s n) (sameWidth : n = d+2) :
        best ≤ tree.cost price := by
      cases tree with
      | leaf => omega
      | cached _ hit => exact (absent (sameWidth ▸ hit)).elim
      | @join _ l r a b =>
        have lp := a.positive
        have rp := b.positive
        let cut : Fin (d+1) := ⟨l-1,by omega⟩
        have aWidth : l = cut.val+1 := by dsimp [cut]; omega
        have bWidth : r = d-cut.val+1 := by dsimp [cut]; omega
        have bStart : s+l = s+(cut.val+1) := congrArg (s+·) aWidth
        obtain ⟨aMin,aValue⟩ := (children cut).1.property
        obtain ⟨bMin,bValue⟩ := (children cut).2.property
        have aBound := aMin.minimal (aWidth ▸ a)
        have bBound := bMin.minimal (bWidth ▸ bStart ▸ b)
        rw [cost_cast a rfl aWidth,aValue] at aBound
        rw [cost_cast b bStart bWidth,bValue] at bBound
        apply Nat.le_trans (everyCut cut)
        change (children cut).1.val+(children cut).2.val+price s (cut.val+1) (d-cut.val+1) ≤ _
        rw [cost,congr (congrArg (price s) aWidth) bWidth]
        omega
    exact all other rfl⟩

end CVLab.IntervalCover
