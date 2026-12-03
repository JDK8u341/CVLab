import CVLab.HighLifeTransferRange

namespace CVLab.HighLifeRowBlocks.Clause

/-- The directory shares the transfer index's division of the cuts. Each slot holds a reference. -/
inductive CutSlots (α : Type) : Nat → Nat → Nat → Type where
  | leaf (pos : Nat) (item : α) : CutSlots α pos (pos+1) 0
  | node (middle : Nat) (left : CutSlots α start middle depth) (right : CutSlots α middle stop depth) :
      CutSlots α start stop (depth+1)

def CutSlots.build {width : Nat → Nat} (items : Nat → α) : TransferIndex width start stop depth → CutSlots α start stop depth
  | .leaf p _ => .leaf p (items p)
  | .node m left right _ => .node m (build items left) (build items right)

theorem CutSlots.span (slots : CutSlots α start stop depth) : stop = start+2^depth := by
  induction slots with
  | leaf => rfl
  | node m l r hl hr => rw [hr, hl, Nat.pow_succ]; omega

def CutSlots.get (j : Nat) : CutSlots α start stop depth → Option α
  | .leaf pos item => if pos = j then some item else none
  | .node m left right => if j < m then left.get j else right.get j

theorem CutSlots.get_outside (slots : CutSlots α start stop depth) (j : Nat) (outside : j < start ∨ stop ≤ j) :
    slots.get j = none := by
  induction slots with
  | leaf p item =>
    have different : p ≠ j := by omega
    simp [get, different]
  | @node a d b m left right hl hr =>
    have hLeft := left.span
    have hRight := right.span
    rw [get]
    split
    · apply hl
      omega
    · apply hr
      omega

theorem CutSlots.get_build {width : Nat → Nat} (items : Nat → α) (tree : TransferIndex width start stop depth)
    (j : Nat) (lo : start ≤ j) (hi : j < stop) : (build items tree).get j = some (items j) := by
  induction tree with
  | leaf p =>
    have same : j = p := by omega
    subst j
    simp [build, get]
  | node m left right _ hl hr =>
    rw [build, get]
    split
    · exact hl lo ‹j < m›
    · exact hr (Nat.le_of_not_gt ‹¬j < m›) hi

structure SlotChanges where
  leaves : Nat
  branches : Nat

/-- Touch precisely the slots in the requested interval, and retain untouched children by reference. -/
def CutSlots.replaceRange (lo hi : Nat) (items : Nat → α) (slots : CutSlots α start stop depth) :
    CutSlots α start stop depth × SlotChanges :=
  if TransferIndex.disjoint start stop lo hi then (slots, ⟨0,0⟩) else
    match slots with
    | .leaf p _ => (.leaf p (items p), ⟨1,0⟩)
    | .node m left right =>
      let l := left.replaceRange lo hi items
      let r := right.replaceRange lo hi items
      (.node m l.1 r.1, ⟨l.2.leaves+r.2.leaves, l.2.branches+r.2.branches+1⟩)

theorem CutSlots.replaceRange_empty (slots : CutSlots α start stop depth) (lo hi : Nat) (items : Nat → α)
    (packed : TransferIndex.disjoint start stop lo hi) : slots.replaceRange lo hi items = (slots, ⟨0,0⟩) := by
  cases slots <;> simp [replaceRange, packed]

theorem CutSlots.get_replaceRange (slots : CutSlots α start stop depth) (lo hi : Nat) (items : Nat → α)
    (j : Nat) (lower : start ≤ j) (upper : j < stop) :
    (slots.replaceRange lo hi items).1.get j = if lo ≤ j ∧ j < hi then some (items j) else slots.get j := by
  induction slots with
  | leaf p old =>
    have same : j = p := by omega
    subst j
    by_cases hit : lo ≤ p ∧ p < hi
    · have cross : ¬TransferIndex.disjoint p (p+1) lo hi := by unfold TransferIndex.disjoint; omega
      simp [replaceRange, get, cross, hit]
    · have outside : TransferIndex.disjoint p (p+1) lo hi := by unfold TransferIndex.disjoint; omega
      simp [replaceRange, outside, hit]
  | @node a d b m l r hl hr =>
    by_cases outside : TransferIndex.disjoint a b lo hi
    · have miss : ¬(lo ≤ j ∧ j < hi) := by unfold TransferIndex.disjoint at outside; omega
      simp [replaceRange, outside, miss]
    · by_cases first : j < m
      · simpa [replaceRange, outside, get, first] using hl lower first
      · simpa [replaceRange, outside, get, first] using hr (Nat.le_of_not_gt first) upper

private theorem interval_split (a m b lo hi : Nat) (left : a ≤ m) (right : m ≤ b) :
    (min m hi-max a lo)+(min b hi-max m lo) = min b hi-max a lo := by omega

theorem CutSlots.replaceRange_leaves (slots : CutSlots α start stop depth) (lo hi : Nat) (items : Nat → α) :
    (slots.replaceRange lo hi items).2.leaves = min stop hi-max start lo := by
  induction slots with
  | leaf p old =>
    rw [replaceRange]
    split
    · rename_i no
      unfold TransferIndex.disjoint at no
      change 0 = min (p+1) hi-max p lo
      apply (Nat.sub_eq_zero_of_le ?_).symm
      rcases no with before | after | empty
      · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans before (Nat.le_max_right _ _))
      · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans after (Nat.le_max_left _ _))
      · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans empty (Nat.le_max_right _ _))
    · rename_i yes
      unfold TransferIndex.disjoint at yes
      change 1 = min (p+1) hi-max p lo
      have first : lo ≤ p := Nat.le_of_lt_succ (Nat.lt_of_not_ge fun h => yes (.inl h))
      have last : p+1 ≤ hi := Nat.lt_of_not_ge fun h => yes (.inr (.inl h))
      rw [Nat.min_eq_left last, Nat.max_eq_left first, Nat.add_sub_cancel_left]
  | @node a d b m l r hl hr =>
    rw [replaceRange]
    split
    · rename_i no
      unfold TransferIndex.disjoint at no
      change 0 = min b hi-max a lo
      rcases no with before | after | empty <;> omega
    · change (l.replaceRange lo hi items).2.leaves + (r.replaceRange lo hi items).2.leaves = _
      have first := l.span
      have second := r.span
      have lm : a ≤ m := first.symm ▸ Nat.le_add_right _ _
      have mr : m ≤ b := second.symm ▸ Nat.le_add_right _ _
      rw [hl, hr, interval_split a m b lo hi lm mr]

private theorem CutSlots.replaceRange_branchBudget (slots : CutSlots α start stop depth) (lo hi : Nat) (items : Nat → α) :
    (slots.replaceRange lo hi items).2.branches ≤ TransferIndex.rangeWorkBudget start stop lo hi depth := by
  induction slots with
  | leaf => rw [replaceRange]; split <;> exact Nat.zero_le _
  | @node a d b m l r hl hr =>
    rw [replaceRange]
    split
    · exact Nat.zero_le _
    · rename_i cross
      have loM : a < m := by rw [l.span]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
      have hiM : m < b := by rw [r.span]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
      exact TransferIndex.rangeWorkBudget_join a m b lo hi d _ _ ⟨loM,hiM⟩ cross hl hr
        (fun absent => congrArg (fun v => v.2.branches) (l.replaceRange_empty lo hi items absent))
        (fun absent => congrArg (fun v => v.2.branches) (r.replaceRange_empty lo hi items absent))

theorem CutSlots.replaceRange_branches (slots : CutSlots α start stop depth) (lo hi : Nat) (items : Nat → α) :
    (slots.replaceRange lo hi items).2.branches ≤ (min stop hi-max start lo)-1+2*depth := by
  apply Nat.le_trans (replaceRange_branchBudget slots lo hi items)
  unfold TransferIndex.rangeWorkBudget
  split <;> split <;> omega

end CVLab.HighLifeRowBlocks.Clause
