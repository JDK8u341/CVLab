import CVLab.HighLifeTransferIndex

namespace CVLab.HighLifeRowBlocks.Clause

variable {width : Nat → Nat}

def TransferIndex.disjoint (start stop lo hi : Nat) : Prop := stop ≤ lo ∨ hi ≤ start ∨ hi ≤ lo

instance : Decidable (TransferIndex.disjoint start stop lo hi) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Replace a contiguous span in one pass, retaining the actual untouched subtrees. -/
def TransferIndex.replaceRange (lo hi : Nat) (next : (j : Nat) → WitnessTransfer (width j) (width (j+1)))
    (tree : TransferIndex width start stop depth) : TransferIndex width start stop depth × Nat :=
  if disjoint start stop lo hi then (tree,0) else
    match tree with
    | .leaf j _ => (.leaf j (next j),0)
    | .node middle left right _ =>
      let a := left.replaceRange lo hi next
      let b := right.replaceRange lo hi next
      (join middle a.1 b.1,a.2+b.2+1)

theorem TransferIndex.replaceRange_valid (tree : TransferIndex width start stop depth) (valid : tree.Valid)
    (lo hi : Nat) (next : (j : Nat) → WitnessTransfer (width j) (width (j+1))) : (tree.replaceRange lo hi next).1.Valid := by
  induction tree with
  | leaf => unfold replaceRange; split <;> trivial
  | node middle left right cached l r =>
    unfold replaceRange
    split
    · exact valid
    · exact join_valid middle (l valid.1) (r valid.2.1)

theorem TransferIndex.replaceRange_edge (tree : TransferIndex width start stop depth) (lo hi j : Nat)
    (next : (j : Nat) → WitnessTransfer (width j) (width (j+1))) (fallback : WitnessTransfer (width j) (width (j+1)))
    (low : start ≤ j) (high : j < stop) :
    (tree.replaceRange lo hi next).1.edgeAt j fallback =
      if lo ≤ j ∧ j < hi then next j else tree.edgeAt j fallback := by
  induction tree with
  | leaf a previous =>
    have eq : a = j := by omega
    subst j
    by_cases hit : lo ≤ a ∧ a < hi
    · have ok : ¬ disjoint a (a+1) lo hi := by unfold disjoint; omega
      simp [replaceRange,ok,edgeAt,hit]
    · have bad : disjoint a (a+1) lo hi := by unfold disjoint; omega
      simp [replaceRange,bad,edgeAt,hit]
  | @node a d b m left right cached l r =>
    by_cases silent : disjoint a b lo hi
    · have outside : ¬(lo ≤ j ∧ j < hi) := by unfold disjoint at silent; omega
      simp [replaceRange,silent,outside]
    · by_cases below : j < m
      · simpa [replaceRange,silent,join,edgeAt,below] using l low below
      · simpa [replaceRange,silent,join,edgeAt,below] using r (Nat.le_of_not_gt below) high

def TransferIndex.rangeWorkBudget (a b lo hi height : Nat) : Nat :=
  (min b hi-max a lo)-1 + (if a < lo then height else 0) + (if hi < b then height else 0)

theorem TransferIndex.rangeWorkBudget_join (a m b lo hi height x y : Nat)
    (ordered : a < m ∧ m < b) (crosses : ¬TransferIndex.disjoint a b lo hi)
    (leftBound : x ≤ TransferIndex.rangeWorkBudget a m lo hi height) (rightBound : y ≤ TransferIndex.rangeWorkBudget m b lo hi height)
    (leftEmpty : TransferIndex.disjoint a m lo hi → x = 0)
    (rightEmpty : TransferIndex.disjoint m b lo hi → y = 0) :
    x+y+1 ≤ TransferIndex.rangeWorkBudget a b lo hi (height+1) := by
  have overlaps : a < hi ∧ lo < b ∧ lo < hi := by unfold TransferIndex.disjoint at crosses; omega
  by_cases left : lo < m <;> by_cases right : m < hi
  · have leftSize : 0 < min m hi-max a lo := by omega
    have rightSize : 0 < min b hi-max m lo := by omega
    simp only [TransferIndex.rangeWorkBudget,Nat.not_lt_of_ge (Nat.le_of_lt right),Nat.not_lt_of_ge (Nat.le_of_lt left),ite_false] at leftBound rightBound
    by_cases outsideLeft : a < lo <;> by_cases outsideRight : hi < b <;>
      simp only [TransferIndex.rangeWorkBudget,outsideLeft,outsideRight,ite_true,ite_false] at leftBound rightBound ⊢ <;> omega
  · have empty := rightEmpty (Or.inr (Or.inl (Nat.le_of_not_gt right)))
    have outsideRight : hi < b := by omega
    by_cases outsideLeft : a < lo <;>
      simp only [TransferIndex.rangeWorkBudget,outsideLeft,outsideRight,ite_true,ite_false] at leftBound ⊢ <;>
      split at leftBound <;> omega
  · have empty := leftEmpty (Or.inl (Nat.le_of_not_gt left))
    have outsideLeft : a < lo := by omega
    have after : m ≤ lo := by omega
    by_cases outsideRight : hi < b <;>
      simp only [TransferIndex.rangeWorkBudget,outsideLeft,outsideRight,ite_true,ite_false] at rightBound ⊢ <;>
      split at rightBound <;> omega
  · omega

theorem TransferIndex.replaceRange_empty (tree : TransferIndex width start stop depth) (lo hi : Nat)
    (next : (j : Nat) → WitnessTransfer (width j) (width (j+1))) (disjointness : disjoint start stop lo hi) :
    tree.replaceRange lo hi next = (tree,0) := by cases tree <;> simp [replaceRange,disjointness]

private theorem replaceRange_bound (tree : TransferIndex width start stop depth) (lo hi : Nat)
    (next : (j : Nat) → WitnessTransfer (width j) (width (j+1))) :
    (tree.replaceRange lo hi next).2 ≤ TransferIndex.rangeWorkBudget start stop lo hi depth := by
  induction tree with
  | leaf => unfold TransferIndex.replaceRange; split <;> exact Nat.zero_le _
  | @node a d b m left right cached l r =>
    rw [TransferIndex.replaceRange]
    split
    · exact Nat.zero_le _
    · have loM : a < m := by rw [left.span]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
      have hiM : m < b := by rw [right.span]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
      exact TransferIndex.rangeWorkBudget_join a m b lo hi d _ _ ⟨loM,hiM⟩ ‹_› l r
        (fun absent => congrArg Prod.snd (left.replaceRange_empty lo hi next absent))
        (fun absent => congrArg Prod.snd (right.replaceRange_empty lo hi next absent))

/-- Across a length-L edited interval, at most L-1 internal joins are fully
    accounted for by its leaves, plus at most two partial paths. -/
theorem TransferIndex.replaceRange_count (tree : TransferIndex width start stop depth) (lo hi : Nat)
    (next : (j : Nat) → WitnessTransfer (width j) (width (j+1))) :
    (tree.replaceRange lo hi next).2 ≤ (min stop hi-max start lo)-1+2*depth := by
  apply Nat.le_trans (replaceRange_bound tree lo hi next)
  unfold TransferIndex.rangeWorkBudget
  split <;> split <;> omega

theorem TransferIndex.replaceRange_full (tree : TransferIndex width start stop depth) (lo hi : Nat)
    (next : (j : Nat) → WitnessTransfer (width j) (width (j+1))) (inside : lo ≤ start ∧ stop ≤ hi) :
    (tree.replaceRange lo hi next).2 = 2^depth-1 := by
  induction tree with
  | leaf => unfold replaceRange; split <;> rfl
  | @node a d b m left right _ l r =>
    have size := left.span
    have positive := Nat.two_pow_pos d
    have spans : a < b := Nat.lt_of_lt_of_le (by omega : a < m) right.ordered
    have touches : ¬disjoint a b lo hi := by unfold disjoint; omega
    rw [replaceRange,if_neg touches]
    change (left.replaceRange lo hi next).2+(right.replaceRange lo hi next).2+1 = _
    rw [l ⟨inside.1,Nat.le_trans right.ordered inside.2⟩,
      r ⟨Nat.le_trans inside.1 left.ordered,inside.2⟩,Nat.pow_succ]
    omega

theorem TransferIndex.readCut_serial (tree : TransferIndex width start stop depth) (valid : tree.Valid)
    (edge : (j : Nat) → WitnessTransfer (width j) (width (j+1)))
    (agrees : ∀ j, start ≤ j → j < stop → tree.edgeAt j (edge j) = edge j)
    (cut : Nat) (lo : start ≤ cut) (hi : cut ≤ stop) (v : Fin (width start) → Bool) :
    TransferRun edge start v cut (tree.readCut cut lo hi v).get := by
  rw [readCut_exact,prefix_exact _ valid]
  exact tree.replay_order edge agrees cut lo hi v

theorem TransferIndex.replaceRange_read (tree : TransferIndex width start stop depth) (valid : tree.Valid)
    (edge : (j : Nat) → WitnessTransfer (width j) (width (j+1)))
    (agrees : ∀ j, start ≤ j → j < stop → tree.edgeAt j (edge j) = edge j)
    (low high : Nat) (next : (j : Nat) → WitnessTransfer (width j) (width (j+1)))
    (cut : Nat) (lo : start ≤ cut) (hi : cut ≤ stop) (v : Fin (width start) → Bool) :
    TransferRun (fun j => if low ≤ j ∧ j < high then next j else edge j) start v cut
      ((tree.replaceRange low high next).1.readCut cut lo hi v).get := by
  apply readCut_serial _ (tree.replaceRange_valid valid low high next)
  intro j lower upper
  rw [tree.replaceRange_edge low high j next _ lower upper]
  by_cases changed : low ≤ j ∧ j < high
  · simp [changed]
  · simp [changed,agrees j lower upper]

private theorem TransferRun.congrBefore {before after : (j : Nat) → WitnessTransfer (width j) (width (j+1))}
    {input : Fin (width start) → Bool} {output : Fin (width stop) → Bool}
    (run : TransferRun before start input stop output)
    (same : ∀ j, start ≤ j → j < stop → before j = after j) : TransferRun after start input stop output := by
  have lower {i : Nat} {v : Fin (width i) → Bool} (prefixRun : TransferRun before start input i v) : start ≤ i := by
    induction prefixRun with
    | here => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  induction run with
  | here => exact .here
  | @step j v prior ih =>
    rw [same j (lower prior) (Nat.lt_succ_self _)]
    exact .step (ih (fun i starti smaller => same i starti (Nat.lt_trans smaller (Nat.lt_succ_self _))))

/-- Cached entries at cuts up to the first edited edge may also be kept. -/
theorem TransferIndex.replaceRange_prefix (tree : TransferIndex width start stop depth) (valid : tree.Valid)
    (edge : (j : Nat) → WitnessTransfer (width j) (width (j+1)))
    (agrees : ∀ j, start ≤ j → j < stop → tree.edgeAt j (edge j) = edge j)
    (low high : Nat) (next : (j : Nat) → WitnessTransfer (width j) (width (j+1)))
    (cut : Nat) (lo : start ≤ cut) (hi : cut ≤ stop) (prior : cut ≤ low) (v : Fin (width start) → Bool) :
    (tree.readCut cut lo hi v).get = ((tree.replaceRange low high next).1.readCut cut lo hi v).get := by
  apply TransferRun.unique
    ((tree.readCut_serial valid edge agrees cut lo hi v).congrBefore _)
    (tree.replaceRange_read valid edge agrees low high next cut lo hi v)
  intro j _ earlier
  simp [show ¬(low ≤ j ∧ j < high) by omega]

end CVLab.HighLifeRowBlocks.Clause
