import CVLab.IntervalBracketing

namespace CVLab.IntervalCover

variable {allowed : Nat → Nat → Prop} {start width total : Nat}

private def markedJoins (count : Nat → Nat → Nat) :
    {s w : Nat} → IntervalCover allowed s w → Nat
  | _, _, .leaf _ => 0
  | _, _, .cached _ _ => 0
  | s, _, .join (left := l) (right := r) left right =>
    markedJoins count left + markedJoins count right +
      if 0 < count s l ∧ 0 < count (s+l) r then 1 else 0

private theorem count_le_markedJoins (tree : IntervalCover allowed start width) (count : Nat → Nat → Nat)
    (cap : Nat) (fits : start+width ≤ total)
    (splitCount : ∀ s l r, s+l+r ≤ total → count s (l+r) = count s l + count (s+l) r)
    (unitCap : ∀ s, s+1 ≤ total → count s 1 ≤ cap)
    (cachedCap : ∀ s w, s+w ≤ total → allowed s w → count s w ≤ cap) :
    count start width ≤ cap * (markedJoins count tree + if 0 < count start width then 1 else 0) := by
  induction tree with
  | leaf s =>
    by_cases active : 0 < count s 1
    · simpa [markedJoins,active] using unitCap s (by omega)
    · simp only [markedJoins,active,if_false,Nat.add_zero,Nat.mul_zero]
      omega
  | @cached start width _ available =>
    by_cases active : 0 < count start width
    · simpa [markedJoins,active] using cachedCap start width fits available
    · simp only [markedJoins,active,if_false,Nat.add_zero,Nat.mul_zero]
      omega
  | @join s l r left right ihLeft ihRight =>
    have first := ihLeft (by omega)
    have last := ihRight (by omega)
    have add := splitCount s l r (by omega)
    rw [markedJoins,add]
    have sumCertificate :
        (if 0 < count s l then 1 else 0) + (if 0 < count (s+l) r then 1 else 0) =
          (if 0 < count s l ∧ 0 < count (s+l) r then 1 else 0) +
            (if 0 < count s l + count (s+l) r then 1 else 0) := by
      split <;> split <;> split <;> split <;> omega
    simp only [Nat.mul_add] at first last ⊢
    have scaled := congrArg (cap*·) sumCertificate
    simp only [Nat.mul_add] at scaled
    omega

private theorem cost_add_markedJoins (tree : IntervalCover allowed start width)
    (count : Nat → Nat → Nat) (old next : Nat → Nat → Nat → Nat) (gain : Nat) (fits : start+width ≤ total)
    (localGain : ∀ s l r, s+l+r ≤ total →
      old s l r + (if 0 < count s l ∧ 0 < count (s+l) r then gain else 0) ≤ next s l r) :
    tree.cost old + gain * markedJoins count tree ≤ tree.cost next := by
  induction tree with
  | leaf | cached => simp [markedJoins,cost]
  | @join s l r left right ihLeft ihRight =>
    have first := ihLeft (by omega)
    have last := ihRight (by omega)
    have root := localGain s l r (by omega)
    simp only [markedJoins,cost,Nat.mul_add]
    by_cases crosses : 0 < count s l ∧ 0 < count (s+l) r <;>
      simp only [crosses,true_and,if_true,if_false,Nat.mul_one,Nat.mul_zero] at root ⊢ <;> omega

/-- The root contains a fixed amount of marked mass. If each ordinary or
cached leaf can hold at most `cap` units, enough joins must combine two
nonempty children to pay the stated premium. -/
theorem cost_add_of_bounded_marked_leaves (tree : IntervalCover allowed start width)
    (count : Nat → Nat → Nat) (old next : Nat → Nat → Nat → Nat) (cap gain : Nat) (capPositive : 0 < cap) (fits : start+width ≤ total)
    (splitCount : ∀ s l r, s+l+r ≤ total → count s (l+r) = count s l + count (s+l) r)
    (unitCap : ∀ s, s+1 ≤ total → count s 1 ≤ cap)
    (cachedCap : ∀ s w, s+w ≤ total → allowed s w → count s w ≤ cap)
    (localGain : ∀ s l r, s+l+r ≤ total →
      old s l r + (if 0 < count s l ∧ 0 < count (s+l) r then gain else 0) ≤ next s l r) :
    tree.cost old + gain * ((count start width-1)/cap) ≤ tree.cost next := by
  have coverage := count_le_markedJoins tree count cap fits splitCount unitCap cachedCap
  have paid := cost_add_markedJoins tree count old next gain fits localGain
  have enough : (count start width-1)/cap ≤ markedJoins count tree := by
    by_cases active : 0 < count start width
    · rw [if_pos active,Nat.mul_add,Nat.mul_one,Nat.mul_comm cap (markedJoins count tree)] at coverage
      exact (Nat.div_le_iff_le_mul capPositive).mpr (by omega)
    · have empty : count start width = 0 := by omega
      simp [empty]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left gain enough) _) paid

end CVLab.IntervalCover
