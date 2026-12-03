import CVLab.RectangleGliderWords

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words

/-- First value carrying any occupied slot in the last row. -/
def topBase (l r : Nat) := 2^(l*(r-1))

/-- Move every row up by one when no live bit would leave the rectangle. -/
def rewind (w : Word l r) (rows : 0 < r) (fits : w.val < topBase l r) : Word l r :=
  ⟨w.val <<< l,by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simp only [topBase,Nat.succ_sub_one] at fits
    rw [Nat.shiftLeft_eq]
    conv => rhs; rw [Nat.mul_succ,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right fits (Nat.two_pow_pos _)⟩

theorem rewind_val (w : Word l r) (rows : 0 < r) (fits : w.val < topBase l r) :
    (rewind w rows fits).val = w.val <<< l := rfl

private theorem high_bit_iff (w : Word l (k+1)) :
    topBase l (k+1) ≤ w.val ↔ ∃ j : Fin l, w.val.testBit (k*l+j.val) = true := by
  simp only [topBase,Nat.succ_sub_one,Nat.mul_comm l k]
  have size := w.isLt
  change w.val < 2^(l*(k+1)) at size
  conv at size => rhs; rw [Nat.mul_succ,Nat.mul_comm l k]
  constructor
  · intro high
    apply Classical.byContradiction
    intro noBit
    have low : w.val = w.val % 2^(k*l) := by
      apply Nat.eq_of_testBit_eq
      intro idx
      rw [Nat.testBit_mod_two_pow]
      by_cases below : idx < k*l
      · simp [below]
      · simp only [below,decide_false,Bool.false_and]
        by_cases inWord : idx < k*l+l
        · let j : Fin l := ⟨idx-k*l,by omega⟩
          have index : k*l+j.val = idx := by dsimp [j]; omega
          exact Bool.eq_false_iff.mpr fun h => noBit ⟨j,index ▸ h⟩
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le size (Nat.pow_le_pow_right (by decide) (by omega)))
    have bounded := Nat.mod_lt w.val (Nat.two_pow_pos (k*l))
    omega
  · rintro ⟨j,lit⟩
    apply Nat.le_of_not_gt
    intro low
    have blank := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le low
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right (k*l) j.val)))
    simp [lit] at blank

/-- The threshold condition is equivalent to a physical live slot in the
    last row. It also applies at height zero, where both sides are false. -/
theorem topBase_le_iff (w : Word l r) :
    topBase l r ≤ w.val ↔ ∃ j : Fin l, slotBit l r w j.val ((r : Int)-1) = true := by
  cases r with
  | zero =>
    have h := w.isLt
    change w.val < 2^(l*0) at h
    simp [topBase,slotBit] at h ⊢
  | succ k =>
    rw [high_bit_iff]
    apply exists_congr
    intro j
    rw [show ((k+1 : Nat) : Int)-1 = (k : Int) by omega]
    exact iff_of_eq (congrArg (· = true) (slotBit_fin w j (⟨k,by omega⟩ : Fin (k+1)))).symm

private theorem rewind_slot (w : Word l r) (rows : 0 < r) (fits : w.val < topBase l r) (lane row : Int) :
    slotBit l r w lane row = slotBit l r (rewind w rows fits) lane (row+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  by_cases li : 0 ≤ lane ∧ lane.toNat < l
  · by_cases below : row < -1
    · simp [slotBit,show ¬ 0 ≤ row from by omega,show ¬ 0 ≤ row+1 from by omega]
    by_cases bottom : row = -1
    · subst row
      simp [slotBit,li.1,li.2,rewind_val,Nat.testBit_shiftLeft,show ¬ lane.toNat ≥ l from by omega]
    by_cases past : (k : Int) < row
    · simp [slotBit,show ¬ row.toNat < k+1 from by omega,show ¬ (row+1).toNat < k+1 from by omega]
    by_cases last : row = (k : Int)
    · subst row
      have dark := (topBase_le_iff w).mpr
      have bit : slotBit l (k+1) w lane (k : Int) = false := by
        apply Bool.eq_false_iff.mpr
        intro lit
        apply Nat.not_le_of_gt fits
        apply dark
        exact ⟨⟨lane.toNat,li.2⟩,by simpa [Int.toNat_of_nonneg li.1] using lit⟩
      rw [bit]
      simp [slotBit,show ¬ ((k : Int)+1).toNat < k+1 from by omega]
    have rowSucc : (row+1).toNat = row.toNat+1 := by omega
    simp only [slotBit,li.1,li.2,show 0 ≤ row from by omega,show row.toNat < k+1 from by omega,
      show 0 ≤ row+1 from by omega,show (row+1).toNat < k+1 from by omega,
      and_self,if_true,rewind_val,Nat.testBit_shiftLeft,rowSucc,Nat.succ_mul]
    have index : row.toNat*l+l+lane.toNat-l = row.toNat*l+lane.toNat := by omega
    simp [index,show l ≤ row.toNat*l+l+lane.toNat from by omega,show row.toNat < k from by omega]
  · by_cases neg : 0 ≤ lane
    · simp [slotBit,show ¬ lane.toNat < l from by omega]
    · simp [slotBit,neg]

theorem rewind_plane (w : Word l r) (rows : 0 < r) (fits : w.val < topBase l r) (t : Nat) :
    wordPlane l r w (t+16) = wordPlane l r (rewind w rows fits) t := by
  apply (wordPlane_eq_shift _ _ _ _ (by omega)).mpr
  have one : rowShift (t+16) t = 1 := by unfold rowShift; omega
  rw [one]
  exact rewind_slot w rows fits

private theorem canonical_time_le (w z : Word l r) (s t : Nat) (wn : w.val ≠ 0)
    (wc : s < 16 ∨ topBase l r ≤ w.val) (same : wordPlane l r w s = wordPlane l r z t) : s ≤ t := by
  apply Nat.le_of_not_gt
  intro later
  rcases (wordPlane_eq_iff _ _ _ _).mp same with ⟨zero,_⟩ | ⟨sync,slots⟩
  · exact wn zero
  have shift : 1 ≤ rowShift s t := by unfold rowShift; omega
  have high : topBase l r ≤ w.val := wc.resolve_left (by omega)
  obtain ⟨j,top⟩ := (topBase_le_iff w).mp high
  rw [slots] at top
  have out : ¬ ((r : Int)-1+rowShift s t).toNat < r := by omega
  simp [slotBit,out] at top

/-- Keeping only the first sixteen clocks or a word that fills its last row
    removes every collision between nonempty word/clock pairs. -/
theorem canonical_injective (w z : Word l r) (s t : Nat) (wn : w.val ≠ 0) (zn : z.val ≠ 0)
    (wc : s < 16 ∨ topBase l r ≤ w.val) (zc : t < 16 ∨ topBase l r ≤ z.val)
    (same : wordPlane l r w s = wordPlane l r z t) : s = t ∧ w = z := by
  have agree := Nat.le_antisymm (canonical_time_le w z s t wn wc same)
    (canonical_time_le z w t s zn zc same.symm)
  subst t
  exact ⟨rfl,(wordPlane_inj w z s).mp same⟩

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words
