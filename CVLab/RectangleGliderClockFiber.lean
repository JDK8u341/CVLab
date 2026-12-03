import CVLab.RectangleGliderWordShift

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words

/-- Moving the clock forward by sixteen generations shifts the candidate
    payload down one row. The right shift always fits the original word size. -/
def laterWord (w : Word l r) (q : Nat) : Word l r :=
  ⟨w.val >>> (l*q),Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) w.isLt⟩

theorem laterWord_val (w : Word l r) (q : Nat) : (laterWord w q).val = w.val >>> (l*q) := rfl

/-- All bits potentially discarded by a descent of q rows are absent. -/
def bottomClear (w : Word l r) (q : Nat) : Prop := (w.val >>> (l*q)) <<< (l*q) = w.val

instance (w : Word l r) (q : Nat) : Decidable (bottomClear w q) :=
  inferInstanceAs (Decidable ((w.val >>> (l*q)) <<< (l*q) = w.val))

theorem bottomClear_bits (w : Word l r) (q : Nat) :
    bottomClear w q ↔ ∀ i, i < l*q → w.val.testBit i = false := by
  constructor
  · intro clear i low
    have eq := congrArg (fun n : Nat => n.testBit i) clear
    simpa [Nat.testBit_shiftLeft,Nat.not_le_of_gt low] using eq.symm
  · intro dark
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases low : i < l*q
    · simp [Nat.testBit_shiftLeft,Nat.not_le_of_gt low,dark i low]
    · have high : l*q ≤ i := by omega
      simp [Nat.testBit_shiftLeft,high,show l*q+(i-l*q)=i from by omega]

theorem bottomClear_mono (w : Word l r) {j k : Nat} (le : j ≤ k) : bottomClear w k → bottomClear w j := by
  intro good
  exact (bottomClear_bits w j).mpr fun i lo => (bottomClear_bits w k).mp good i
    (Nat.lt_of_lt_of_le lo (Nat.mul_le_mul_left l le))

/-- The word bit law extends to every natural row: out-of-bounds high bits
    already vanish by the bound on the word. -/
private theorem slotBit_nat (w : Word l r) (u : Fin l) (y : Nat) :
    slotBit l r w u.val y = w.val.testBit (y*l+u.val) := by
  by_cases inside : y < r
  · exact slotBit_fin w u ⟨y,inside⟩
  · have high : l*r ≤ y*l+u.val := by
      have sz := Nat.mul_le_mul_right l (Nat.le_of_not_gt inside)
      rw [Nat.mul_comm l r]
      omega
    have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) high))
    simp [slotBit,inside,off]

/-- The bit predicate checks exactly the physical slot rows below q. Rows
    above the allocated word are already zero by its finite bound. -/
theorem bottomClear_slots (w : Word l r) (q : Nat) :
    bottomClear w q ↔ ∀ (u : Fin l) (y : Nat), y < q → slotBit l r w u.val y = false := by
  rw [bottomClear_bits]
  constructor
  · intro dark u y lower
    have rowEnd := Nat.mul_le_mul_right l (show y+1 ≤ q by omega)
    rw [Nat.succ_mul,Nat.mul_comm q l] at rowEnd
    rw [slotBit_nat]
    have bound := u.isLt
    exact dark _ (by omega)
  · intro dark i low
    have positive : 0 < l := by
      apply Classical.byContradiction
      intro zero
      have eq : l = 0 := by omega
      simp [eq] at low
    let u : Fin l := ⟨i%l,Nat.mod_lt _ positive⟩
    have row : i/l < q := (Nat.div_lt_iff_lt_mul positive).mpr (Nat.mul_comm l q ▸ low)
    have bit := dark u (i/l) row
    rw [slotBit_nat] at bit
    have eq : i/l*l+u.val = i := by
      dsimp [u]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod i l
    rwa [eq] at bit

/-- Moving a nonempty finite word down by its full allocated height must
    discard an occupied row. This bounds the nonempty clock fiber. -/
theorem bottomClear_lt_height (w : Word l r) (nz : w.val ≠ 0) (q : Nat)
    (clear : bottomClear w q) : q < r := by
  apply Nat.lt_of_not_ge
  intro past
  have bound := Nat.lt_of_lt_of_le w.isLt
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left l past))
  have off : w.val >>> (l*q) = 0 := by rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt bound]
  unfold bottomClear at clear
  rw [off,Nat.zero_shiftLeft] at clear
  exact nz clear.symm

private theorem shifted_bit (z : Word l r) (q : Nat) (u : Fin l) (y : Nat) :
    (z.val <<< (l*q)).testBit (y*l+u.val) = slotBit l r z u.val ((y : Int)-q) := by
  rw [Nat.testBit_shiftLeft]
  by_cases past : q ≤ y
  · have sum : (y-q+q)*l = y*l := by rw [Nat.sub_add_cancel past]
    rw [Nat.add_mul,Nat.mul_comm q l] at sum
    have form : (y : Int)-q = ((y-q : Nat) : Int) := by omega
    simp [form,slotBit_nat,show l*q ≤ y*l+u.val from by omega,
      show y*l+u.val-l*q = (y-q)*l+u.val from by omega]
  · have endRow := Nat.mul_le_mul_right l (show y+1 ≤ q by omega)
    rw [Nat.succ_mul,Nat.mul_comm q l] at endRow
    have lane := u.isLt
    simp [slotBit,show ¬ 0 ≤ (y : Int)-q from by omega,show ¬ y*l+u.val ≥ l*q from by omega]

/-- A given later word represents the same plane exactly when raising it
    by q whole rows recovers the earlier word, with no overflow. -/
theorem later_shift_iff (w z : Word l r) (s q : Nat) :
    wordPlane l r w s = wordPlane l r z (s+16*q) ↔ z.val <<< (l*q) = w.val := by
  rw [wordPlane_eq_shift _ _ _ _ (by omega)]
  have displacement : rowShift s (s+16*q) = -(q : Int) := by unfold rowShift; omega
  simp only [displacement,← Int.sub_eq_add_neg]
  constructor
  · intro slots
    by_cases positive : 0 < l
    · apply Nat.eq_of_testBit_eq
      intro i
      let u : Fin l := ⟨i%l,Nat.mod_lt _ positive⟩
      have eq : i/l*l+u.val = i := by
        dsimp [u]
        rw [Nat.mul_comm]
        exact Nat.div_add_mod i l
      have row := slots (u.val : Int) ((i/l : Nat) : Int)
      rw [slotBit_nat] at row
      simpa only [eq] using (shifted_bit z q u (i/l)).trans row.symm
    · obtain rfl : l=0 := by omega
      have a := w.isLt
      have b := z.isLt
      change w.val < 2^(0*r) at a
      change z.val < 2^(0*r) at b
      simp at a b
      simp [a,b]
  · intro shifted x y
    by_cases lane : 0 ≤ x ∧ x.toNat < l
    · let u : Fin l := ⟨x.toNat,lane.2⟩
      have ux : (u.val : Int) = x := Int.toNat_of_nonneg lane.1
      by_cases ry : 0 ≤ y
      · have eq := shifted_bit z q u y.toNat
        rw [shifted,← slotBit_nat,Int.toNat_of_nonneg ry,ux] at eq
        exact eq
      · simp [slotBit,ry,show ¬ 0 ≤ y-q from by omega]
    · by_cases neg : 0 ≤ x
      · simp [slotBit,show ¬ x.toNat < l from by omega]
      · simp [slotBit,neg]

theorem later_plane_iff (w z : Word l r) (s q : Nat) :
    wordPlane l r w s = wordPlane l r z (s+16*q) ↔ bottomClear w q ∧ z = laterWord w q := by
  rw [later_shift_iff]
  constructor
  · intro h
    have value := congrArg (fun a : Nat => a >>> (l*q)) h
    simp only [Nat.shiftLeft_shiftRight] at value
    exact ⟨(congrArg (fun a : Nat => a <<< (l*q)) value.symm).trans h,Fin.ext value⟩
  · rintro ⟨clear,rfl⟩
    exact clear

theorem laterWord_plane_iff (w : Word l r) (s q : Nat) :
    wordPlane l r w s = wordPlane l r (laterWord w q) (s+16*q) ↔ bottomClear w q := by
  simp [later_plane_iff]

/-- All equal representations at a weakly later clock of a nonempty
    scene have a delay divisible by sixteen and the exact payload shift. -/
theorem later_time_iff (w z : Word l r) (s t : Nat) (nz : w.val ≠ 0) (le : s ≤ t) :
    wordPlane l r w s = wordPlane l r z t ↔ ∃ q, t = s+16*q ∧ z.val <<< (l*q) = w.val := by
  constructor
  · intro same
    rcases (wordPlane_eq_iff w z s t).mp same with ⟨off,_⟩ | ⟨phase,_⟩
    · exact False.elim (nz off)
    · let q := (t-s)/16
      have delay : t = s+16*q := by dsimp [q]; omega
      exact ⟨q,delay,(later_shift_iff w z s q).mp (delay ▸ same)⟩
  · rintro ⟨q,rfl,h⟩
    exact (later_shift_iff w z s q).mpr h

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words
