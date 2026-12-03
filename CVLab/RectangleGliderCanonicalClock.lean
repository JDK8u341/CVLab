import CVLab.RectangleGliderWordShift
import CVLab.RectangleGliderEarliest

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words

private def highRow (l w : Nat) := w.log2 / l

private theorem dimensions (w : Word l r) (nz : w.val ≠ 0) : 0 < l ∧ 0 < r := by
  have bound := w.isLt
  constructor
  · apply Nat.pos_of_ne_zero
    intro eq
    simp [eq] at bound
    omega
  · apply Nat.pos_of_ne_zero
    intro eq
    simp [eq] at bound
    omega

private theorem row_lt (lpos : 0 < l) (nz : w ≠ 0) (r : Nat) :
    highRow l w < r ↔ w < 2^(l*r) := by
  rw [highRow,Nat.div_lt_iff_lt_mul lpos,Nat.mul_comm r l,Nat.log2_lt nz]

private theorem shifted_positive (w k : Nat) (nz : w ≠ 0) : w <<< k ≠ 0 := by
  rw [Nat.shiftLeft_eq]
  exact Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.two_pow_pos _))

private theorem shifted_log (w k : Nat) (nz : w ≠ 0) : (w <<< k).log2 = w.log2+k := by
  have pos := shifted_positive w k nz
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.log2_lt pos).mpr
    change w <<< k < 2 ^ (w.log2+k+1)
    rw [Nat.shiftLeft_eq,show w.log2+k+1 = (w.log2+1)+k by omega,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self) (Nat.two_pow_pos _)
  · apply (Nat.le_log2 pos).mpr
    rw [Nat.shiftLeft_eq,Nat.pow_add]
    exact Nat.mul_le_mul_right (2^k) (Nat.log2_self_le nz)

private theorem row_shift (w k : Nat) (lp : 0 < l) (nz : w ≠ 0) :
    highRow l (w <<< (l*k)) = highRow l w + k := by
  rw [highRow,shifted_log w _ nz,Nat.add_mul_div_left _ _ lp]
  rfl

private theorem shifted_word_bound (w : Word l r) (nz : w.val ≠ 0) (k : Nat)
    (room : k ≤ r-1-highRow l w.val) : w.val <<< (l*k) < 2^(l*r) := by
  have ⟨lp,rp⟩ := dimensions w nz
  have before := (row_lt lp nz r).mpr w.isLt
  apply (row_lt lp (shifted_positive w.val _ nz) r).mp
  rw [row_shift _ _ lp nz]
  omega

private def emptyRows (l r w : Nat) := r-1-highRow l w

private def shiftedWord (w : Word l r) (nz : w.val ≠ 0) (k : Nat) (room : k ≤ emptyRows l r w.val) : Word l r :=
  ⟨w.val <<< (l*k),shifted_word_bound w nz k room⟩

/-- Move in one integer shift by as many whole rows as both the clock and the
    space above the highest set bit permit. The empty word forgets its clock. -/
def canonical (w : Word l r) (t : Nat) : Word l r × Nat :=
  if zero : w.val = 0 then (w,0)
  else
    let k := min (t/16) (emptyRows l r w.val)
    (shiftedWord w zero k (Nat.min_le_right ..),t-16*k)

theorem canonical_time_nonzero (w : Word l r) (t : Nat) (nz : w.val ≠ 0) :
    (canonical w t).2 = t-16*min (t/16) (r-1-w.val.log2/l) := by
  simp [canonical,nz,emptyRows,highRow]

theorem canonical_le (w : Word l r) (t : Nat) : (canonical w t).2 ≤ t := by
  unfold canonical
  split <;> dsimp only <;> omega

theorem canonical_valid (w : Word l r) (t : Nat) :
    ((canonical w t).1.val = 0 ∧ (canonical w t).2 = 0) ∨
      ((canonical w t).1.val ≠ 0 ∧ ((canonical w t).2 < 16 ∨ topBase l r ≤ (canonical w t).1.val)) := by
  unfold canonical
  split
  next zero => exact Or.inl ⟨zero,rfl⟩
  next nz =>
    let k := min (t/16) (emptyRows l r w.val)
    have pos := shifted_positive w.val (l*k) nz
    refine Or.inr ⟨pos,?_⟩
    change t-16*k < 16 ∨ topBase l r ≤ w.val <<< (l*k)
    by_cases early : t/16 ≤ emptyRows l r w.val
    · left
      rw [show k = t/16 from Nat.min_eq_left early]
      omega
    · right
      have reached : k = emptyRows l r w.val := Nat.min_eq_right (Nat.le_of_not_ge early)
      have ⟨lp,rp⟩ := dimensions w nz
      apply Nat.le_of_not_gt
      intro below
      have low := (row_lt lp pos (r-1)).mpr below
      rw [row_shift _ _ lp nz] at low
      rw [reached] at low
      dsimp only [emptyRows] at low
      omega

theorem canonical_fixed (w : Word l r) (t : Nat)
    (valid : (w.val = 0 ∧ t = 0) ∨ (w.val ≠ 0 ∧ (t < 16 ∨ topBase l r ≤ w.val))) :
    canonical w t = (w,t) := by
  rcases valid with ⟨zero,rfl⟩|⟨nz,h⟩
  · simp [canonical,zero]
  · have step : min (t/16) (emptyRows l r w.val) = 0 := by
      rcases h with early|top
      · rw [Nat.div_eq_of_lt early]
        simp
      · have outside : ¬ highRow l w.val < r-1 := fun low =>
          Nat.not_lt.mpr top ((row_lt (dimensions w nz).1 nz (r-1)).mp low)
        have none : emptyRows l r w.val = 0 := by dsimp [emptyRows]; omega
        simp [none]
    simp [canonical,nz,step,shiftedWord]

/-- The proof factors the bulk integer shift into sound one-row motions.
    The executable representative computes only the bulk shift. -/
private theorem shifted_plane (w : Word l r) (nz : w.val ≠ 0) (k : Nat)
    (room : k ≤ emptyRows l r w.val) (t : Nat) :
    wordPlane l r (shiftedWord w nz k room) t = wordPlane l r w (t+16*k) := by
  induction k generalizing t with
  | zero =>
    have same : shiftedWord w nz 0 room = w := by apply Fin.ext; simp [shiftedWord]
    rw [same]; simp
  | succ k ih =>
    let smaller : k ≤ emptyRows l r w.val := by omega
    let u := shiftedWord w nz k smaller
    have ⟨lp,rp⟩ := dimensions w nz
    have good : u.val < topBase l r := by
      apply (row_lt lp (shifted_positive w.val (l*k) nz) (r-1)).mp
      rw [row_shift _ _ lp nz]
      dsimp only [emptyRows] at room
      omega
    have next : shiftedWord w nz (k+1) room = rewind u rp good := by
      apply Fin.ext
      change w.val <<< (l*(k+1)) = (w.val <<< (l*k)) <<< l
      rw [Nat.mul_succ,Nat.shiftLeft_add]
    rw [next,← rewind_plane]
    exact (ih smaller (t+16)).trans (congrArg (wordPlane l r w) (show t+16+16*k = t+16*(k+1) by omega))

theorem canonical_plane (w : Word l r) (t : Nat) :
    wordPlane l r (canonical w t).1 (canonical w t).2 = wordPlane l r w t := by
  unfold canonical
  split
  next zero =>
    exact ((wordPlane_dark_iff w 0).mpr zero).trans ((wordPlane_dark_iff w t).mpr zero).symm
  next nz =>
    let k := min (t/16) (emptyRows l r w.val)
    have fits : k ≤ emptyRows l r w.val := Nat.min_le_right ..
    have steps : k ≤ t/16 := Nat.min_le_left ..
    have eq : t-16*k+16*k=t := by omega
    exact (shifted_plane w nz k fits (t-16*k)).trans (congrArg (wordPlane l r w) eq)

theorem canonical_eq_iff (w : Word l r) (t : Nat) (z : Word l r) (s : Nat) :
    canonical w t = canonical z s ↔ wordPlane l r w t = wordPlane l r z s := by
  constructor
  · intro eq
    exact (canonical_plane w t).symm.trans
      ((congrArg (fun pair : Word l r × Nat => wordPlane l r pair.1 pair.2) eq).trans (canonical_plane z s))
  · intro same
    let a := canonical w t
    let b := canonical z s
    have planes : wordPlane l r a.1 a.2 = wordPlane l r b.1 b.2 :=
      (canonical_plane w t).trans (same.trans (canonical_plane z s).symm)
    have zero : a.1.val = 0 ↔ b.1.val = 0 := by
      rw [← wordPlane_dark_iff a.1 a.2,← wordPlane_dark_iff b.1 b.2,planes]
    have left : (a.1.val = 0 ∧ a.2 = 0) ∨ (a.1.val ≠ 0 ∧ (a.2 < 16 ∨ topBase l r ≤ a.1.val)) :=
      canonical_valid w t
    have right : (b.1.val = 0 ∧ b.2 = 0) ∨ (b.1.val ≠ 0 ∧ (b.2 < 16 ∨ topBase l r ≤ b.1.val)) :=
      canonical_valid z s
    rcases left with ⟨az,atZero⟩|⟨an,ac⟩ <;> rcases right with ⟨bz,btZero⟩|⟨bn,bc⟩
    · exact Prod.ext (Fin.ext (az.trans bz.symm)) (atZero.trans btZero.symm)
    · exact False.elim (bn (zero.mp az))
    · exact False.elim (an (zero.mpr bz))
    · obtain ⟨time,payload⟩ := canonical_injective a.1 b.1 a.2 b.2 an bn ac bc planes
      exact Prod.ext payload time

/-- Among all words of the same dimensions realizing the observed plane, the
    representative has the least possible absolute clock. -/
theorem canonical_earliest (w : Word l r) (t : Nat) (z : Word l r) (s : Nat)
    (same : wordPlane l r w t = wordPlane l r z s) : (canonical w t).2 ≤ s := by
  rw [(canonical_eq_iff w t z s).mpr same]
  exact canonical_le z s

/-- Endpoint normalization of a cover and bit-shift normalization of its packed
    word produce the same earliest time and the same occupied slots. -/
theorem canonical_packCover (c : Cover l r) (t : Nat) :
    canonical (packCover c) t = (packCover (earliestRep c t).1,(earliestRep c t).2) := by
  let a := canonical (packCover c) t
  let b := earliestRep c t
  have initial : wordPlane l r (packCover c) t = wordPlane l r (packCover b.1) b.2 :=
    (wordPlane_pack c t).trans ((earliestRep_exact c t).trans (wordPlane_pack b.1 b.2).symm)
  have same : wordPlane l r a.1 a.2 = wordPlane l r (packCover b.1) b.2 :=
    (canonical_plane (packCover c) t).trans initial
  have times : a.2 = b.2 := by
    apply Nat.le_antisymm
    · exact canonical_earliest (packCover c) t (packCover b.1) b.2 initial
    · rw [show b.2 = earliestTime c t from earliestRep_time c t]
      exact earliestTime_min c (wordCover l r a.1) t a.2
        ((wordPlane_pack c t).symm.trans ((canonical_plane (packCover c) t).symm.trans (wordCover_read a.1 a.2).symm))
  rw [times] at same
  exact Prod.ext ((wordPlane_inj a.1 (packCover b.1) b.2).mp same) times

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words
