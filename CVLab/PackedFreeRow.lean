import CVLab.PackedPlaneRows
import CVLab.ThinArmUnclamped

namespace CVLab

private def packedFreeRowSeed (padding mask : Nat) : Array Nat :=
  Array.ofFn fun i : Fin (2*padding+1) => if i.val = padding then mask <<< padding else 0

private theorem packedFreeRowSeed_read (padding mask : Nat) (y : Int) :
    planeBitsRow (packedFreeRowSeed padding mask) y = if y = padding then mask <<< padding else 0 := by
  by_cases nonneg : 0 ≤ y
  · by_cases inside : y.toNat < 2*padding+1
    · have same : y.toNat = padding ↔ y = padding := by omega
      simp [planeBitsRow, nonneg, packedFreeRowSeed, Array.getElem?_ofFn, inside, same]
    · simp [planeBitsRow, nonneg, packedFreeRowSeed, Array.getElem?_ofFn, inside,
        show y ≠ padding by omega]
  · simp [planeBitsRow, nonneg, show y ≠ padding by omega]

private theorem freeRowCells_read {width mask : Nat} (valid : mask < 2^width) (p : Point) :
    finitePattern (freeRowCells width mask) p = if p.2 = 0 then readBits mask p.1 else false := by
  have members :
      finitePattern (freeRowCells width mask) p = true ↔
        ∃ x < width, mask.testBit x = true ∧ ((x : Int),0) = p := by
    simp only [finitePattern, List.contains_iff_mem, freeRowCells, List.mem_map, List.mem_filter, List.mem_range]
    exact exists_congr fun _ => and_assoc
  apply Bool.eq_iff_iff.mpr
  rw [members]
  constructor
  · rintro ⟨x, _, live, rfl⟩
    simp [readBits_nat, live]
  · intro haveBit
    by_cases row : p.2 = 0
    · by_cases column : 0 ≤ p.1
      · simp only [row, if_true, readBits, if_pos column] at haveBit
        have inside : p.1.toNat < width := by
          by_cases index : p.1.toNat < width
          · exact index
          · have clear := Nat.testBit_lt_two_pow
              (Nat.lt_of_lt_of_le valid (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : width ≤ p.1.toNat)))
            rw [clear] at haveBit
            contradiction
        exact ⟨p.1.toNat, inside, haveBit, Prod.ext (Int.toNat_of_nonneg column) row.symm⟩
      · simp [readBits, row, column] at haveBit
    · simp [row] at haveBit

private theorem packedFreeRowSeed_planar {width mask : Nat} (valid : mask < 2^width) (padding : Nat) :
    packedPlaneConfig (packedFreeRowSeed padding mask) =
      shift (padding,padding) (finitePattern (freeRowCells width mask)) := by
  funext p
  simp only [packedPlaneConfig, packedFreeRowSeed_read, shift, freeRowCells_read valid, sub, Prod.snd, Prod.fst]
  by_cases middle : p.2 = padding
  · rw [if_pos middle, if_pos (by omega : p.2 - padding = 0)]
    change readBits (shiftBits (padding : Int) mask) p.1 = _
    exact readBits_shift _ _ _ (by intro i invalid; omega)
  · rw [if_neg middle, if_neg (by omega : p.2 - padding ≠ 0), readBits_zero]

private def packedPlaneTrace (rule : Rule) (p : Point) (rows : Array Nat) : Nat → Nat
  | 0 => (packedPlaneConfig rows p).toNat
  | future+1 => 2 * packedPlaneTrace rule p (packedPlaneStep rule rows) future +
    (packedPlaneConfig rows p).toNat

private theorem packedPlaneRun_advance (rule : Rule) (rows : Array Nat) (time : Nat) :
    packedPlaneRun rule (packedPlaneStep rule rows) time = packedPlaneRun rule rows (time+1) := by
  induction time with
  | zero => rfl
  | succ time ih => simp only [packedPlaneRun, ih]

private theorem packedPlaneTrace_read (rule : Rule) (p : Point) (rows : Array Nat) {horizon time : Nat}
    (inside : time ≤ horizon) :
    (packedPlaneTrace rule p rows horizon).testBit time = packedPlaneConfig (packedPlaneRun rule rows time) p := by
  induction horizon generalizing rows time with
  | zero =>
    have h : time = 0 := by omega
    subst time
    change (packedPlaneConfig rows p).toNat.testBit 0 = packedPlaneConfig rows p
    cases packedPlaneConfig rows p <;> rfl
  | succ horizon ih =>
    have low : (packedPlaneConfig rows p).toNat < 2^1 := by cases packedPlaneConfig rows p <;> decide
    change (2^1 * packedPlaneTrace rule p (packedPlaneStep rule rows) horizon +
      (packedPlaneConfig rows p).toNat).testBit time = _
    rw [Nat.testBit_two_pow_mul_add _ low]
    cases time with
    | zero =>
      change (packedPlaneConfig rows p).toNat.testBit 0 = packedPlaneConfig rows p
      cases packedPlaneConfig rows p <;> rfl
    | succ earlier =>
      rw [if_neg (by omega : ¬earlier + 1 < 1), Nat.add_sub_cancel, ih _ (by omega), packedPlaneRun_advance]

/-- The bit at time t is the root's state at time t, starting with an unbounded dead exterior. -/
def packedFreeRowTrace (rule : Rule) (horizon mask : Nat) : Nat :=
  packedPlaneTrace rule (horizon,horizon) (packedFreeRowSeed horizon mask) horizon

theorem packedFreeRowTrace_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (horizon time : Nat) (inside : time ≤ horizon) {width mask : Nat} (valid : mask < 2^width) :
    (packedFreeRowTrace rule horizon mask).testBit time =
      evolve rule time (finitePattern (freeRowCells width mask)) (0,0) := by
  have lower : ((horizon : Int) + time) < (packedFreeRowSeed horizon mask).size := by
    simp only [packedFreeRowSeed, Array.size_ofFn]
    omega
  rw [packedFreeRowTrace, packedPlaneTrace_read _ _ _ inside,
    packedPlaneRun_point rule supported _ _ _ (by omega) (by omega) lower,
    packedFreeRowSeed_planar valid, evolve_shift]
  simp [shift, sub]

end CVLab
