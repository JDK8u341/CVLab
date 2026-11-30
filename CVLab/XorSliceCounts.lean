import CVLab.OddSupportLinearLower

namespace CVLab

def readoutSlice {n : Nat} (supports : BitVec n → Bool) (position : Nat) (value : Bool) :
    List (Fin (2^n)) :=
  acceptingInputs fun bits => supports bits && (bits.getLsbD position == value)

private theorem slice_iff {n : Nat} (p : BitVec n → Bool) (j : Nat) (value : Bool) (i : Fin (2^n)) :
    i ∈ readoutSlice p j value ↔
      p (BitVec.ofFin i) = true ∧ (BitVec.ofFin i).getLsbD j = value := by
  simp only [readoutSlice,acceptingInputs,List.mem_filter,mem_finRange,true_and,
    Function.comp_def,Bool.and_eq_true,beq_iff_eq]

/-- If an XOR translation preserves a set and flips a bit, it exchanges the
    two bit slices bijectively. -/
theorem xor_flips_equal_slices {n : Nat} (p : BitVec n → Bool) (delta : BitVec n)
    (closed : ∀ input, p input = true → p (input ^^^ delta) = true)
    (j : Nat) (flips : delta.getLsbD j = true) :
    (readoutSlice p j false).length = (readoutSlice p j true).length := by
  let shift (i : Fin (2^n)) := (BitVec.ofFin i ^^^ delta).toFin
  have shiftTwice (i : Fin (2^n)) : shift (shift i) = i := by
    simp only [shift,BitVec.ofFin_toFin,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,BitVec.toFin_ofFin]
  have injective (a b : Fin (2^n)) (same : shift a = shift b) : a = b := by
    have := congrArg shift same
    rwa [shiftTwice,shiftTwice] at this
  have inequality (b : Bool) : (readoutSlice p j b).length ≤ (readoutSlice p j (!b)).length := by
    have domain : (readoutSlice p j b).Nodup := (finRange_distinct _).filter _
    have distinct : ((readoutSlice p j b).map shift).Nodup :=
      List.pairwise_map.mpr (domain.imp fun diff eq => diff (injective _ _ eq))
    have subset : ∀ i ∈ (readoutSlice p j b).map shift, i ∈ readoutSlice p j (!b) := by
      intro i present
      obtain ⟨source,mem,rfl⟩ := List.mem_map.mp present
      obtain ⟨yes,bit⟩ := (slice_iff p j b source).mp mem
      apply (slice_iff p j (!b) _).mpr
      simp only [shift,BitVec.ofFin_toFin,BitVec.getLsbD_xor,flips,bit,Bool.xor_true]
      exact ⟨closed _ yes,True.intro⟩
    simpa only [List.length_map] using nodup_length_of_subset _ _ distinct subset
  exact Nat.le_antisymm (inequality false) (inequality true)

theorem no_xor_of_unequal_slices {n : Nat} (p : BitVec n → Bool) (delta : BitVec n)
    (counts : ∀ j : Fin n, (readoutSlice p j.val false).length ≠ (readoutSlice p j.val true).length)
    (closed : ∀ input, p input = true → p (input ^^^ delta) = true) : delta = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  change delta.getLsbD j = (0#n).getLsbD j
  rw [BitVec.getLsbD_zero]
  apply Bool.eq_false_iff.mpr
  intro flipped
  exact counts ⟨j,bound⟩ (xor_flips_equal_slices p delta closed j flipped)

end CVLab
