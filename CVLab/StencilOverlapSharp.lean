import CVLab.StencilOverlapPeriod
import CVLab.Certificates.StencilProfilesLife
import CVLab.Certificates.StencilProfilesHighLife

namespace CVLab.StencilCompletion

theorem stripReadout_noPeriod (high : Bool) (n : Nat) (nonempty : 0 < n) :
    NoXorPeriod (stripReadout high n) := by
  cases high
  · exact overlap_noPeriod_of_profiles false ProfilesLife.tables ProfilesLife.tables_valid
      (fullPhaseRigid ProfilesLife.tables 1 2 ProfilesLife.front_fixed ProfilesLife.back_fixed ProfilesLife.bounded)
      n nonempty
  · exact overlap_noPeriod_of_profiles true ProfilesHighLife.tables ProfilesHighLife.tables_valid
      (fullPhaseRigid ProfilesHighLife.tables 1 1 ProfilesHighLife.front_fixed ProfilesHighLife.back_fixed
        ProfilesHighLife.bounded) n nonempty

/-- Every positive stack of overlapping windows needs every input strip
    bit in an affine encoding, with an arbitrary Boolean decoder. -/
theorem affineOverlap_sharp (high : Bool) (n width : Nat) (nonempty : 0 < n) :
    (∃ encode : BitVec (5*((overlapWord n).length+2)) → BitVec width,
      ∃ decode : BitVec width → Bool,
      (∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0) ∧
      (∀ bits, decode (encode bits) = stripReadout high n bits)) ↔ 15*n+10 ≤ width := by
  constructor
  · rintro ⟨encode,decode,affine,reads⟩
    have need := no_period_affine_readout_lower (stripReadout high n)
      (stripReadout_noPeriod high n nonempty) encode affine decode reads
    rw [overlapWord_length] at need
    omega
  · intro enough
    let original := 5*((overlapWord n).length+2)
    have size : original ≤ width := by dsimp [original]; rw [overlapWord_length]; omega
    refine ⟨fun bits => bits.setWidth width,fun code => stripReadout high n (code.setWidth original),?_,?_⟩
    · intro a b
      apply BitVec.eq_of_getLsbD_eq
      intro i inside
      simp [BitVec.getLsbD_setWidth,BitVec.getLsbD_xor]
    · intro bits
      have recover : (bits.setWidth width).setWidth original = bits := by
        apply BitVec.eq_of_getLsbD_eq
        intro i inside
        have below : i < width := Nat.lt_of_lt_of_le inside size
        simp only [BitVec.getLsbD_setWidth,inside,below,decide_true,Bool.true_and]
      exact congrArg (stripReadout high n) recover

end CVLab.StencilCompletion
