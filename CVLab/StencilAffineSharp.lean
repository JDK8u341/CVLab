import CVLab.Certificates.StencilCountLife
import CVLab.Certificates.StencilCountHighLife
import CVLab.IndependentAffineReadout
import CVLab.OddSupportDegree

namespace CVLab.StencilCompletion

theorem count258_exact (high : Bool) :
    (acceptingInputs (acceptsSquare high 258)).length = if high then 190943 else 280539 := by
  rw [count25_exact]
  cases high
  · exact Count_life.count258
  · exact Count_highLife.count258

theorem accept258_no_period (high : Bool) : NoXorPeriod (acceptsSquare high 258) := by
  apply no_period_of_odd_support
  rw [count258_exact]
  cases high <;> decide

theorem degree258_exact (high : Bool) (degree : Nat) :
    SlotDegree (State := fun _ : Fin 25 => Bool) degree
      (fun input => acceptsSquare high 258 (OddSupport.writeBits input)) ↔ 25 ≤ degree := by
  constructor
  · intro hasDegree
    apply Nat.le_of_not_gt
    intro small
    apply OddSupport.odd_support_degree_lower _ _ small hasDegree
    rw [count258_exact]
    cases high <;> decide
  · intro large
    exact .generator ⟨List.finRange 25,by simpa only [List.length_finRange] using large,
      fun a b agree => by
        rw [show a = b from funext fun i => agree i (mem_finRange i)]⟩

/-- Even a decoder with arbitrary nonlinearity needs 25 input bits
    if its summary of the initial square is affine over GF(2). -/
theorem affine258_sharp (high : Bool) (width : Nat) :
    (∃ encode : BitVec 25 → BitVec width, ∃ decode : BitVec width → Bool,
      (∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0) ∧
      (∀ bits, decode (encode bits) = acceptsSquare high 258 bits)) ↔ 25 ≤ width := by
  constructor
  · rintro ⟨encode,decode,affine,exactRead⟩
    exact no_period_affine_readout_lower _ (accept258_no_period high) encode affine decode exactRead
  · intro enough
    refine ⟨fun input => input.setWidth width,fun summary => acceptsSquare high 258 (summary.setWidth 25),?_,?_⟩
    · intro a b
      apply BitVec.eq_of_getLsbD_eq
      intro i small
      simp [BitVec.getLsbD_setWidth,BitVec.getLsbD_xor]
    · intro input
      have roundTrip : (input.setWidth width).setWidth 25 = input := by
        apply BitVec.eq_of_getLsbD_eq
        intro i small
        have valid : i < width := by omega
        simp [BitVec.getLsbD_setWidth,small,valid]
      exact congrArg (acceptsSquare high 258) roundTrip

end CVLab.StencilCompletion
