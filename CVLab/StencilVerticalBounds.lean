import CVLab.StencilVerticalReadout
import CVLab.Certificates.StencilOverlapLife
import CVLab.Certificates.StencilOverlapHighLife
import CVLab.Certificates.StencilSeamProbes

namespace CVLab.StencilCompletion

theorem stripReadout_two_count (high : Bool) :
    (acceptingInputs (stripReadout high 2)).length = if high then 32880533 else 66654651 := by
  rw [stripReadout_count]
  cases high
  · exact Count_life.overlap2
  · exact Count_highLife.overlap2

theorem stripReadout_three_count (high : Bool) :
    (acceptingInputs (stripReadout high 3)).length = if high then 5754914607 else 18861055599 := by
  rw [stripReadout_count]
  cases high
  · exact Count_life.overlap3
  · exact Count_highLife.overlap3

/-- An odd count for any chain length is sufficient to obtain the full
    input strip width as an affine lower bound. -/
theorem affineOverlap_lower (high : Bool) (n width : Nat)
    (odd : rowWordCount high (overlapWord n) % 2 = 1)
    (encode : BitVec (5*((overlapWord n).length+2)) → BitVec width)
    (affine : ∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0)
    (decode : BitVec width → Bool)
    (reads : ∀ input, decode (encode input) = stripReadout high n input) :
    15*n+10 ≤ width := by
  have lower := odd_support_affine_readout_lower (stripReadout high n)
    (stripReadout_count high n ▸ odd) encode affine decode reads
  rw [overlapWord_length] at lower
  omega

theorem affineOverlap_two (high : Bool) (width : Nat)
    (encode : BitVec 40 → BitVec width)
    (affine : ∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0)
    (decode : BitVec width → Bool)
    (reads : ∀ input, decode (encode input) = stripReadout high 2 input) :
    40 ≤ width := by
  refine affineOverlap_lower high 2 width ?_ encode affine decode reads
  rw [← stripReadout_count,stripReadout_two_count]
  cases high <;> decide

theorem affineOverlap_three (high : Bool) (width : Nat)
    (encode : BitVec 55 → BitVec width)
    (affine : ∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0)
    (decode : BitVec width → Bool)
    (reads : ∀ input, decode (encode input) = stripReadout high 3 input) :
    55 ≤ width := by
  refine affineOverlap_lower high 3 width ?_ encode affine decode reads
  rw [← stripReadout_count,stripReadout_three_count]
  cases high <;> decide

/-- Every exact fixed-width seam encoding needs ten bits. The original
    pair of rows attains this width. -/
theorem rowSeam_bits (high : Bool) (width : Nat) :
    (∃ encode : RowSeam → BitVec width,
      ∀ a b, encode a = encode b → SameRowFuture high a b) ↔ 10 ≤ width := by
  constructor
  · rintro ⟨encode,adequate⟩
    let code (a : RowSeam) : Fin (2^width) := (encode a).toFin
    have agrees (a b : RowSeam) (same : code a = code b) : SameRowFuture high a b :=
      adequate a b (congrArg BitVec.ofFin same)
    have large : 512 < 2^width := by
      cases high
      · exact Nat.lt_of_lt_of_le (by decide : 512 < 567) (seamSizeLife _ code agrees)
      · exact Nat.lt_of_lt_of_le (by decide : 512 < 607) (seamSizeHighLife _ code agrees)
    apply Nat.le_of_not_gt
    intro short
    have cap : 2^width ≤ 2^9 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.not_lt_of_ge cap) large
  · intro enough
    have size : 2^10 ≤ 2^width := Nat.pow_le_pow_right (by decide : 0 < 2) enough
    let code (a : RowSeam) : BitVec width := BitVec.ofFin ⟨32*a.1.val+a.2.val,
      Nat.lt_of_lt_of_le (by have := a.1.isLt; have := a.2.isLt; omega) size⟩
    refine ⟨code,?_⟩
    intro a b equal
    have same : 32*a.1.val+a.2.val = 32*b.1.val+b.2.val :=
      congrArg BitVec.toNat equal
    have smallA := a.2.isLt
    have smallB := b.2.isLt
    have rows : a = b := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    subst b
    intro fill
    rfl

end CVLab.StencilCompletion
