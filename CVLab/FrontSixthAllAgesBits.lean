import CVLab.FrontSixthAllAgesLower

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open FrontFifth.History (phaseOf)

/-- A code for just one width. Readers may be chosen separately for
    each rule, age and width, with no constraints at other widths. -/
def WidthBits (width w : Nat) : Prop :=
  ∃ save : Input → BitVec w, ∀ rule v, 60 ≤ v →
    ∃ decode : BitVec w → (Int → Bool) → (Int → Bool) → Nat → Response,
      ∀ input, FrontStream.span input = width → ∀ past future offset,
        decode (save input) past future offset = read rule v input past future offset

def pack (w : Nat) (item : Word) : BitVec w := BitVec.ofNat w item.code.val

def parse (width : Nat) (bits : BitVec w) := check? width bits.toNat

theorem parse_pack (item : Word) (fits : 29*item.width+1 ≤ 2^w) :
    parse item.width (pack w item) = some item := by
  rw [parse,pack,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le item.code.isLt fits)]
  exact check_word item

theorem sufficient (fits : 29*width+1 ≤ 2^w) : WidthBits width w := by
  refine ⟨fun input => pack w (encode input),?_⟩
  intro rule v late
  let q := BlockProgram.prepare (t := v) (Compiled.prepare rule (phaseOf v))
  refine ⟨fun z => match parse width z with
      | some item => item.decode q late
      | none => fun _ _ _ => blank,?_⟩
  intro input eq past future offset
  subst width
  change (match parse (encode input).width (pack w (encode input)) with
    | some item => item.decode q late
    | none => fun _ _ _ => blank) past future offset = _
  rw [parse_pack (encode input) fits]
  exact decode_encode q late input past future offset

theorem necessary (large : 120 ≤ width) (ok : WidthBits width w) :
    115*((width-120)/8)+(width-6) ≤ 2^w := by
  obtain ⟨save,possible⟩ := ok
  obtain ⟨other,service,_⟩ := upper 0
  let extend := fun input => if FrontStream.span input = width then (save input).toNat else other input
  have valid : Serves extend := by
    intro rule v late
    obtain ⟨readWidth,exactWidth⟩ := possible rule v late
    obtain ⟨readOther,exactOther⟩ := service rule v late
    refine ⟨fun n z => if n = width then readWidth (BitVec.ofNat w z) else readOther n z,?_⟩
    intro input past future offset
    by_cases same : FrontStream.span input = width
    · simpa only [extend,if_pos same,BitVec.ofNat_toNat,BitVec.setWidth_eq] using exactWidth input same past future offset
    · simpa only [extend,if_neg same] using exactOther input past future offset
  refine exact_width_lower valid large ?_
  intro input same
  rw [show extend input = (save input).toNat from if_pos same]
  exact (save input).isLt

/-- Above this threshold the explicit payload needs at most one more
    bit than an optimal reader specialized to this exact width. -/
theorem within_one_bit (large : 1184 ≤ width) (ok : WidthBits width w) :
    29*width+1 ≤ 2^(w+1) := by
  have low := necessary (by omega) ok
  rw [Nat.pow_succ]
  have bigger : 15 ≤ w := by
    apply Nat.le_of_not_lt
    intro small
    have : 2^w ≤ (16384 : Nat) := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 14 by omega)
    omega
  have : 32768 ≤ (2 : Nat)^w := Nat.pow_le_pow_right (by decide : 0 < 2) bigger
  omega

/-- An infinite family of intervals on which the binary payload is optimal. -/
theorem exact_bits (n : Nat) (large : 9 ≤ n) (lo : 17*2^n ≤ width)
    (hi : 29*width+1 ≤ 512*2^n) (w : Nat) :
    WidthBits width w ↔ n+9 ≤ w := by
  have big : 512 ≤ (2 : Nat)^n := Nat.pow_le_pow_right (by decide : 0 < 2) large
  constructor
  · intro ok
    have low := necessary (by omega) ok
    have strict : 2^(n+8) < (2 : Nat)^w := by rw [Nat.pow_add]; omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp strict
  · intro enough
    apply sufficient
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) enough)
    rw [Nat.pow_add]
    omega

theorem exact_example (w : Nat) : WidthBits 8704 w ↔ 18 ≤ w :=
  exact_bits 9 (by decide) (by decide) (by decide) w

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
