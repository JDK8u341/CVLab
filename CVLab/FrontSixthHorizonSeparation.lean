import CVLab.FrontSixthHorizonLower
import CVLab.FrontSixthHorizonBand

namespace CVLab.FrontSixth.History.ActionRank.Horizon

variable {p : BlockProgram true t} {early : 60 ≤ t}

theorem pulse_bits (before : Directory p early) (phase : FrontFifth.History.phaseOf t = 2)
    (later : t+5 ≤ u) (possible : Bits before u w) :
    29*((u-t-5)/4) ≤ 2^w :=
  Pulse.lower before phase (by omega) (bits_to_alphabet before possible)

/-- For an old HighLife action at phase two the explicit common codec
    is at most one bit above any deterministic scheme beyond this gap. -/
theorem within_one_bit (before : Directory p early) (phase : FrontFifth.History.phaseOf t = 2)
    (gap : 289 ≤ u-t) (possible : Bits before u w) :
    budget t u ≤ 2^(w+1) := by
  have low := pulse_bits before phase (by omega) possible
  have enough : 12 ≤ w := by
    apply Nat.le_of_not_lt
    intro small
    have : 2^w ≤ (2048 : Nat) := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 11 by omega)
    omega
  have high : 4096 ≤ (2 : Nat)^w := Nat.pow_le_pow_right (by decide : 0 < 2) enough
  rw [Nat.pow_succ]
  unfold budget
  omega

/-- Infinitely many unbounded horizons have an exact answer in bits.
    Rounding to a binary alphabet removes the remaining gap. -/
theorem full_exact (before : Directory p early) (phase : FrontFifth.History.phaseOf t = 2)
    (n : Nat) (large : 6 ≤ n) (w : Nat) :
    Bits before (t + 9*2^n) w ↔ n+7 ≤ w := by
  have big : 64 ≤ (2 : Nat)^n := Nat.pow_le_pow_right (by decide : 0 < 2) large
  constructor
  · intro possible
    have low := pulse_bits before phase (by omega) possible
    have force : 2^(n+6) < (2 : Nat)^w := by
      rw [Nat.pow_add]
      omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp force
  · intro enough
    apply bits_sufficient before
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) enough)
    rw [Nat.pow_add]
    unfold budget
    omega

/-- The last ninth of the same interval is no more expensive than its
    endpoint. Any intermediate starting age in this range works. -/
theorem late_band_exact (before : Directory p early) (n : Nat) (large : 6 ≤ n)
    (start : t+8*2^n ≤ s) (finish : s ≤ t+9*2^n) (w : Nat) :
    Band.Bits before s (t+9*2^n) w ↔ n+5 ≤ w := by
  have big : 64 ≤ (2 : Nat)^n := Nat.pow_le_pow_right (by decide : 0 < 2) large
  constructor
  · intro possible
    have low := Band.necessary before (by omega) finish possible
    have force : 2^(n+4) < (2 : Nat)^w := by
      rw [Nat.pow_add]
      omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp force
  · intro enough
    apply Band.sufficient before (by omega)
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) enough)
    rw [Nat.pow_add]
    unfold Band.size budget
    omega

/-- Identical old information and the same two rules on both sides.
    Only the set of allowed query ages changes. -/
theorem two_bit_separation (before : Directory p early) (phase : FrontFifth.History.phaseOf t = 2)
    (n : Nat) (large : 6 ≤ n) (w : Nat) :
    let u := t+9*2^n
    (Band.Bits before t u w ↔ n+7 ≤ w) ∧
    (Band.Bits before (t+8*2^n) u w ↔ n+5 ≤ w) ∧
    (Band.Bits before u u w ↔ n+5 ≤ w) := by
  dsimp only
  rw [Band.full_iff]
  exact ⟨full_exact before phase n large w,
    late_band_exact before n large (Nat.le_refl _) (by omega) w,
    late_band_exact before n large (by omega) (Nat.le_refl _) w⟩

end CVLab.FrontSixth.History.ActionRank.Horizon
