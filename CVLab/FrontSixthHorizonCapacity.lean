import CVLab.FrontSixthHorizonCodec

namespace CVLab.FrontSixth.History.ActionRank.Horizon

open FrontFifth.History (phaseOf)

variable {p : BlockProgram high t} {early : 60 ≤ t}

/-- One common field for both rules and every age in the closed
    interval. Decoders may be chosen independently for each query
    rule and age and need not implement rank recovery. -/
def Supports (before : Directory p early) (u : Nat) (save : Input → α) : Prop :=
  ∀ (rule : Bool) (v : Nat), t ≤ v → v ≤ u →
    ∃ decode : Fin (count p early) → Nat → α → (Int → Bool) → (Int → Bool) → Nat → Response,
      AgeTransfer.Universal.Reads before rule v save decode

def Suffices (before : Directory p early) (u k : Nat) : Prop :=
  ∃ save : Input → Fin k, Supports before u save

theorem supports_store (before : Directory p early) (u : Nat) :
    Supports before u (store t u) := by
  intro rule v lo hi
  let q := BlockProgram.prepare (t := v) (Compiled.prepare rule (phaseOf v))
  let after := Directory.prepare q (Nat.le_trans early lo)
  exact ⟨_,correct before after lo hi⟩

theorem sufficient (before : Directory p early) (u : Nat) :
    Suffices before u (budget t u) :=
  ⟨_,supports_store before u⟩

theorem necessary (before : Directory p early) (later : t ≤ u)
    (valid : Suffices before u k) : 2*(u-t)+1 ≤ k := by
  obtain ⟨save,reads⟩ := valid
  let q := BlockProgram.prepare (t := u) (Compiled.prepare high (phaseOf u))
  let after := Directory.prepare q (Nat.le_trans early later)
  exact AgeTransfer.Universal.necessary before after later ⟨save,reads high u later (Nat.le_refl u)⟩

/-- Any collision of old rank, exact length and side field forces
    equality of the actions throughout the interval. -/
theorem Supports.equal {before : Directory p early} {save : Input → α}
    (ok : Supports before u save) {q : BlockProgram rule v} {late : 60 ≤ v}
    (after : Directory q late) (lo : t ≤ v) (hi : v ≤ u) {a b : Input}
    (old : before.encode a = before.encode b) (len : FrontStream.span a = FrontStream.span b)
    (tag : save a = save b) : after.encode a = after.encode b := by
  obtain ⟨decode,valid⟩ := ok rule v lo hi
  apply (after.encode_eq_iff a b).mpr
  intro past future offset
  rw [← valid,← valid,old,len,tag]

/-- Cost in bits is at most three above the long-run lower bound
    once the time difference reaches 56. -/
theorem within_three_bits (before : Directory p early) (gap : 56 ≤ u-t)
    (possible : Suffices before u (2^w)) : budget t u ≤ 2^(w+3) := by
  have low := necessary before (by omega) possible
  rw [Nat.pow_add]
  unfold budget
  omega

end CVLab.FrontSixth.History.ActionRank.Horizon
