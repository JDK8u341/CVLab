import CVLab.FrontSixthHorizonBits

namespace CVLab.FrontSixth.History.ActionRank.Horizon.Band

open FrontFifth.History (phaseOf)

/-- The old action belongs to age t. The requested band may start
    much later at s. Only terminal live lengths need the whole gap. -/
def size (t s u : Nat) := max (2*(u-t)+1) (budget s u)

def tag (t s u : Nat) (f : Form) : Fin (size t s u) :=
  if 7 ≤ f.last then
    ⟨min (2*(u-t)) (f.last-2*t),by unfold size; omega⟩
  else Fin.castLE (Nat.le_max_right _ _) (f.tag s u)

def load (t s u width n : Nat) (z : Fin (size t s u)) : Form :=
  if 7 ≤ n then .run (n+z.val)
  else unpack s u width n ⟨min z.val (budget s u-1),by unfold budget; omega⟩

theorem load_tag (start : 60 ≤ t) (first : t ≤ s) (last : s ≤ u)
    (f : Form) (ok : f.Valid width) :
    load t s u width (min (2*t) f.last) (tag t s u f) = f.reduce s u := by
  unfold load tag
  by_cases long : 7 ≤ f.last
  · rw [if_pos (by omega : 7 ≤ min (2*t) f.last),if_pos long]
    cases f with
    | run n =>
      simp only [Form.last,Form.reduce]
      congr 1
      omega
    | tip m shape | reset m shape =>
      have := shape.1.isLt
      have := shape.2.isLt
      simp only [Form.last] at long
      omega
  · rw [if_neg (by omega : ¬ 7 ≤ min (2*t) f.last),if_neg long,
      show min (2*t) f.last = min (2*s) f.last by omega]
    refine Eq.trans ?_ (unpack_tag (Nat.le_trans start first) last f ok)
    apply congrArg (unpack s u width _)
    apply Fin.ext
    simp only [Fin.coe_castLE]
    have := (f.tag s u).isLt
    omega

def store (t s u : Nat) (input : Input) : Fin (size t s u) := tag t s u (analyze input)

variable {p : BlockProgram high t} {early : 60 ≤ t} {q : BlockProgram rule v} {late : 60 ≤ v}

def recover (before : Directory p early) (after : Directory q late) (s u : Nat)
    (old : Fin (count p early)) (width : Nat) (z : Fin (size t s u)) : Fin (count q late) :=
  (load t s u width (p.liveLength early (before.get old).run) z).rank after width

theorem recover_exact (before : Directory p early) (after : Directory q late)
    (first : t ≤ s) (lo : s ≤ v) (hi : v ≤ u) (input : Input) :
    recover before after s u (before.encode input) (FrontStream.span input) (store t s u input) =
      after.encode input := by
  rw [recover,store,AgeTransfer.liveLength_final,← analyze_last,
    load_tag early first (Nat.le_trans lo hi) _ (analyze_valid input)]
  apply after.extensional
  intro code
  rw [Form.rank_effect,after.encode_exact,
    Form.reduce_effect q late (Nat.le_trans early first) lo hi _ (analyze_valid input)]
  exact (analyze_spec q late input).2.2 code

/-- A single fixed-width payload covers every rule and age in [s,u]. -/
def Bits (before : Directory p early) (s u w : Nat) : Prop :=
  ∃ save : Input → BitVec w, ∀ (rule : Bool) (v : Nat), s ≤ v → v ≤ u →
    ∃ decode : Fin (count p early) → Nat → BitVec w → (Int → Bool) → (Int → Bool) → Nat → Response,
      AgeTransfer.Universal.Reads before rule v save decode

theorem full_iff (before : Directory p early) (u w : Nat) :
    Bits before t u w ↔ Horizon.Bits before u w := Iff.rfl

theorem sufficient (before : Directory p early) (first : t ≤ s) (fits : size t s u ≤ 2^w) :
    Bits before s u w := by
  let pack := fun i : Fin (size t s u) => BitVec.ofFin (Fin.castLE fits i)
  let narrow := fun bits : BitVec w =>
    (⟨min bits.toNat (size t s u-1),by unfold size; omega⟩ : Fin (size t s u))
  have retract (i : Fin (size t s u)) : narrow (pack i) = i := by
    apply Fin.ext
    change min i.val (size t s u-1) = i.val
    have := i.isLt
    omega
  refine ⟨fun input => pack (store t s u input),?_⟩
  intro rule v lo hi
  let q := BlockProgram.prepare (t := v) (Compiled.prepare rule (phaseOf v))
  let after := Directory.prepare q (Nat.le_trans early (Nat.le_trans first lo))
  refine ⟨fun old width bits => after.decode (recover before after s u old width (narrow bits)),?_⟩
  intro input past future offset
  dsimp only
  rw [retract,recover_exact before after first lo hi]
  exact after.correct input past future offset

theorem necessary (before : Directory p early) (first : t ≤ s) (last : s ≤ u)
    (possible : Bits before s u w) : 2*(u-t)+1 ≤ 2^w := by
  obtain ⟨save,serve⟩ := possible
  obtain ⟨decode,valid⟩ := serve high u last (Nat.le_refl u)
  let q := BlockProgram.prepare (t := u) (Compiled.prepare high (phaseOf u))
  let after := Directory.prepare q (Nat.le_trans early (Nat.le_trans first last))
  exact AgeTransfer.Universal.necessary before after (Nat.le_trans first last)
    ⟨fun input => (save input).toFin,fun i width j => decode i width (BitVec.ofFin j),
      fun input past future offset => valid input past future offset⟩

/-- If the short-tail table fits in the binary alphabet forced by
    terminal lengths, the cost is sharp for the entire late band. -/
theorem optimal (before : Directory p early) (first : t ≤ s) (last : s ≤ u)
    (room : budget s u ≤ 2^w) :
    Bits before s u w ↔ 2*(u-t)+1 ≤ 2^w := by
  refine ⟨necessary before first last,fun lower => sufficient before first ?_⟩
  unfold size
  omega

/-- With no earlier queries, allowing both target rules costs no
    additional bits once the span lower bound exceeds 64. -/
theorem endpoint (before : Directory p early) (gap : 32 ≤ u-t) (w : Nat) :
    Bits before u u w ↔ 2*(u-t)+1 ≤ 2^w := by
  refine ⟨necessary before (by omega) (Nat.le_refl _),fun lower => ?_⟩
  have enough : 7 ≤ w := by
    apply Nat.le_of_not_lt
    intro small
    have : 2^w ≤ (64 : Nat) := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 6 by omega)
    omega
  have high : 128 ≤ (2 : Nat)^w := Nat.pow_le_pow_right (by decide : 0 < 2) enough
  apply sufficient before (by omega)
  unfold size budget
  omega

end CVLab.FrontSixth.History.ActionRank.Horizon.Band
