import CVLab.FrontSixthHorizonCodec

namespace CVLab.FrontSixth.History.ActionRank.Horizon

variable {p : BlockProgram high t} {early : 60 ≤ t}
  {q : BlockProgram rule v} {late : 60 ≤ v}

/-- The erased validity proof ties all fields to one physical input.
    The exact width is retained so that a later cut may be placed correctly. -/
structure Entry (before : Directory p early) (u : Nat) where
  width : Nat
  old : Fin (count p early)
  tag : Fin (budget t u)
  valid : ∃ input, width = FrontStream.span input ∧ old = before.encode input ∧
    tag = store t u input

namespace Entry

variable {before : Directory p early}

def encode (before : Directory p early) (u : Nat) (input : Input) : Entry before u :=
  ⟨FrontStream.span input,before.encode input,store t u input,input,rfl,rfl,rfl⟩

theorem represented (a : Entry before u) : ∃ input, encode before u input = a := by
  obtain ⟨_,_,_,input,rfl,rfl,rfl⟩ := a
  exact ⟨input,rfl⟩

def target (a : Entry before u) (after : Directory q late) : Fin (count q late) :=
  recover before after u a.old a.width a.tag

theorem target_encode (before : Directory p early) (after : Directory q late)
    (lo : t ≤ v) (hi : v ≤ u) (input : Input) :
    (encode before u input).target after = after.encode input :=
  recover_exact before after lo hi input

theorem target_old (later : t ≤ u) (a : Entry before u) : a.target before = a.old := by
  obtain ⟨input,rfl⟩ := a.represented
  exact target_encode before before (Nat.le_refl _) later input

/-- One representative serves the entire horizon. No target directory
    or iteration over ages is needed to reconstruct it. -/
def replay (a : Entry before u) : Input :=
  (load before u a.old a.width a.tag).replay a.width

theorem replay_size (a : Entry before u) : a.replay.length ≤ 9 :=
  Form.replay_size _ _

theorem load_valid (later : t ≤ u) (a : Entry before u) :
    (load before u a.old a.width a.tag).Valid a.width := by
  obtain ⟨input,rfl⟩ := a.represented
  simp only [encode,load_exact before later]
  exact Form.reduce_valid early later _ (analyze_valid input)

theorem replay_span (later : t ≤ u) (a : Entry before u) :
    FrontStream.span a.replay = a.width :=
  Form.replay_span _ (load_valid later a)

/-- Even outside the horizon the rank of the representative agrees with
    the decoder. Its agreement with the original input requires the bounds
    in target_encode. -/
theorem replay_target (later : t ≤ u) (a : Entry before u) (after : Directory q late) :
    after.encode a.replay = a.target after :=
  Form.replay_rank after _ (load_valid later a)

theorem replay_exact (before : Directory p early) (after : Directory q late)
    (lo : t ≤ v) (hi : v ≤ u) (input : Input) :
    after.encode (encode before u input).replay = after.encode input := by
  rw [replay_target (Nat.le_trans lo hi),target_encode before after lo hi]

/-- All targets quantify over both rules and over every age in the interval.
    Distinct tags may denote the same observations. -/
def Eqv (a b : Entry before u) : Prop :=
  a.width = b.width ∧
  ∀ {rule : Bool} {v : Nat} {q : BlockProgram rule v} {late : 60 ≤ v}
    (after : Directory q late), t ≤ v → v ≤ u → a.target after = b.target after

theorem Eqv.refl (a : Entry before u) : Eqv a a := ⟨rfl,fun _ _ _ => rfl⟩

theorem Eqv.symm {a b : Entry before u} (h : Eqv a b) : Eqv b a :=
  ⟨h.1.symm,fun after lo hi => (h.2 after lo hi).symm⟩

theorem Eqv.trans {a b c : Entry before u} (h : Eqv a b) (k : Eqv b c) : Eqv a c :=
  ⟨h.1.trans k.1,fun after lo hi => (h.2 after lo hi).trans (k.2 after lo hi)⟩

theorem equivalence (before : Directory p early) (u : Nat) :
    Equivalence (Eqv (before := before) (u := u)) :=
  ⟨Eqv.refl,Eqv.symm,Eqv.trans⟩

/-- For encoded words the equivalence is precisely agreement in physical
    span and all six-line observations throughout the horizon. -/
theorem encode_eqv_iff (before : Directory p early) (u : Nat) (a b : Input) :
    Eqv (encode before u a) (encode before u b) ↔
      FrontStream.span a = FrontStream.span b ∧ ∀ rule v, t ≤ v → v ≤ u →
        ∀ past future offset, read rule v a past future offset = read rule v b past future offset := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro rule v lo hi
    let program := BlockProgram.prepare (t := v) (Compiled.prepare rule (FrontFifth.History.phaseOf v))
    let dir := Directory.prepare program (Nat.le_trans early lo)
    apply (dir.encode_eq_iff a b).mp
    rw [← target_encode before dir lo hi,← target_encode before dir lo hi,h.2 dir lo hi]
  · rintro ⟨width,same⟩
    refine ⟨width,?_⟩
    intro rule v q late after lo hi
    rw [target_encode before after lo hi,target_encode before after lo hi]
    exact (after.encode_eq_iff a b).mpr (same rule v lo hi)

theorem encode_replay (later : t ≤ u) (a : Entry before u) :
    Eqv (encode before u a.replay) a := by
  refine ⟨replay_span later a,?_⟩
  intro rule v q late after lo hi
  rw [target_encode before after lo hi,replay_target later]

/-- The two replays contain at most eighteen blocks in total. Construction
    uses only the original directory, regardless of the requested horizon. -/
def append (_later : t ≤ u) (a b : Entry before u) : Entry before u :=
  encode before u (a.replay ++ b.replay)

theorem append_size (a b : Entry before u) : (a.replay ++ b.replay).length ≤ 18 := by
  rw [List.length_append]
  exact Nat.add_le_add a.replay_size b.replay_size

theorem width_append (later : t ≤ u) (a b : Entry before u) :
    (append later a b).width = a.width + b.width := by
  simp only [append,encode,span_append,replay_span later]

theorem target_append (after : Directory q late) (lo : t ≤ v) (hi : v ≤ u)
    (a b : Entry before u) :
    (append (Nat.le_trans lo hi) a b).target after =
      after.compose (a.target after) (b.target after) := by
  rw [append,target_encode before after lo hi,after.encode_append,
    replay_target (Nat.le_trans lo hi),replay_target (Nat.le_trans lo hi)]

theorem old_append (later : t ≤ u) (a b : Entry before u) :
    (append later a b).old = before.compose a.old b.old := by
  simpa only [target_old later] using target_append before (Nat.le_refl _) later a b

theorem append_encode (before : Directory p early) (later : t ≤ u) (a b : Input) :
    Eqv (append later (encode before u a) (encode before u b)) (encode before u (a ++ b)) := by
  refine ⟨?_,?_⟩
  · rw [width_append]
    exact (span_append a b).symm
  · intro rule v q late after lo hi
    simp only [target_append after lo hi,target_encode before after lo hi,after.encode_append]

theorem Eqv.append (later : t ≤ u) {a b c d : Entry before u} (left : Eqv a b) (right : Eqv c d) :
    Eqv (Entry.append later a c) (Entry.append later b d) := by
  refine ⟨?_,?_⟩
  · rw [width_append,width_append,left.1,right.1]
  · intro rule v q late after lo hi
    rw [target_append after lo hi,target_append after lo hi,left.2 after lo hi,right.2 after lo hi]

theorem append_assoc (later : t ≤ u) (a b c : Entry before u) :
    Eqv (append later (append later a b) c) (append later a (append later b c)) := by
  refine ⟨?_,?_⟩
  · simp only [width_append,Nat.add_assoc]
  · intro rule v q late after lo hi
    simp only [target_append after lo hi,after.compose_assoc]

end Entry
end CVLab.FrontSixth.History.ActionRank.Horizon
