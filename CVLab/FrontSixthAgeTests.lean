import CVLab.FrontSixthDenseEquiv
import CVLab.FrontSixthThreePhases
import CVLab.FrontSixthAgeObstruction
import CVLab.FrontSixthAgeSamples

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

open FrontFifth.History (phaseOf)
open FrontFifth.History.ShortTail (Profile output)

/-- An alternative exact test using the first occurrence of each joint
    phase and pair of capped offsets. It uses no pulse classification. -/
theorem plateau_tests (width m n : Nat) (s u : Profile) :
    (∀ rule t, EqualAt width (.reset m s) (.reset n u) rule t) ↔
      ∀ t ∈ ages m n, ∀ rule, EqualAt width (.reset m s) (.reset n u) rule t := by
  refine ⟨fun all t _ rule => all rule t,?_⟩
  intro tested rule t q late code
  obtain ⟨v,member,phase,a,b⟩ := ages_cover m n t late
  have eq := (reset_at (ages_late member)).mp (tested v member rule)
  unfold Reset.trace at eq
  rw [phase,output_cap s _ _ a,output_cap u _ _ b] at eq
  exact (reset_at late).mpr eq q late code

def three : Reset.Detector :=
  ⟨Reset.sample3,Reset.sample3_dark,Reset.sample3_lit,Reset.sample3_sep⟩

def triple (b : Nat) : List Nat := [61+4*b,62+4*b,63+4*b]

private theorem triple_mem (b : Nat) (r : Fin 4) (pos : 1 ≤ r.val) :
    60+4*b+r.val ∈ triple b := by
  have := r.isLt
  simp only [triple,List.mem_cons,List.not_mem_nil]
  omega

def choose (width : Nat) : Form → Form → List Nat
  | .reset m s,.reset n u => triple (Reset.batch s.1 u.1 m n)
  | _,_ => [probeAge width]

theorem choose_length (width : Nat) (f g : Form) : (choose width f g).length ≤ 3 := by
  cases f <;> cases g <;> simp [choose,triple]

theorem choose_late (h : t ∈ choose width f g) : 60 ≤ t := by
  have := (probeAge_large width).1
  cases f <;> cases g <;> simp only [choose,triple,List.mem_cons,List.not_mem_nil,or_false] at h <;> omega

private theorem reset_three (width m n : Nat) (s u : Profile)
    (known : ∀ t ∈ triple (Reset.batch s.1 u.1 m n), ∀ rule,
      EqualAt width (.reset m s) (.reset n u) rule t) :
    slot width (.reset m s) = slot width (.reset n u) := by
  let b := Reset.batch s.1 u.1 m n
  have joint (rule : Bool) (r : Fin 4) (pos : 1 ≤ r.val) :
      Reset.trace m s rule (60+4*b+r.val) = Reset.trace n u rule (60+4*b+r.val) :=
    (reset_at (by omega)).mp (known _ (triple_mem b r pos) rule)
  apply (reset_slot _ _ _ _ _).mpr
  refine ⟨congrArg (fun x : Signature => x.1.val) (joint false 1 (by decide)),three.exact _ _ _ _ ?_⟩
  apply Reset.sample3_eq
  intro rule r pos _
  have w := congrArg Prod.snd (joint rule r pos)
  rw [Reset.trace_window,Reset.trace_window] at w
  exact w

theorem slot_of_three (ok : Form.Valid width f) (valid : Form.Valid width g)
    (known : ∀ t ∈ choose width f g, ∀ rule, EqualAt width f g rule t) :
    slot width f = slot width g := by
  cases f <;> cases g
  all_goals first | exact slot_of_tests ok valid known | exact reset_three _ _ _ _ _ known

def Observed (a b : Word) (times : List Nat) : Prop :=
  ∀ t ∈ times, ∀ rule (q : BlockProgram rule t) (late : 60 ≤ t) past future offset,
    a.decode q late past future offset = b.decode q late past future offset

theorem observed_at (len : a.width = b.width) (obs : Observed a b times)
    (member : t ∈ times) (rule : Bool) : EqualAt a.width a.form b.form rule t := by
  intro q late code
  let dir := Directory.prepare q late
  have same : dir.encode a.replay = dir.encode b.replay := by
    apply (dir.encode_eq_iff _ _).mpr
    intro past future offset
    rw [← a.decode_replay q late,← b.decode_replay q late]
    exact obs _ member rule q late past future offset
  have actions := congrArg (fun i => (dir.get i).run code) same
  dsimp only at actions
  rw [dir.encode_exact,dir.encode_exact,a.apply_replay,b.apply_replay,Word.apply,Word.apply,← len] at actions
  exact actions

/-- A pair-dependent test of at most three target ages characterizes
    equality at all ages. The choice uses only the two input descriptions. -/
theorem three_iff (a b : Word) (len : a.width = b.width) :
    a.Eqv b ↔ Observed a b (choose a.width a.form b.form) := by
  refine ⟨fun eq t _ rule => ((Word.eqv_iff a b).mp eq).2 rule t,?_⟩
  intro obs
  have valid : b.form.Valid a.width := len.symm ▸ (show b.form.Valid b.width from b.valid)
  exact (eqv_slot a b).mpr ⟨len,slot_of_three a.valid valid
    (fun _ member rule => observed_at len obs member rule)⟩

/-- A width-only schedule for comparison. It is used for the bound,
    not by the constant-size equivalence checker. -/
def schedule (width : Nat) : List Nat :=
  probeAge width :: (List.range ((width-111)/8+1)).flatMap triple

theorem schedule_length (width : Nat) :
    (schedule width).length = 3*((width-111)/8)+4 := by
  have size (xs : List Nat) : (xs.flatMap triple).length = 3*xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 3+_ = _
      omega
  rw [schedule,List.length_cons,size,List.length_range]
  omega

theorem peak_le (ok : Form.Valid width (.reset m s)) :
    Reset.peak s.1 m ≤ (width-111)/8 := by
  unfold Reset.peak
  cases hit : Reset.index s.1 m with
  | none => exact Nat.zero_le _
  | some p =>
    obtain ⟨i,a⟩ := p
    obtain ⟨_,eq,_,small,low,_⟩ := Reset.index_at hit
    change i ≤ _
    unfold Form.Valid at ok
    omega

theorem schedule_covers (ok : Form.Valid width f) (valid : Form.Valid width g)
    (member : t ∈ choose width f g) : t ∈ schedule width := by
  cases f <;> cases g
  all_goals first | exact List.mem_cons.mpr (.inl (List.mem_singleton.mp member)) | skip
  right
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr ?_,member⟩
  exact Nat.lt_succ_of_le (Nat.max_le.mpr ⟨peak_le ok,peak_le valid⟩)

theorem determines (width : Nat) : Obstruction.Determines width (schedule width) := by
  intro a b wa wb agreement
  subst width
  have valid : b.form.Valid a.width := wb ▸ (show b.form.Valid b.width from b.valid)
  apply (three_iff a b wb.symm).mpr
  exact fun t mem => agreement t (schedule_covers a.valid valid mem)

/-- The linear coefficient of a width-only schedule is optimal. On
    width 8g+120 this list differs from any optimal list by at most seven. -/
theorem fixed_gap (g : Nat) (ok : Obstruction.Determines (8*g+120) times) :
    (schedule (8*g+120)).length ≤ times.length+7 := by
  have := Obstruction.lower ok (g := g) (Nat.le_refl _)
  rw [schedule_length]
  omega

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense
