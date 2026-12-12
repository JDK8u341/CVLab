import CVLab.FrontSixthHorizonAnalyze
import CVLab.FrontSixthHorizonReplay

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open FrontFifth.History.ShortTail (Profile profileNumber profileByNumber profileByNumber_number profileNumber_byNumber)

/-- The zero remainder denotes a terminal run. The other remainders
    name short profiles. The exact span disambiguates tips and resets. -/
def number : Form → Nat
  | .run n => 29*n
  | .tip m s | .reset m s => 29*m+1+(profileNumber s).val

def unpack (width z : Nat) : Form :=
  let m := z/29
  if z%29 = 0 then .run m
  else
    let s := profileByNumber ⟨z%29-1,by omega⟩
    if m+1+s.1.val = width then .tip m s else .reset m s

theorem number_bound (f : Form) (ok : f.Valid width) : number f < 29*width+1 := by
  cases f with
  | run n => simp only [Form.Valid,number] at ok ⊢; omega
  | tip m s | reset m s =>
    have := (profileNumber s).isLt
    simp only [Form.Valid,number] at ok ⊢
    omega

private theorem mixed (width m : Nat) (s : Profile) :
    unpack width (29*m+1+(profileNumber s).val) =
      if m+1+s.1.val = width then .tip m s else .reset m s := by
  have := (profileNumber s).isLt
  have lookup : (⟨(29*m+1+(profileNumber s).val)%29-1,by omega⟩ : Fin 28) = profileNumber s :=
    Fin.ext (by dsimp; omega)
  unfold unpack
  dsimp only
  rw [if_neg (by omega),lookup,profileByNumber_number,
    show (29*m+1+(profileNumber s).val)/29 = m by omega]

theorem unpack_number (f : Form) (ok : f.Valid width) :
    unpack width (number f) = f := by
  cases f with
  | run n =>
    simp only [number,unpack]
    rw [if_pos (by omega),show 29*n/29 = n by omega]
  | tip m s => rw [number,mixed,if_pos (show m+1+s.1.val = width from ok)]
  | reset m s => rw [number,mixed,if_neg (Nat.ne_of_lt ok.2)]

/-- No initial rule, old rank or last queried age is required. -/
structure Word where
  width : Nat
  code : Fin (29*width+1)
  valid : (unpack width code.val).Valid width

theorem number_unpack (width z : Nat) : number (unpack width z) = z := by
  unfold unpack
  dsimp only
  split
  · rw [number]
    omega
  · split <;> rw [number,profileNumber_byNumber] <;> dsimp only <;> omega

local instance (f : Form) (width : Nat) : Decidable (f.Valid width) := by
  cases f <;> unfold Form.Valid <;> infer_instance

/-- The verifier needs only the three local conditions on the parsed
    form. A valid description always has a physical representative. -/
def check? (width z : Nat) : Option Word :=
  if valid : (unpack width z).Valid width then
    some ⟨width,⟨z, by simpa only [number_unpack] using number_bound _ valid⟩,valid⟩
  else none

theorem checked (width z : Nat) : (check? width z).isSome = true ↔ (unpack width z).Valid width := by
  rw [check?]
  split <;> simp [*]

theorem check_word (w : Word) : check? w.width w.code.val = some w := by
  rw [check?,dif_pos w.valid]

def encode (input : Input) : Word :=
  ⟨FrontStream.span input,⟨number (analyze input),number_bound _ (analyze_valid input)⟩,
    by rw [unpack_number _ (analyze_valid input)]; exact analyze_valid input⟩

def Word.form (w : Word) := unpack w.width w.code.val

def Word.replay (w : Word) := w.form.replay w.width

theorem Word.span (w : Word) : FrontStream.span w.replay = w.width := w.form.replay_span w.valid

theorem Word.size (w : Word) : w.replay.length ≤ 9 := w.form.replay_size _

theorem form_encode (input : Input) : (encode input).form = analyze input :=
  unpack_number _ (analyze_valid input)

def Word.apply (w : Word) (q : BlockProgram rule v) (late : 60 ≤ v)
    (code : CompactCode rule v) : CompactCode rule v :=
  w.form.effect q late w.width code

theorem apply_encode (q : BlockProgram rule v) (late : 60 ≤ v)
    (input : Input) (code : CompactCode rule v) :
    (encode input).apply q late code = q.advance late code input := by
  rw [Word.apply,form_encode]
  exact (analyze_spec q late input).2.2 code

theorem Word.apply_replay (w : Word) (q : BlockProgram rule v) (late : 60 ≤ v)
    (code : CompactCode rule v) : q.advance late code w.replay = w.apply q late code :=
  Form.replay_effect q late w.form w.valid code

/-- The block program suffices to read the six lines. There is no
    compilation of an action directory at either time. -/
def Word.decode (w : Word) (q : BlockProgram rule v) (late : 60 ≤ v)
    (past future : Int → Bool) (offset : Nat) : Response :=
  q.catalog.decode late (w.apply q late (q.catalog.encode past)) future offset

theorem decode_encode (q : BlockProgram rule v) (late : 60 ≤ v) (input : Input)
    (past future : Int → Bool) (offset : Nat) :
    (encode input).decode q late past future offset = read rule v input past future offset := by
  rw [Word.decode,apply_encode,q.advance_encode,q.catalog.exact late]
  rfl

def Word.append (a b : Word) : Word := encode (a.replay ++ b.replay)

theorem Word.append_width (a b : Word) : (a.append b).width = a.width+b.width := by
  simp only [append,encode,span_append,Word.span]

theorem Word.apply_append (a b : Word) (q : BlockProgram rule v) (late : 60 ≤ v)
    (code : CompactCode rule v) :
    (a.append b).apply q late code = b.apply q late (a.apply q late code) := by
  rw [append,apply_encode,q.advance_append,a.apply_replay,b.apply_replay]

def Word.Eqv (a b : Word) : Prop :=
  a.width = b.width ∧ ∀ {rule v} (q : BlockProgram rule v) (late : 60 ≤ v) code,
    a.apply q late code = b.apply q late code

/-- Every legal payload has an equal-width physical realization.
    The original raw bits outside the observed interface may differ. -/
theorem Word.decode_replay (w : Word) (q : BlockProgram rule v) (late : 60 ≤ v)
    (past future : Int → Bool) (offset : Nat) :
    w.decode q late past future offset = read rule v w.replay past future offset := by
  rw [← decode_encode q late,Word.decode,Word.decode,apply_encode,w.apply_replay]

/-- Quantifying over compact histories loses no observable distinctions.
    The rank directory is used only in the proof of the reverse direction. -/
theorem Word.eqv_iff (a b : Word) :
    a.Eqv b ↔ a.width = b.width ∧ ∀ rule v, ∀ (q : BlockProgram rule v) (late : 60 ≤ v),
      ∀ past future offset, a.decode q late past future offset = b.decode q late past future offset := by
  constructor
  · intro same
    refine ⟨same.1,?_⟩
    intro rule v q late past future offset
    rw [decode,decode,same.2 q late]
  · rintro ⟨width,same⟩
    refine ⟨width,?_⟩
    intro rule v q late code
    let dir := Directory.prepare q late
    have equal : dir.encode a.replay = dir.encode b.replay := by
      apply (dir.encode_eq_iff _ _).mpr
      intro past future offset
      rw [← a.decode_replay q late,← b.decode_replay q late,same rule v q late]
    rw [← a.apply_replay,← b.apply_replay,← dir.encode_exact,← dir.encode_exact,equal]

theorem Word.Eqv.append {a b c d : Word} (left : a.Eqv b) (right : c.Eqv d) :
    (a.append c).Eqv (b.append d) := by
  refine ⟨by rw [append_width,append_width,left.1,right.1],?_⟩
  intro rule v q late code
  rw [apply_append,apply_append,left.2 q late,right.2 q late]

theorem Word.append_assoc (a b c : Word) : ((a.append b).append c).Eqv (a.append (b.append c)) := by
  refine ⟨by simp only [append_width,Nat.add_assoc],?_⟩
  intro rule v q late code
  simp only [apply_append]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
