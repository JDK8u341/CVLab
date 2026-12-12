import CVLab.FrontSixthQuestion
import CVLab.FrontSixthThreeBits
import CVLab.FrontSixthThreeLookup
import CVLab.FrontSixthDenseAlgebra

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

open FrontFifth.History.ShortTail (Profile)
open Question (edge dark component threshold)
open Reset (point3 bit3 batch)

def Question.pulse (b : Nat) (i : Fin 12) : Question :=
  let x := point3 i
  ⟨x.1,60+4*b+x.2.1.val,by omega,.inr ⟨0,none⟩,x.2.2.val,.sixth⟩

theorem Question.pulse_eq (width m : Nat) (s : Profile) (b : Nat)
    (le : Reset.peak s.1 m ≤ b) (i : Fin 12) :
    (pulse b i).value width (.reset m s) = bit3 (mask s.1 m b) i := by
  rw [mask_eq _ _ _ le]
  change _ = bit3 (Reset.sample3 (Reset.window s.1 (m-8*b))) i
  rw [Reset.bit3_eq]
  let p := pulse b i
  change (p.program.catalog.decode p.late (.inr (p.program.catalog.index
    (FrontFifth.History.ShortTail.output s (2*p.age-1-m)))) (fun _ => true)
    (point3 i).2.2.val).2 = _
  rw [key_read]
  exact congrArg (fun v : Vector Response 7 => v[(point3 i).2.2.val].2)
    (Reset.trace_window m s (point3 i).1 b (point3 i).2.1)

def pick (test : Fin n → Question) (x y : Fin n → Bool) : Option Question :=
  ((List.finRange n).find? (fun i => decide (x i ≠ y i))).map test

def Verdict (width : Nat) (f g : Form) : Option Question → Prop
  | none => slot width f = slot width g
  | some p => p.value width f ≠ p.value width g

private theorem picked (test : Fin n → Question) (x y : Fin n → Bool)
    (left : ∀ i, (test i).value width f = x i) (right : ∀ i, (test i).value width g = y i)
    (done : (∀ i, x i = y i) → slot width f = slot width g) :
    Verdict width f g (pick test x y) := by
  unfold pick
  cases result : (List.finRange n).find? (fun i => decide (x i ≠ y i)) with
  | none =>
    apply done
    intro i
    exact Classical.byContradiction fun h => (List.find?_eq_none.mp result i (mem_finRange _)) (decide_eq_true h)
  | some i =>
    change (test i).value width f ≠ (test i).value width g
    rw [left,right]
    have diff := List.find?_some result
    exact of_decide_eq_true diff

def resetTest (m n : Nat) (s u : Profile) : Option Question :=
  let b := batch s.1 u.1 m n
  let x := mask s.1 m b
  let y := mask u.1 n b
  pick (Question.pulse b) (bit3 x) (bit3 y)

private theorem resetTest_ok (width m n : Nat) (s u : Profile) (eq : s.2.val = u.2.val) :
    Verdict width (.reset m s) (.reset n u) (resetTest m n s u) := by
  unfold resetTest
  refine picked _ _ _ (Question.pulse_eq _ _ _ _ (Nat.le_max_left _ _))
    (Question.pulse_eq _ _ _ _ (Nat.le_max_right _ _)) ?_
  intro bits
  apply (reset_slot _ _ _ _ _).mpr
  refine ⟨eq,(mask_batch_iff _ _ _ _).mp ?_⟩
  let b := batch s.1 u.1 m n
  rw [mask_eq _ _ b (Nat.le_max_left _ _),mask_eq _ _ b (Nat.le_max_right _ _)] at bits ⊢
  exact Reset.sample3_ext bits

def tipTest? (width : Nat) (x y : Question.Tag) : Option Question :=
  if pos : 0 < width then pick (edge width pos) (component x) (component y) else none

private theorem tipTest_ok (pos : 0 < width)
    (left : ∀ i, (edge width pos i).value width f = component x i)
    (right : ∀ i, (edge width pos i).value width g = component y i)
    (done : x = y → slot width f = slot width g) :
    Verdict width f g (tipTest? width x y) := by
  rw [tipTest?,dif_pos pos]
  exact picked _ _ _ left right fun h => done (Question.component_ext h)

/-- The descriptions themselves choose one physical cell. No target
    program, cone replay or scan over ages is needed to choose it. -/
def separate (width : Nat) (f g : Form) : Option Question :=
  if f.last = g.last then
    match f,g with
    | .reset m s,.reset n u => resetTest m n s u
    | .tip _ s,.tip _ u => tipTest? width (tipPattern s.1) (tipPattern u.1)
    | .tip _ s,.reset .. => tipTest? width (tipPattern s.1) dark
    | .reset ..,.tip _ u => tipTest? width dark (tipPattern u.1)
    | _,_ => none
  else some (threshold (max f.last g.last))

theorem verdict (left : f.Valid width) (right : g.Valid width) :
    Verdict width f g (separate width f g) := by
  unfold separate
  by_cases eq : f.last = g.last
  · rw [if_pos eq]
    cases f <;> cases g
    · rename_i n m
      change n = m at eq
      subst m
      exact rfl
    all_goals try (simp only [Form.last,Form.Valid] at eq left right; omega)
    · rename_i m s n u
      have pos : 0 < width := by unfold Form.Valid at left; omega
      refine tipTest_ok pos (Question.edge_tip pos left) (Question.edge_tip pos right) ?_
      intro tags
      have hx := tipPattern_inj _ _ (congrArg Prod.fst tags)
      obtain ⟨h,k⟩ := s
      obtain ⟨j,l⟩ := u
      change h = j at hx
      subst j
      change k.val = l.val at eq
      rw [slot,slot,Fin.ext eq]
    · rename_i m s n u
      have pos : 0 < width := by unfold Form.Valid at left; omega
      exact tipTest_ok pos (Question.edge_tip pos left) (Question.edge_reset pos right)
        (fun e => (tipPattern_nonzero _ e).elim)
    · rename_i m s n u
      have pos : 0 < width := by unfold Form.Valid at right; omega
      exact tipTest_ok pos (Question.edge_reset pos left) (Question.edge_tip pos right)
        (fun e => (tipPattern_nonzero _ e.symm).elim)
    · exact resetTest_ok _ _ _ _ _ eq
  · rw [if_neg eq]
    let n := max f.last g.last
    change (threshold n).value width f ≠ (threshold n).value width g
    rw [Question.threshold_eq left (Nat.le_max_left _ _),Question.threshold_eq right (Nat.le_max_right _ _)]
    intro same
    have := Bool.eq_iff_iff.mp same
    simp only [decide_eq_true_eq,n] at this
    omega

theorem separate_hit (a b : Word) (len : a.width = b.width)
    (hit : separate a.width a.form b.form = some p) : p.check a ≠ p.check b := by
  have valid : b.form.Valid a.width := len.symm ▸ (show b.form.Valid b.width from b.valid)
  have result := verdict (f := a.form) a.valid valid
  rw [hit,Verdict] at result
  rw [Question.check_eq,Question.check_eq,← len]
  exact result

theorem separate_none (a b : Word) (len : a.width = b.width) :
    separate a.width a.form b.form = none ↔ Token.ofWord a = Token.ofWord b := by
  have valid : b.form.Valid a.width := len.symm ▸ (show b.form.Valid b.width from b.valid)
  have result := verdict (f := a.form) a.valid valid
  rw [Token.equal_iff]
  cases hit : separate a.width a.form b.form with
  | none =>
    rw [hit,Verdict] at result
    exact iff_of_true rfl ((eqv_slot a b).mpr ⟨len,result⟩)
  | some p =>
    refine iff_of_false (by simp) ?_
    intro same
    apply separate_hit a b len hit
    rw [Question.check_eq,Question.check_eq,Question.value_decode,Question.value_decode,
      ((Word.eqv_iff a b).mp same).2 _ _ p.program p.late]

/-- Soundness on the original input blocks, even if their chosen
    representatives differ at other positions. -/
theorem separate_physical (a b : Input) (len : FrontStream.span a = FrontStream.span b)
    (hit : separate (FrontStream.span a) (analyze a) (analyze b) = some p) :
    p.physical a ≠ p.physical b := by
  rw [← Question.check_input,← Question.check_input]
  apply separate_hit (encode a) (encode b) len
  rw [form_encode,form_encode]
  exact hit

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense
