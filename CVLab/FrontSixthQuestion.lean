import CVLab.FrontSixthDenseEquiv

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

open FrontFifth.History (phaseOf)
open FrontFifth.History.ShortTail (Profile output)

inductive Line
  | outer | fifth | sixth
  deriving DecidableEq, Repr

def Line.select (line : Line) (r : Response) : Bool :=
  match line with
  | .outer => r.1.1.1.1.1
  | .fifth => r.1.2
  | .sixth => r.2

/-- One actual cell, with a common finite-interval past and all-live future.
    The column in cut-relative coordinates is offset minus age. -/
structure Question where
  rule : Bool
  age : Nat
  late : 60 ≤ age
  prior : Code age
  offset : Nat
  line : Line

namespace Question

def physical (p : Question) (input : Input) : Bool :=
  p.line.select (read p.rule p.age input (p.prior.representative p.age) (fun _ => true) p.offset)

def program (p : Question) : BlockProgram p.rule p.age :=
  BlockProgram.prepare (Compiled.prepare _ (phaseOf _))

def value (p : Question) (width : Nat) (f : Form) : Bool :=
  let out := f.effect p.program p.late width (p.program.catalog.compress p.prior)
  p.line.select (p.program.catalog.decode p.late out (fun _ => true) p.offset)

theorem encoded (q : BlockProgram high t) (late : 60 ≤ t) (raw : Code t) :
    q.catalog.encode (raw.representative t) = q.catalog.compress raw := by
  let code := q.catalog.compress raw
  change _ = code
  rw [← q.encode_witness late code,q.catalog.encode_eq_iff late]
  intro future offset
  rw [← representative_exact high late,← q.catalog.exact late,
    q.encode_witness late,q.catalog.decode_compress]

theorem value_decode (p : Question) (w : Word) :
    p.value w.width w.form =
      p.line.select (w.decode p.program p.late (p.prior.representative p.age) (fun _ => true) p.offset) := by
  rw [Word.decode,encoded p.program p.late]
  rfl

theorem value_input (p : Question) (input : Input) :
    p.value (FrontStream.span input) (analyze input) = p.physical input := by
  rw [← form_encode]
  exact (value_decode p (encode input)).trans (congrArg p.line.select
    (decode_encode p.program p.late input _ _ _))

/-- Check a proposed distinction without traversing a long live continuation. -/
def checkWith (p : Question) (q : BlockProgram p.rule p.age) (w : Word) : Bool :=
  let c := w.apply q p.late (q.catalog.compress p.prior)
  match p.line with
  | .outer => decide (2*p.age ≤ ((q.witness c).suffix (Nat.le_trans (by decide) p.late)).val+p.offset)
  | .fifth => (q.catalog.decode p.late c (fun _ => true) p.offset).1.2
  | .sixth => (q.catalog.decode p.late c (fun _ => true) p.offset).2

def check (p : Question) (w : Word) : Bool := p.checkWith p.program w

theorem checkWith_eq (p : Question) (q : BlockProgram p.rule p.age) (w : Word) :
    p.checkWith q w = p.line.select
      (w.decode q p.late (p.prior.representative p.age) (fun _ => true) p.offset) := by
  rw [Word.decode,encoded q p.late]
  unfold checkWith
  cases line : p.line <;> simp only [Line.select,outer_live]

theorem checkWith_input (p : Question) (q : BlockProgram p.rule p.age) (a : Input) :
    p.checkWith q (encode a) = p.physical a := by
  rw [checkWith_eq,decode_encode]
  rfl

theorem check_eq (p : Question) (w : Word) : p.check w = p.value w.width w.form := by
  rw [check,checkWith_eq,value_decode]

theorem check_input (p : Question) (a : Input) : p.check (encode a) = p.physical a := by
  rw [check_eq,form_encode]
  exact value_input p a

/-- Use the smallest allowed age with an unsaturated threshold. -/
def thresholdAge (n : Nat) := max 60 ((n+1)/2)

def threshold (n : Nat) : Question :=
  ⟨false,thresholdAge n,Nat.le_max_left _ _,.inr ⟨0,none⟩,2*thresholdAge n-n,.outer⟩

theorem threshold_eq (valid : f.Valid width) (le : f.last ≤ n) :
    (threshold n).value width f = decide (n ≤ f.last) := by
  let q : BlockProgram false (thresholdAge n) := (threshold n).program
  have late : 60 ≤ thresholdAge n := Nat.le_max_left _ _
  have room : n ≤ 2*thresholdAge n := by unfold thresholdAge; omega
  change (q.catalog.decode late
    (f.effect q late width (q.catalog.compress (.inr ⟨0,none⟩))) (fun _ => true)
    (2*thresholdAge n-n)).1.1.1.1.1 = _
  rw [outer_live]
  change decide (2*thresholdAge n ≤ q.liveLength late (f.effect q late width)+(2*thresholdAge n-n)) = _
  have agree := funext (Form.replay_effect q late f valid)
  rw [← agree,liveLength_advance,Form.replay_last,Nat.min_eq_right (by omega : f.last ≤ 2*thresholdAge n)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- A five-bit tag distinguishes all seven open tips from resets. -/
abbrev Tag := FourBits × Bool

def component (x : Tag) (i : Fin 5) : Bool :=
  (#v[x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2,x.2] : Vector Bool 5)[i.val]

theorem component_ext {x y : Tag} (eq : ∀ i, component x i = component y i) : x = y :=
  Prod.ext (Prod.ext (eq 0) (Prod.ext (eq 1) (Prod.ext (eq 2) (eq 3)))) (eq 4)

def edge (width : Nat) (pos : 0 < width) (i : Fin 5) : Question :=
  let t := probeAge width
  let d := if i.val = 4 then 6 else 0
  have room : width+20 ≤ 2*t := (probeAge_large width).2
  ⟨false,t,(probeAge_large width).1,.inl ⟨2*t-8+1-width-d,by dsimp only [d]; split <;> omega⟩,
    if i.val = 2 ∨ i.val = 3 then 2 else 0, if i.val = 1 ∨ i.val = 3 then .sixth else .fifth⟩

private theorem edge_bits (pos : 0 < width) (i : Fin 5) (f : Form) :
    let q := (edge width pos i).program
    let late := (probeAge_large width).1
    let out := fun d (small : d ≤ 6) =>
      f.effect q late width (probeCode width _ d (probeAge_large width).2 pos small)
    (edge width pos i).value width f =
      component (tipBits q late (fun _ => true) (out 0 (by decide)) (out 6 (by decide))) i := by
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => rfl

theorem edge_tip (pos : 0 < width) (valid : (Form.tip m s).Valid width) (i : Fin 5) :
    (edge width pos i).value width (.tip m s) = component (tipPattern s.1) i := by
  rw [edge_bits]
  exact congrArg (fun tag => component tag i) (probe_physical _ valid _)

def dark : Tag := ((false,false,false,false),false)

theorem edge_reset (pos : 0 < width) (valid : (Form.reset m s).Valid width) (i : Fin 5) :
    (edge width pos i).value width (.reset m s) = component dark i := by
  rw [edge_bits]
  dsimp only
  rw [probe_reset _ _ valid (probeAge_large width).2,probe_reset _ _ valid (probeAge_large width).2]
  exact congrArg (fun tag => component tag i) (tipBits_blank _ _ (probeAge_phase width) _ _)

end Question

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense
