import CVLab.FrontSixthCutWindow

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Graph

open SharedProgram
open FrontFifth.History.OrdinalActionProgram (Kind Physical physical)
open FrontFifth.History.Segment (repeated)

/-- Action constructors have only action dependencies. The other two
    sorts can be erased when the requested result is an action. -/
abbrev Value (α : Type) : Kind → Type
  | .action => α
  | .history | .response => Unit

private def project (literal : Bool → Nat → α) (join : α → α → α) :
    Interpreter (ActionProgram.Op high t) (Value α)
  | _,_,.block bit n,.nil => literal bit n
  | _,_,.concat,.cons a (.cons b .nil) => join a b
  | _,_,.initial _,_ => ()
  | _,_,.apply,_ => ()
  | _,_,.read _ _,_ => ()

def interpret : Interpreter (ActionProgram.Op high t) (Value Word) :=
  project (fun bit n => encode [⟨bit,n⟩]) Word.append

/-- Specification only. Keep the input blocks literally, with no choice
    of rule, time, initial history or terminal horizon. -/
def reference : Interpreter (ActionProgram.Op high t) (Value Input) :=
  project (fun bit n => [⟨bit,n⟩]) List.append

def related (r : α → β → Prop) : ∀ k, Value α k → Value β k → Prop
  | .action,a,b => r a b
  | .history,_,_ | .response,_,_ => True

private theorem simulate (r : α → β → Prop)
    (f : Bool → Nat → α) (a : α → α → α) (g : Bool → Nat → β) (b : β → β → β)
    (block : ∀ bit n, r (f bit n) (g bit n))
    (join : ∀ {x y u v}, r x u → r y v → r (a x y) (b u v))
    (graph : Program (ActionProgram.Op high t) Γ .action)
    (left : Env (Value α) Γ) (right : Env (Value β) Γ)
    (agree : ∀ {k} (ref : Ref Γ k), related r k (left.lookup ref) (right.lookup ref)) :
    r (graph.eval (Value := Value α) (s := .action) (project f a) left)
      (graph.eval (Value := Value β) (s := .action) (project g b) right) := by
  refine graph.eval_related (related r) (project f a) (project g b) ?_ left right agree
  intro ks k op args specs same
  cases op with
  | block bit n => cases args; cases specs; exact block bit n
  | concat =>
    obtain _ | ⟨_,_ | ⟨_,tail⟩⟩ := args
    cases tail
    obtain _ | ⟨_,_ | ⟨_,tail⟩⟩ := specs
    cases tail
    exact join same.1 same.2.1
  | initial | apply | read => trivial

def run (graph : Program (ActionProgram.Op high t) Γ .action) (inputs : Env (Value Word) Γ) : Word :=
  graph.eval (Value := Value Word) (s := .action) interpret inputs

def expand (graph : Program (ActionProgram.Op high t) Γ .action) (inputs : Env (Value Input) Γ) : Input :=
  graph.eval (Value := Value Input) (s := .action) reference inputs

/-- Each reference, including repeated operands, refers to the same
    environment slot before and after a substitution. -/
theorem eval_replace (graph : Program (ActionProgram.Op high t) Γ .action)
    (a b : Env (Value Word) Γ)
    (agree : ∀ {k} (r : Ref Γ k), related Word.Eqv k (a.lookup r) (b.lookup r)) :
    (run graph a).Eqv (run graph b) :=
  simulate Word.Eqv (fun bit n => encode [⟨bit,n⟩]) Word.append
    (fun bit n => encode [⟨bit,n⟩]) Word.append
    (fun _ _ => ⟨rfl,fun _ _ _ => rfl⟩) Word.Eqv.append graph a b agree

/-- Only the action slots require witnesses of equivalence. -/
theorem eval_substitute (graph : Program (ActionProgram.Op high t) Γ .action)
    (a b : Env (Value Word) Γ)
    (agree : ∀ r : Ref Γ .action, Word.Eqv (a.lookup r) (b.lookup r)) :
    (run graph a).Eqv (run graph b) := by
  apply eval_replace
  intro k r
  cases k with
  | action => exact agree r
  | history | response => trivial

theorem eval_exact (graph : Program (ActionProgram.Op high t) Γ .action)
    (words : Env (Value Word) Γ) (specs : Env (Value Input) Γ)
    (agree : ∀ {k} (r : Ref Γ k),
      related (fun w input => w.Eqv (encode input)) k (words.lookup r) (specs.lookup r)) :
    (run graph words).Eqv (encode (expand graph specs)) := by
  refine simulate (fun (w : Word) input => w.Eqv (encode input))
    (fun bit n => encode [⟨bit,n⟩]) Word.append (fun bit n => [⟨bit,n⟩]) List.append
    (fun _ _ => ⟨rfl,fun _ _ _ => rfl⟩) ?_ graph words specs agree
  intro a b x y h k
  refine ⟨?_,?_⟩
  · rw [Word.append_width,h.1,k.1]
    exact (span_append x y).symm
  · intro rule v q late code
    rw [Word.apply_append,h.2 q late,k.2 q late,apply_encode,apply_encode,
      apply_encode]
    exact (q.advance_append late code x y).symm

/-- The source rule and age occur only in the syntax's type. The result
    may serve arbitrarily many target programs chosen after evaluation. -/
def evaluate (graph : Program (ActionProgram.Op high t) [] .action) : Word :=
  run graph .nil

theorem eval_closed (graph : Program (ActionProgram.Op high t) [] .action) :
    (evaluate graph).Eqv (encode (expand graph .nil)) :=
  eval_exact graph .nil .nil (fun r => nomatch r)

/-- This action projection agrees with the existing physical interpreter
    for every choice of its history witnesses and observation function. -/
theorem expand_physical (graph : Program (ActionProgram.Op high t) [] .action)
    (witness : CompactCode high t → Int → Bool) (observe : Int → (Int → Bool) → Response) :
    expand graph .nil = graph.eval (physical witness observe) .nil := by
  let same : ∀ k, Value Input k → Physical Response k → Prop
    | .action,left,right => left = right
    | .history,_,_ | .response,_,_ => True
  refine graph.eval_related same reference (physical witness observe) ?_ .nil .nil (fun r => nomatch r)
  intro ks k op args specs matching
  cases op with
  | block => cases args; cases specs; rfl
  | concat =>
    obtain _ | ⟨a,_ | ⟨b,tail⟩⟩ := args
    cases tail
    obtain _ | ⟨x,_ | ⟨y,tail⟩⟩ := specs
    cases tail
    have left : a = x := matching.1
    have right : b = y := matching.2.1
    change a ++ b = x ++ y
    rw [left,right]
  | initial | apply | read => trivial

theorem eval_width (graph : Program (ActionProgram.Op high t) [] .action) :
    (evaluate graph).width = FrontStream.span (expand graph .nil) :=
  (eval_closed graph).1

theorem eval_apply (graph : Program (ActionProgram.Op high t) [] .action)
    (q : BlockProgram rule v) (late : 60 ≤ v) (code : CompactCode rule v) :
    (evaluate graph).apply q late code = q.advance late code (expand graph .nil) :=
  ((eval_closed graph).2 q late code).trans (apply_encode q late _ code)

theorem eval_read (graph : Program (ActionProgram.Op high t) [] .action)
    (q : BlockProgram rule v) (late : 60 ≤ v) (past future : Int → Bool) (offset : Nat) :
    (evaluate graph).decode q late past future offset =
      read rule v (expand graph .nil) past future offset := by
  rw [Word.decode,eval_apply,q.advance_encode,q.catalog.exact late]
  rfl

theorem eval_window (graph : Program (ActionProgram.Op high t) [] .action)
    (q : BlockProgram rule v) (late : 60 ≤ v) (row past : Int → Bool) (edge : Int)
    (initial : ∀ x, x < 0 → past x = row (edge+x))
    (covers : FrontStream.Covers row edge (expand graph .nil)) (n : Nat) :
    let cut := edge + ((evaluate graph).width : Int)
    (evaluate graph).window q late (q.catalog.encode past) (samples row cut n) =
      samples (fun x => Obs rule v x row) (cut-v) n :=
  (evaluate graph).window_exact q late row past edge _ (eval_closed graph) initial covers n

private theorem expand_double (high : Bool) (t e : Nat) (input : Input) (env : Env (Value Input) Γ) :
    expand (ActionProgram.double high t e) (.cons (s := .action) input env) = repeated e input := by
  induction e generalizing Γ input with
  | zero => rfl
  | succ e ih => exact ih (input++input) (.cons (s := .action) input env)

theorem eval_double (e : Nat) (graph : Program (ActionProgram.Op high t) [] .action) :
    (evaluate (graph.bind (ActionProgram.double high t e))).Eqv
      (encode (repeated e (expand graph .nil))) := by
  have spec : expand (graph.bind (ActionProgram.double high t e)) .nil =
      repeated e (expand graph .nil) := by
    unfold expand
    rw [Program.eval_bind]
    exact expand_double high t e (expand graph .nil) .nil
  rw [← spec]
  exact eval_closed _

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Graph
