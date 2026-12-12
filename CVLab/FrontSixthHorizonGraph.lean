import CVLab.FrontSixthHorizonEntry

namespace CVLab.FrontSixth.History.ActionRank.Horizon.Graph

open SharedProgram
open FrontFifth.History.OrdinalActionProgram (Kind Physical double_physical)
open FrontFifth.History.Segment (repeated)

variable {p : BlockProgram high t} {early : 60 ≤ t}
  {q : BlockProgram rule v} {late : 60 ≤ v}
  (before : Directory p early)

/-- Project an existing graph onto its action computation. No instruction
    producing an action consumes a history or a response. These two sorts
    therefore carry no data here, and only action results are exported. -/
abbrev Value (u : Nat) : Kind → Type
  | .action => Entry before u
  | .history | .response => Unit

def interpret (later : t ≤ u) : Interpreter (ActionProgram.Op high t) (Value before u)
  | _,_,.block bit length,.nil => Entry.encode before u [⟨bit,length⟩]
  | _,_,.concat,.cons a (.cons b .nil) => Entry.append later a b
  | _,_,.initial _,_ => ()
  | _,_,.apply,_ => ()
  | _,_,.read _ _,_ => ()

def related (u : Nat) : ∀ k, Value before u k → Physical Response k → Prop
  | .action,entry,input => Entry.Eqv entry (Entry.encode before u input)
  | .history,_,_ | .response,_,_ => True

variable (later : t ≤ u)

private theorem primitive (op : ActionProgram.Op high t inputs kind)
    (values : Args (Value before u) inputs) (specs : Args (Physical Response) inputs)
    (agree : Args.Related (related before u) values specs) :
    related before u kind (interpret before later op values) (Directory.reference p op specs) := by
  cases op with
  | block => cases values; cases specs; exact Entry.Eqv.refl _
  | concat =>
    obtain _ | ⟨a,_ | ⟨b,tail⟩⟩ := values
    cases tail
    obtain _ | ⟨x,_ | ⟨y,tail⟩⟩ := specs
    cases tail
    exact (Entry.Eqv.append later agree.1 agree.2.1).trans (Entry.append_encode before later x y)
  | initial | apply | read => trivial

/-- Repeated references in both evaluations select the same input slot.
    The hypothesis allows an equivalent replacement at any such slot. -/
theorem eval_exact (graph : Program (ActionProgram.Op high t) Γ .action)
    (values : Env (Value before u) Γ) (specs : Env (Physical Response) Γ)
    (agree : ∀ {k} (r : Ref Γ k), related before u k (values.lookup r) (specs.lookup r)) :
    Entry.Eqv (graph.eval (Value := Value before u) (s := .action) (interpret before later) values)
      (Entry.encode before u (graph.eval (Directory.reference p) specs)) :=
  graph.eval_related (related before u) _ _ (primitive before later) values specs agree

/-- Materialize once, before selecting any target rule or age. -/
def evaluate (graph : Program (ActionProgram.Op high t) [] .action) : Entry before u :=
  graph.eval (Value := Value before u) (s := .action) (interpret before later) .nil

theorem eval_closed (graph : Program (ActionProgram.Op high t) [] .action) :
    Entry.Eqv (evaluate before later graph)
      (Entry.encode before u (graph.eval (Directory.reference p) .nil)) :=
  eval_exact before later graph .nil .nil (fun r => nomatch r)

theorem eval_width (graph : Program (ActionProgram.Op high t) [] .action) :
    (evaluate before later graph).width = FrontStream.span (graph.eval (Directory.reference p) .nil) :=
  (eval_closed before later graph).1

theorem eval_target (after : Directory q late) (lo : t ≤ v) (hi : v ≤ u)
    (graph : Program (ActionProgram.Op high t) [] .action) :
    (evaluate before later graph).target after =
      after.encode (graph.eval (Directory.reference p) .nil) :=
  ((eval_closed before later graph).2 after lo hi).trans (Entry.target_encode before after lo hi _)

theorem eval_read (after : Directory q late) (lo : t ≤ v) (hi : v ≤ u)
    (graph : Program (ActionProgram.Op high t) [] .action)
    (past future : Int → Bool) (offset : Nat) :
    after.decode ((evaluate before later graph).target after) past future offset =
      read rule v (graph.eval (Directory.reference p) .nil) past future offset := by
  rw [eval_target before later after lo hi]
  exact after.correct _ past future offset

/-- The shared doubling graph retains its usual size of e instructions
    and 2e edges. Only the reference semantics expands the list. -/
theorem eval_double (e : Nat) (graph : Program (ActionProgram.Op high t) [] .action) :
    Entry.Eqv (evaluate before later (graph.bind (ActionProgram.double high t e)))
      (Entry.encode before u (repeated e (graph.eval (Directory.reference p) .nil))) := by
  have result := eval_closed before later (graph.bind (ActionProgram.double high t e))
  rw [Program.eval_bind] at result
  simpa only [Directory.reference,ActionProgram.double,double_physical] using result

end CVLab.FrontSixth.History.ActionRank.Horizon.Graph
