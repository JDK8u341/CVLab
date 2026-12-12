import CVLab.FrontSixthAgeEntry

namespace CVLab.FrontSixth.History.ActionRank.AgeTransfer.Universal.Entry

open SharedProgram
open FrontFifth.History (advancePast)
open FrontFifth.History.OrdinalActionProgram (Kind Physical)

variable {p : BlockProgram high t} {q : BlockProgram rule u}
  {early : 60 ≤ t} {late : 60 ≤ u}
  (before : Directory p early) (after : Directory q late)

/-- Only action nodes carry the extra information. Initial histories and
    all observations use the target rule and age directly. -/
abbrev Value : Kind → Type
  | .action => Entry before after
  | .history => CompactCode rule u
  | .response => Response

def interpret (later : t ≤ u) :
    Interpreter (ActionProgram.Op rule u) (Value before after)
  | _,_,.block bit length,.nil => encode before after [⟨bit,length⟩]
  | _,_,.concat,.cons a (.cons b .nil) => append later a b
  | _,_,.initial code,.nil => code
  | _,_,.apply,.cons action (.cons code .nil) => (after.get (target action)).run code
  | _,_,.read future offset,.cons code .nil => q.catalog.decode late code future offset

def related : ∀ kind, Value before after kind → Physical Response kind → Prop
  | .action,entry,input => entry = encode before after input
  | .history,code,past => q.catalog.encode past = code
  | .response,result,expected => result = expected

variable (later : t ≤ u)

private theorem primitive (op : ActionProgram.Op rule u inputs kind)
    (values : Args (Value before after) inputs) (specs : Args (Physical Response) inputs)
    (agree : Args.Related (related before after) values specs) :
    related before after kind (interpret before after later op values) (Directory.reference q op specs) := by
  cases op with
  | block => cases values; cases specs; rfl
  | initial code => cases values; cases specs; exact q.encode_witness late code
  | concat =>
    obtain _ | ⟨a,_ | ⟨b,tail⟩⟩ := values
    cases tail
    obtain _ | ⟨left,_ | ⟨right,tail⟩⟩ := specs
    cases tail
    have first : a = encode before after left := agree.1
    have second : b = encode before after right := agree.2.1
    change append later a b = encode before after (left ++ right)
    rw [first,second,append_encode]
  | apply =>
    obtain _ | ⟨a,_ | ⟨code,tail⟩⟩ := values
    cases tail
    obtain _ | ⟨input,_ | ⟨past,tail⟩⟩ := specs
    cases tail
    have action : a = encode before after input := agree.1
    have start : q.catalog.encode past = code := agree.2.1
    change q.catalog.encode (advancePast past input) = (after.get (target a)).run code
    rw [action,target_encode before after later,← start,after.encode_exact,q.advance_encode]
  | read future offset =>
    obtain _ | ⟨code,tail⟩ := values
    cases tail
    obtain _ | ⟨past,tail⟩ := specs
    cases tail
    have start : q.catalog.encode past = code := agree.1
    change q.catalog.decode late code future offset =
      Obs rule u ((offset : Int)-u) (FrontPair.join past future)
    rw [← start,q.catalog.exact late]

/-- A repeated reference selects the same entry and the same physical
    input at every use, even in an open graph. -/
theorem eval_exact (graph : Program (ActionProgram.Op rule u) Γ kind)
    (values : Env (Value before after) Γ) (specs : Env (Physical Response) Γ)
    (agree : ∀ {k} (ref : Ref Γ k), related before after k (values.lookup ref) (specs.lookup ref)) :
    related before after kind (graph.eval (interpret before after later) values)
      (graph.eval (Directory.reference q) specs) :=
  graph.eval_related (related before after) _ _ (primitive before after later) values specs agree

theorem eval_closed (graph : Program (ActionProgram.Op rule u) [] .response) :
    graph.eval (interpret before after later) .nil = graph.eval (Directory.reference q) .nil :=
  eval_exact before after later graph .nil .nil (fun ref => nomatch ref)

theorem eval_closed_action (graph : Program (ActionProgram.Op rule u) [] .action) :
    graph.eval (interpret before after later) .nil =
      encode before after (graph.eval (Directory.reference q) .nil) :=
  eval_exact before after later graph .nil .nil (fun ref => nomatch ref)

/-- A shared subgraph may be evaluated with supplements and projected to
    its target rank at the point of use. -/
theorem eval_closed_target (graph : Program (ActionProgram.Op rule u) [] .action) :
    target (show Value before after .action from graph.eval (interpret before after later) .nil) =
      graph.eval after.interpret .nil := by
  rw [eval_closed_action,target_encode before after later,after.eval_closed_action]

/-- Each level adds one node with two edges to the previous entry. The
    expanded repeated block list occurs only in the specification. -/
theorem double (e : Nat) (input : Input) (env : Env (Value before after) Γ) :
    (ActionProgram.double rule u e).eval (interpret before after later)
      (.cons (s := .action) (encode before after input) env) =
        encode before after (FrontFifth.History.Segment.repeated e input) := by
  induction e generalizing Γ input with
  | zero => rfl
  | succ e ih =>
    let a := encode before after input
    change (ActionProgram.double rule u e).eval (interpret before after later)
      (.cons (s := .action) (append later a a) (.cons (s := .action) a env)) =
        encode before after (FrontFifth.History.Segment.repeated e (input ++ input))
    unfold a
    rw [append_encode]
    exact ih _ _


private theorem copies_double (input : Input) (n : Nat) :
    copies (input ++ input) n = copies input (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,ih,Nat.mul_succ,Nat.add_comm,copies_add]
    simp [copies]

private theorem repeated_copies (input : Input) (e : Nat) :
    FrontFifth.History.Segment.repeated e input = copies input (2^e) := by
  induction e generalizing input with
  | zero => simp [FrontFifth.History.Segment.repeated,copies]
  | succ e ih =>
    rw [FrontFifth.History.Segment.repeated,ih,copies_double,Nat.pow_succ,Nat.mul_comm]

/-- Even the length and the supplement match when the doubling chain
    is replaced by its bounded power. The context may use the result
    at several later nodes. -/
theorem doubleFast_eval (e : Nat) (a : Entry before after) (env : Env (Value before after) Γ) :
    (ActionProgram.double rule u e).eval (interpret before after later)
      (.cons (s := .action) a env) = doubleFast later a e := by
  obtain ⟨input,rfl⟩ := a.represented
  rw [double,doubleFast_exact,power_encode,repeated_copies]

end CVLab.FrontSixth.History.ActionRank.AgeTransfer.Universal.Entry
