import CVLab.FrontSixthActionCodec
import CVLab.FrontSixthActionProgram

namespace CVLab.FrontSixth.History.ActionRank.Directory

open SharedProgram
open FrontFifth.History (advancePast)
open FrontFifth.History.OrdinalActionProgram (Kind Physical physical)
open FrontFifth.History.Segment (repeated)

variable {program : BlockProgram high t} {late : 60 ≤ t}

/-- Every live action in the evaluation environment occupies one rank.
    The directory and the input references are shared by the graph. -/
abbrev Value (_dir : Directory program late) : Kind → Type
  | .action => Fin (count program late)
  | .history => CompactCode high t
  | .response => Response

def interpret (dir : Directory program late) :
    Interpreter (ActionProgram.Op high t) dir.Value
  | _,_,.block bit length,.nil => dir.encode [⟨bit,length⟩]
  | _,_,.concat,.cons a (.cons b .nil) => dir.compose a b
  | _,_,.initial code,.nil => code
  | _,_,.apply,.cons label (.cons code .nil) => (dir.get label).run code
  | _,_,.read future offset,.cons code .nil => program.catalog.decode late code future offset

abbrev reference (program : BlockProgram high t) :
    Interpreter (ActionProgram.Op high t) (Physical Response) :=
  physical (fun code => (program.witness code).representative t) (Obs high t)

def related (dir : Directory program late) :
    ∀ kind, dir.Value kind → Physical Response kind → Prop
  | .action,label,input => dir.encode input = label
  | .history,code,past => program.catalog.encode past = code
  | .response,result,expected => result = expected

private theorem primitive (dir : Directory program late)
    (op : ActionProgram.Op high t inputs kind)
    (values : Args dir.Value inputs) (specs : Args (Physical Response) inputs)
    (agree : Args.Related dir.related values specs) :
    dir.related kind (dir.interpret op values) (reference program op specs) := by
  cases op with
  | block bit length =>
    cases values
    cases specs
    rfl
  | initial code =>
    cases values
    cases specs
    exact program.encode_witness late code
  | concat =>
    obtain _ | ⟨a,_ | ⟨b,tail⟩⟩ := values
    cases tail
    obtain _ | ⟨left,_ | ⟨right,tail⟩⟩ := specs
    cases tail
    have first : dir.encode left = a := agree.1
    have second : dir.encode right = b := agree.2.1
    change dir.encode (left ++ right) = dir.compose a b
    rw [dir.encode_append,first,second]
  | apply =>
    obtain _ | ⟨label,_ | ⟨code,tail⟩⟩ := values
    cases tail
    obtain _ | ⟨input,_ | ⟨past,tail⟩⟩ := specs
    cases tail
    have action : dir.encode input = label := agree.1
    have start : program.catalog.encode past = code := agree.2.1
    change program.catalog.encode (advancePast past input) = (dir.get label).run code
    rw [← action,← start,dir.encode_exact,program.advance_encode]
  | read future offset =>
    obtain _ | ⟨code,tail⟩ := values
    cases tail
    obtain _ | ⟨past,tail⟩ := specs
    cases tail
    have start : program.catalog.encode past = code := agree.1
    change program.catalog.decode late code future offset =
      Obs high t ((offset : Int)-t) (FrontPair.join past future)
    rw [← start,program.catalog.exact late]

/-- Every reference, including any duplicated operand, uses the same
    input in the ranked evaluator and in the physical interpretation. -/
theorem eval_exact (dir : Directory program late)
    (graph : Program (ActionProgram.Op high t) Γ kind)
    (values : Env dir.Value Γ) (specs : Env (Physical Response) Γ)
    (agree : ∀ {k} (ref : Ref Γ k), dir.related k (values.lookup ref) (specs.lookup ref)) :
    dir.related kind (graph.eval dir.interpret values) (graph.eval (reference program) specs) :=
  graph.eval_related dir.related dir.interpret (reference program) dir.primitive values specs agree

theorem eval_closed (dir : Directory program late)
    (graph : Program (ActionProgram.Op high t) [] .response) :
    graph.eval dir.interpret .nil = graph.eval (reference program) .nil :=
  dir.eval_exact graph .nil .nil (fun ref => nomatch ref)

theorem eval_closed_action (dir : Directory program late)
    (graph : Program (ActionProgram.Op high t) [] .action) :
    graph.eval dir.interpret .nil = dir.encode (graph.eval (reference program) .nil) :=
  Eq.symm (dir.eval_exact graph .nil .nil (fun ref => nomatch ref))

theorem eval_closed_canonical (dir : Directory program late)
    (graph : Program (ActionProgram.Op high t) [] .response) :
    graph.eval dir.interpret .nil =
      graph.eval (FrontFifth.History.OrdinalActionProgram.interpret (ActionProgram.reader program late)) .nil :=
  (dir.eval_closed graph).trans (ActionProgram.eval_closed program late graph).symm

/-- Each doubling uses a single concat node with two references to the
    same rank. Only the specification expands the repeated block list. -/
theorem double (dir : Directory program late) (e : Nat) (input : Input) (env : Env dir.Value Γ) :
    (ActionProgram.double high t e).eval dir.interpret (.cons (s := .action) (dir.encode input) env) =
      dir.encode (repeated e input) := by
  induction e generalizing Γ input with
  | zero => rfl
  | succ e ih =>
    change (ActionProgram.double high t e).eval dir.interpret
        (.cons (s := .action) (dir.compose (dir.encode input) (dir.encode input))
          (.cons (s := .action) (dir.encode input) env)) = dir.encode (repeated e (input ++ input))
    rw [← dir.encode_append]
    exact ih _ _

end CVLab.FrontSixth.History.ActionRank.Directory
