import CVLab.FrontFifthActionNormal
import CVLab.SharedProgramSimulation

namespace CVLab.FrontFifth.History.ActionProgram

open SharedProgram ActionNormal

inductive Kind
  | action
  | history
  | response

def Value (high : Bool) (t : Nat) (late : 28 ≤ t) : Kind → Type
  | .action => Certified high t late
  | .history => CompactCode high t
  | .response => Response

abbrev Physical : Kind → Type
  | .action => List FrontStream.Block
  | .history => Int → Bool
  | .response => Response

inductive Op (high : Bool) (t : Nat) : List Kind → Kind → Type
  | block (value : Bool) (length : Nat) : Op high t [] .action
  | concat : Op high t [.action,.action] .action
  | initial (code : CompactCode high t) : Op high t [] .history
  | apply : Op high t [.action,.history] .history
  | read (future : Int → Bool) (offset : Nat) : Op high t [.history] .response

def interpret (program : BlockProgram high t) (late : 28 ≤ t) :
    Interpreter (Op high t) (Value high t late)
  | _,_,.block bit length,.nil => Certified.ofSummary program late (Segment.compile [⟨bit,length⟩])
  | _,_,.concat,.cons a (.cons b .nil) => a.thenDo b
  | _,_,.initial code,.nil => code
  | _,_,.apply,.cons action (.cons code .nil) => action.key.run code
  | _,_,.read future offset,.cons code .nil => program.catalog.decode code future offset

def physical (program : BlockProgram high t) : Interpreter (Op high t) Physical
  | _,_,.block bit length,.nil => [⟨bit,length⟩]
  | _,_,.concat,.cons a (.cons b .nil) => a++b
  | _,_,.initial code,.nil => (program.witness code).representative t
  | _,_,.apply,.cons blocks (.cons past .nil) => advancePast past blocks
  | _,_,.read future offset,.cons past .nil => Obs high t ((offset : Int)-t) (FrontPair.join past future)

def related (program : BlockProgram high t) (late : 28 ≤ t) :
    ∀ kind, Value high t late kind → Physical kind → Prop
  | .action,action,blocks => ∀ code, action.key.run code = program.advance late code blocks
  | .history,code,past => program.catalog.encode past = code
  | .response,response,expected => response = expected

private theorem primitive (program : BlockProgram high t) (late : 28 ≤ t)
    (op : Op high t inputs kind) (values : Args (Value high t late) inputs) (specs : Args Physical inputs)
    (agree : Args.Related (related program late) values specs) :
    related program late kind (interpret program late op values) (physical program op specs) := by
  cases op with
  | block bit length =>
    cases values
    cases specs
    intro code
    simp only [interpret,physical,Certified.ofSummary,compileSummary_exact,Segment.applyTo_compile]
  | initial code =>
    cases values
    cases specs
    exact program.encode_witness late code
  | concat =>
    cases values with
    | cons a av =>
      cases av with
      | cons b bv =>
        cases bv
        cases specs with
        | cons aa aaTail =>
          cases aaTail with
          | cons bb bbTail =>
            cases bbTail
            intro code
            have ha := agree.1 code
            have hb := agree.2.1 (program.advance late code aa)
            change (a.thenDo b).key.run code = program.advance late code (aa++bb)
            rw [Certified.thenDo_exact,ha,hb,program.advance_append]
  | apply =>
    cases values with
    | cons action av =>
      cases av with
      | cons code cv =>
        cases cv
        cases specs with
        | cons blocks bs =>
          cases bs with
          | cons past ps =>
            cases ps
            have same := agree.1 code
            have start := agree.2.1
            change program.catalog.encode (advancePast past blocks) = action.key.run code
            rw [← program.advance_encode late,start,same]
  | read future offset =>
    cases values with
    | cons code asTail =>
      cases asTail
      cases specs with
      | cons past ps =>
        cases ps
        have eq := agree.1
        change program.catalog.decode code future offset =
          Obs high t ((offset : Int)-t) (FrontPair.join past future)
        rw [← eq]
        exact program.catalog.exact late past future offset

/-- A typed reference selects the same input in both evaluators, including
    when the same value supplies multiple operands. -/
theorem eval_exact (program : BlockProgram high t) (late : 28 ≤ t)
    (graph : Program (Op high t) Γ kind)
    (values : Env (Value high t late) Γ) (specs : Env Physical Γ)
    (agree : ∀ {k} (ref : Ref Γ k), related program late k (values.lookup ref) (specs.lookup ref)) :
    related program late kind (graph.eval (interpret program late) values) (graph.eval (physical program) specs) :=
  graph.eval_related (related program late) (interpret program late) (physical program) (primitive program late)
    values specs agree

theorem eval_closed (program : BlockProgram high t) (late : 28 ≤ t)
    (graph : Program (Op high t) [] .response) :
    graph.eval (interpret program late) .nil = graph.eval (physical program) .nil :=
  eval_exact program late graph .nil .nil (fun ref => nomatch ref)

/-- Double a bound action at each step. Both edges point to the same result. -/
def double (high : Bool) (t : Nat) : Nat → Program (Op high t) (.action :: Γ) .action
  | 0 => .ret .here
  | e+1 => .node .concat (.cons .here (.cons .here .nil)) (double high t e)

theorem double_nodes (high : Bool) (t e : Nat) :
    (double (Γ := Γ) high t e).nodes = e := by
  induction e generalizing Γ with
  | zero => rfl
  | succ e ih =>
    change (double (Γ := .action :: Γ) high t e).nodes+1 = e+1
    exact congrArg (·+1) ih

theorem double_edges (high : Bool) (t e : Nat) :
    (double (Γ := Γ) high t e).edges = 2*e := by
  induction e generalizing Γ with
  | zero => rfl
  | succ e ih =>
    change 2+(double (Γ := .action :: Γ) high t e).edges = 2*(e+1)
    rw [ih]
    omega

theorem double_physical (program : BlockProgram high t) (e : Nat)
    (input : List FrontStream.Block) (env : Env Physical Γ) :
    (double high t e).eval (physical program) (.cons (s := .action) input env) = Segment.repeated e input := by
  induction e generalizing Γ input with
  | zero => rfl
  | succ e ih =>
    change (double high t e).eval (physical program)
        (.cons (s := .action) (input++input) (.cons (s := .action) input env)) =
      Segment.repeated e (input++input)
    exact ih _ _

end CVLab.FrontFifth.History.ActionProgram
