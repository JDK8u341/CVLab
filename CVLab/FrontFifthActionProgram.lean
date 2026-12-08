import CVLab.FrontFifthActionNormal
import CVLab.SharedProgramSimulation

namespace CVLab.FrontFifth.History.OrdinalActionProgram

open SharedProgram OrdinalAction

inductive Kind
  | action
  | history
  | response

/-- Connect a canonical ordinal interpreter to its physical observation. -/
structure Reader (shortCount t : Nat) (answer : Type) where
  ordinal : OrdinalAdvance shortCount t
  decode : OrdinalCode shortCount t → (Int → Bool) → Nat → answer
  observe : Int → (Int → Bool) → answer
  exact : ∀ past future offset,
    decode (ordinal.machine.encode past) future offset =
      observe ((offset : Int)-t) (FrontPair.join past future)

abbrev Value (reader : Reader shortCount t answer) : Kind → Type
  | .action => Certified shortCount t reader.ordinal.late
  | .history => OrdinalCode shortCount t
  | .response => answer

abbrev Physical (answer : Type) : Kind → Type
  | .action => List FrontStream.Block
  | .history => Int → Bool
  | .response => answer

inductive Op (code : Type) : List Kind → Kind → Type
  | block (value : Bool) (length : Nat) : Op code [] .action
  | concat : Op code [.action,.action] .action
  | initial (initial : code) : Op code [] .history
  | apply : Op code [.action,.history] .history
  | read (future : Int → Bool) (offset : Nat) : Op code [.history] .response

def interpret (reader : Reader shortCount t answer) :
    Interpreter (Op (OrdinalCode shortCount t)) (Value reader)
  | _,_,.block bit length,.nil => Certified.ofSummary reader.ordinal (Segment.compile [⟨bit,length⟩])
  | _,_,.concat,.cons a (.cons b .nil) => a.thenDo b
  | _,_,.initial code,.nil => code
  | _,_,.apply,.cons action (.cons code .nil) => action.key.run code
  | _,_,.read future offset,.cons code .nil => reader.decode code future offset

def physical (witness : OrdinalCode shortCount t → Int → Bool)
    (observe : Int → (Int → Bool) → answer) : Interpreter (Op (OrdinalCode shortCount t)) (Physical answer)
  | _,_,.block bit length,.nil => [⟨bit,length⟩]
  | _,_,.concat,.cons a (.cons b .nil) => a++b
  | _,_,.initial code,.nil => witness code
  | _,_,.apply,.cons blocks (.cons past .nil) => advancePast past blocks
  | _,_,.read future offset,.cons past .nil => observe ((offset : Int)-t) (FrontPair.join past future)

def related (reader : Reader shortCount t answer) :
    ∀ kind, Value reader kind → Physical answer kind → Prop
  | .action,action,blocks => ∀ code, action.key.run code = reader.ordinal.machine.advance code blocks
  | .history,code,past => reader.ordinal.machine.encode past = code
  | .response,response,expected => response = expected

private theorem primitive (reader : Reader shortCount t answer)
    (op : Op (OrdinalCode shortCount t) inputs kind) (values : Args (Value reader) inputs) (specs : Args (Physical answer) inputs)
    (agree : Args.Related (related reader) values specs) :
    related reader kind (interpret reader op values) (physical reader.ordinal.machine.witness reader.observe op specs) := by
  cases op with
  | block bit length =>
    cases values
    cases specs
    intro code
    simp only [interpret,physical,Certified.ofSummary,compileSummary_exact,Segment.GuardedAdvance.applySummary_compile]
  | initial code =>
    cases values
    cases specs
    exact reader.ordinal.machine.roundtrip code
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
            have hb := agree.2.1 (reader.ordinal.machine.advance code aa)
            change (a.thenDo b).key.run code = reader.ordinal.machine.advance code (aa++bb)
            rw [Certified.thenDo_exact,ha,hb,reader.ordinal.machine.advance_append]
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
            change reader.ordinal.machine.encode (advancePast past blocks) = action.key.run code
            rw [← reader.ordinal.machine.advance_encode,start,same]
  | read future offset =>
    cases values with
    | cons code asTail =>
      cases asTail
      cases specs with
      | cons past ps =>
        cases ps
        have eq := agree.1
        change reader.decode code future offset =
          reader.observe ((offset : Int)-t) (FrontPair.join past future)
        rw [← eq]
        exact reader.exact past future offset

/-- A typed reference selects the same input in both evaluators, including
    when the same value supplies multiple operands. -/
theorem eval_exact (reader : Reader shortCount t answer)
    (graph : Program (Op (OrdinalCode shortCount t)) Γ kind)
    (values : Env (Value reader) Γ) (specs : Env (Physical answer) Γ)
    (agree : ∀ {k} (ref : Ref Γ k), related reader k (values.lookup ref) (specs.lookup ref)) :
    related reader kind (graph.eval (interpret reader) values) (graph.eval (physical reader.ordinal.machine.witness reader.observe) specs) :=
  graph.eval_related (related reader) (interpret reader) (physical reader.ordinal.machine.witness reader.observe) (primitive reader)
    values specs agree

theorem eval_closed (reader : Reader shortCount t answer)
    (graph : Program (Op (OrdinalCode shortCount t)) [] .response) :
    graph.eval (interpret reader) .nil = graph.eval (physical reader.ordinal.machine.witness reader.observe) .nil :=
  eval_exact reader graph .nil .nil (fun ref => nomatch ref)

/-- Double a bound action at each step. Both edges point to the same result. -/
def double (code : Type) : Nat → Program (Op code) (.action :: Γ) .action
  | 0 => .ret .here
  | e+1 => .node .concat (.cons .here (.cons .here .nil)) (double code e)

theorem double_nodes (code : Type) (e : Nat) :
    (double (Γ := Γ) code e).nodes = e := by
  induction e generalizing Γ with
  | zero => rfl
  | succ e ih =>
    change (double (Γ := .action :: Γ) code e).nodes+1 = e+1
    exact congrArg (·+1) ih

theorem double_edges (code : Type) (e : Nat) :
    (double (Γ := Γ) code e).edges = 2*e := by
  induction e generalizing Γ with
  | zero => rfl
  | succ e ih =>
    change 2+(double (Γ := .action :: Γ) code e).edges = 2*(e+1)
    rw [ih]
    omega

theorem double_physical (witness : OrdinalCode shortCount t → Int → Bool)
    (observe : Int → (Int → Bool) → answer) (e : Nat)
    (input : List FrontStream.Block) (env : Env (Physical answer) Γ) :
    (double (OrdinalCode shortCount t) e).eval (physical witness observe) (.cons (s := .action) input env) = Segment.repeated e input := by
  induction e generalizing Γ input with
  | zero => rfl
  | succ e ih =>
    change (double (OrdinalCode shortCount t) e).eval (physical witness observe)
        (.cons (s := .action) (input++input) (.cons (s := .action) input env)) =
      Segment.repeated e (input++input)
    exact ih _ _

/-- Retain the same canonical key when replacing a doubling subgraph by
    the repeated summary of its input. -/
theorem double_summary (reader : Reader shortCount t answer) (e : Nat) (summary : Segment.Summary)
    (env : Env (Value reader) Γ) :
    (double (OrdinalCode shortCount t) e).eval (interpret reader)
      (.cons (s := .action) (Certified.ofSummary reader.ordinal summary) env) =
      Certified.ofSummary reader.ordinal (Segment.repeatPowTwo e summary) := by
  induction e generalizing Γ summary with
  | zero => rfl
  | succ e ih =>
    let initial := Certified.ofSummary reader.ordinal summary
    change (double (OrdinalCode shortCount t) e).eval (interpret reader)
      (.cons (s := OrdinalActionProgram.Kind.action) (initial.thenDo initial)
        (.cons (s := OrdinalActionProgram.Kind.action) initial env)) = _
    rw [show initial.thenDo initial =
      Certified.ofSummary reader.ordinal (Segment.append 8 summary summary) from
        (Certified.ofSummary_append reader.ordinal summary summary).symm]
    rw [ih,Segment.repeatPowTwo]
    split
    · rename_i full
      rw [Segment.append_saturated _ _ full,Segment.repeatPowTwo_saturated _ _ full]
    · rfl

theorem double_summary_at_most_three (reader : Reader shortCount t answer) (e : Nat)
    (summary : Segment.Summary) (env : Env (Value reader) Γ) (mixed : 1 ≤ summary.deadCount) :
    (double (OrdinalCode shortCount t) e).eval (interpret reader)
      (.cons (s := .action) (Certified.ofSummary reader.ordinal summary) env) =
      Certified.ofSummary reader.ordinal (Segment.repeatPowTwo (min e 3) summary) := by
  rw [double_summary,Segment.repeatPowTwo_at_most_three _ mixed]

end CVLab.FrontFifth.History.OrdinalActionProgram

namespace CVLab.FrontFifth.History.ActionProgram

open SharedProgram

abbrev Kind := OrdinalActionProgram.Kind
abbrev Op (high : Bool) (t : Nat) := OrdinalActionProgram.Op (CompactCode high t)
abbrev Physical := OrdinalActionProgram.Physical Response

def reader (program : BlockProgram high t) (late : 28 ≤ t) :
    OrdinalActionProgram.Reader (6+correction high (phaseOf t)) t Response where
  ordinal := fiveOrdinal program late
  decode := program.catalog.decode
  observe := Obs high t
  exact := program.catalog.exact late

def Value (high : Bool) (t : Nat) (late : 28 ≤ t) : Kind → Type
  | .action => ActionNormal.Certified high t late
  | .history => CompactCode high t
  | .response => Response

def interpret (program : BlockProgram high t) (late : 28 ≤ t) :
    Interpreter (Op high t) (Value high t late) :=
  OrdinalActionProgram.interpret (reader program late)

def physical (program : BlockProgram high t) : Interpreter (Op high t) Physical :=
  OrdinalActionProgram.physical (fun code => (program.witness code).representative t) (Obs high t)

def related (program : BlockProgram high t) (late : 28 ≤ t) :
    ∀ kind, Value high t late kind → Physical kind → Prop :=
  OrdinalActionProgram.related (reader program late)

theorem eval_exact (program : BlockProgram high t) (late : 28 ≤ t)
    (graph : Program (Op high t) Γ kind)
    (values : Env (Value high t late) Γ) (specs : Env Physical Γ)
    (agree : ∀ {k} (ref : Ref Γ k), related program late k (values.lookup ref) (specs.lookup ref)) :
    related program late kind (graph.eval (interpret program late) values) (graph.eval (physical program) specs) :=
  OrdinalActionProgram.eval_exact (reader program late) graph values specs agree

theorem eval_closed (program : BlockProgram high t) (late : 28 ≤ t)
    (graph : Program (Op high t) [] .response) :
    graph.eval (interpret program late) .nil = graph.eval (physical program) .nil :=
  eval_exact program late graph .nil .nil (fun ref => nomatch ref)

abbrev double (high : Bool) (t : Nat) (e : Nat) : Program (Op high t) (.action :: Γ) .action :=
  OrdinalActionProgram.double (CompactCode high t) e

theorem double_nodes (high : Bool) (t e : Nat) :
    (double (Γ := Γ) high t e).nodes = e :=
  OrdinalActionProgram.double_nodes (CompactCode high t) e

theorem double_edges (high : Bool) (t e : Nat) :
    (double (Γ := Γ) high t e).edges = 2*e :=
  OrdinalActionProgram.double_edges (CompactCode high t) e

theorem double_physical (program : BlockProgram high t) (e : Nat)
    (input : List FrontStream.Block) (env : Env Physical Γ) :
    (double high t e).eval (physical program) (.cons (s := .action) input env) = Segment.repeated e input :=
  OrdinalActionProgram.double_physical (fun code => (program.witness code).representative t)
    (Obs high t) e input env

end CVLab.FrontFifth.History.ActionProgram
