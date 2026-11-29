import CVLab.BoundaryBehavior

namespace CVLab

universe u v w x y z r

namespace BoundaryMachine

variable {State : Type u} {Input : Type v} {Output : Type w}

theorem run_append (machine : BoundaryMachine State Input Output) (state : State)
    (first rest : List Input) : machine.run state (first ++ rest) = machine.run (machine.run state first) rest := by
  induction first generalizing state with
  | nil => rfl
  | cons command first ih => exact ih (machine.advance command state)

theorem Encoding.run_preserved {Summary : Type x} {machine : BoundaryMachine State Input Output}
    {other : BoundaryMachine Summary Input Output} (encoding : machine.Encoding other)
    (state : State) (commands : List Input) :
    other.run (encoding.encode state) commands = encoding.encode (machine.run state commands) := by
  induction commands generalizing state with
  | nil => rfl
  | cons command rest ih =>
    simp only [run, encoding.advance_preserved, ih]

end BoundaryMachine

/-- A causal environment sees the current slot signal before choosing its input for this step. -/
structure BoundaryContext (Env : Type x) (Command : Type y) (Input : Type v) (Output : Type w) where
  respond : Env → Command → Output → Input × Env

namespace BoundaryContext

variable {Env : Type x} {Command : Type y} {Input : Type v} {Output : Type w}
variable {Left : Type u} {Right : Type z}
variable (context : BoundaryContext Env Command Input Output)

def plug (machine : BoundaryMachine Left Input Output) :
    BoundaryMachine (Left × Env) Command Output where
  emit state := machine.emit state.1
  advance command state :=
    let next := context.respond state.2 command (machine.emit state.1)
    (machine.advance next.1 state.1, next.2)

def replay (machine : BoundaryMachine Left Input Output) (state : Left × Env) : List Command → List Input
  | [] => []
  | command :: rest => (context.respond state.2 command (machine.emit state.1)).1 ::
      replay machine ((context.plug machine).advance command state) rest

theorem replay_append (machine : BoundaryMachine Left Input Output) (state : Left × Env)
    (first rest : List Command) :
    context.replay machine state (first ++ rest) = context.replay machine state first ++
      context.replay machine ((context.plug machine).run state first) rest := by
  induction first generalizing state with
  | nil => rfl
  | cons command first ih =>
    simp only [List.cons_append, replay, BoundaryMachine.run, ih]

theorem replay_take (machine : BoundaryMachine Left Input Output) (state : Left × Env)
    (commands : List Command) (length : Nat) :
    (context.replay machine state commands).take length =
      context.replay machine state (commands.take length) := by
  induction commands generalizing state length with
  | nil => simp [replay]
  | cons command rest ih =>
    cases length with
    | zero => rfl
    | succ length => simp only [List.take_succ_cons, replay, ih]

theorem plug_run_fst (machine : BoundaryMachine Left Input Output) (state : Left × Env)
    (commands : List Command) :
    ((context.plug machine).run state commands).1 = machine.run state.1 (context.replay machine state commands) := by
  induction commands generalizing state with
  | nil => rfl
  | cons command rest ih => exact ih ((context.plug machine).advance command state)

def Agrees (left : BoundaryMachine Left Input Output) (right : BoundaryMachine Right Input Output)
    (a : Left) (b : Right) (env : Env) : Prop :=
  ∀ commands, (context.plug left).emit ((context.plug left).run (a, env) commands) =
    (context.plug right).emit ((context.plug right).run (b, env) commands)

/-- Only input words induced by the reference slot are needed for a complete replacement test. -/
def PassesReplay (left : BoundaryMachine Left Input Output) (right : BoundaryMachine Right Input Output)
    (a : Left) (b : Right) (env : Env) : Prop :=
  ∀ commands,
    let inputs := context.replay left (a, env) commands
    left.emit (left.run a inputs) = right.emit (right.run b inputs)

private theorem replay_matches_of_agrees (left : BoundaryMachine Left Input Output)
    (right : BoundaryMachine Right Input Output) (a : Left) (b : Right) (env : Env)
    (same : context.Agrees left right a b env) (commands : List Command) :
    context.replay left (a, env) commands = context.replay right (b, env) commands ∧
      ((context.plug left).run (a, env) commands).2 = ((context.plug right).run (b, env) commands).2 := by
  induction commands generalizing a b env with
  | nil => exact ⟨rfl, rfl⟩
  | cons command rest ih =>
    have now : left.emit a = right.emit b := same []
    let move := context.respond env command (left.emit a)
    have rightMove : context.respond env command (right.emit b) = move := congrArg (context.respond env command) now.symm
    have next : context.Agrees left right (left.advance move.1 a) (right.advance move.1 b) move.2 := by
      intro commands
      have later := same (command :: commands)
      change (context.plug left).emit ((context.plug left).run (left.advance move.1 a, move.2) commands) =
        (context.plug right).emit ((context.plug right).run
          (right.advance (context.respond env command (right.emit b)).1 b,
            (context.respond env command (right.emit b)).2) commands) at later
      rwa [rightMove] at later
    have tail := ih _ _ _ next
    simpa only [replay, BoundaryMachine.run, plug, rightMove, move] using
      And.intro (congrArg (move.1 :: ·) tail.1) tail.2

theorem agrees_iff_replay (left : BoundaryMachine Left Input Output) (right : BoundaryMachine Right Input Output)
    (a : Left) (b : Right) (env : Env) :
    context.Agrees left right a b env ↔ context.PassesReplay left right a b env := by
  constructor
  · intro agrees commands
    have observed := agrees commands
    change left.emit ((context.plug left).run (a, env) commands).1 =
      right.emit ((context.plug right).run (b, env) commands).1 at observed
    rw [context.plug_run_fst, context.plug_run_fst,
      ← (context.replay_matches_of_agrees left right a b env agrees commands).1] at observed
    exact observed
  · intro checks commands
    induction commands generalizing a b env with
    | nil => exact checks []
    | cons command rest ih =>
      have now : left.emit a = right.emit b := checks []
      let move := context.respond env command (left.emit a)
      have rightMove : context.respond env command (right.emit b) = move :=
        congrArg (context.respond env command) now.symm
      have next : context.PassesReplay left right (left.advance move.1 a) (right.advance move.1 b) move.2 :=
        fun commands => checks (command :: commands)
      change (context.plug left).emit ((context.plug left).run (left.advance move.1 a, move.2) rest) =
        (context.plug right).emit ((context.plug right).run
          (right.advance (context.respond env command (right.emit b)).1 b,
            (context.respond env command (right.emit b)).2) rest)
      rw [rightMove]
      exact ih _ _ _ next

theorem environment_run_eq (left : BoundaryMachine Left Input Output) (right : BoundaryMachine Right Input Output)
    (a : Left) (b : Right) (env : Env) (same : context.Agrees left right a b env) (commands : List Command) :
    ((context.plug left).run (a, env) commands).2 = ((context.plug right).run (b, env) commands).2 :=
  (context.replay_matches_of_agrees left right a b env same commands).2

/-- A partner emits the input and advances from the current slot output at the same time. -/
def ofPartner (partner : BoundaryMachine Env Output Input) : BoundaryContext Env Unit Input Output where
  respond env _ output := (partner.emit env, partner.advance output env)

def direct : BoundaryContext Unit Input Input Output where
  respond _ command _ := (command, ())

theorem direct_replay (machine : BoundaryMachine Left Input Output) (state : Left × Unit)
    (inputs : List Input) : (direct (Output := Output)).replay machine state inputs = inputs := by
  induction inputs generalizing state with
  | nil => rfl
  | cons input rest ih =>
    exact congrArg (input :: ·) (ih ((direct.plug machine).advance input state))

theorem open_equivalence_iff_contexts (machine : BoundaryMachine Left Input Output) (a b : Left) :
    machine.Equivalent a b ↔
      ∀ (environment : BoundaryContext Unit Input Input Output), environment.Agrees machine machine a b () := by
  constructor
  · intro same environment
    exact (environment.agrees_iff_replay machine machine a b ()).mpr
      (fun commands => same (environment.replay machine (a, ()) commands))
  · intro same inputs
    have replay := (direct.agrees_iff_replay machine machine a b ()).mp (same direct) inputs
    simpa only [direct_replay] using replay

variable {World : Type r} {External : Type z}

def compose (outer : BoundaryContext World External Command Output) :
    BoundaryContext (Env × World) External Input Output where
  respond state command output :=
    let (localCommand, world) := outer.respond state.2 command output
    let (input, env) := context.respond state.1 localCommand output
    (input, (env, world))

/-- The two state associations give the same nested interaction. -/
def composeEncoding (machine : BoundaryMachine Left Input Output)
    (outer : BoundaryContext World External Command Output) :
    (outer.plug (context.plug machine)).Encoding ((context.compose outer).plug machine) where
  encode state := (state.1.1, (state.1.2, state.2))
  emit_preserved _ := rfl
  advance_preserved _ _ := rfl

theorem compose_run_output (outer : BoundaryContext World External Command Output)
    (machine : BoundaryMachine Left Input Output) (state : (Left × Env) × World)
    (commands : List External) :
    ((context.compose outer).plug machine).emit
      (((context.compose outer).plug machine).run ((context.composeEncoding machine outer).encode state) commands) =
    (outer.plug (context.plug machine)).emit ((outer.plug (context.plug machine)).run state commands) := by
  rw [(context.composeEncoding machine outer).run_preserved, (context.composeEncoding machine outer).emit_preserved]

theorem agrees_compose_iff (outer : BoundaryContext World External Command Output)
    (left : BoundaryMachine Left Input Output) (right : BoundaryMachine Right Input Output)
    (a : Left) (b : Right) (env : Env) (world : World) :
    (context.compose outer).Agrees left right a b (env, world) ↔
      outer.Agrees (context.plug left) (context.plug right) (a, env) (b, env) world := by
  unfold Agrees
  constructor <;> intro agrees commands
  · rw [← context.compose_run_output outer left ((a, env), world),
      ← context.compose_run_output outer right ((b, env), world)]
    exact agrees commands
  · change ((context.compose outer).plug left).emit (((context.compose outer).plug left).run
        ((context.composeEncoding left outer).encode ((a, env), world)) commands) =
      ((context.compose outer).plug right).emit (((context.compose outer).plug right).run
        ((context.composeEncoding right outer).encode ((b, env), world)) commands)
    rw [context.compose_run_output, context.compose_run_output]
    exact agrees commands

/-- Agreement on the inner interface is preserved when an outer environment uses that interface. -/
theorem agrees_compose_of_agrees (outer : BoundaryContext World External Command Output)
    (left : BoundaryMachine Left Input Output) (right : BoundaryMachine Right Input Output)
    (a : Left) (b : Right) (env : Env) (world : World)
    (same : context.Agrees left right a b env) :
    (context.compose outer).Agrees left right a b (env, world) := by
  apply (context.agrees_compose_iff outer left right a b env world).mpr
  apply (outer.agrees_iff_replay (context.plug left) (context.plug right) (a, env) (b, env) world).mpr
  intro commands
  exact same (outer.replay (context.plug left) ((a, env), world) commands)

end BoundaryContext

end CVLab
