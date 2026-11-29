import CVLab.ReplaySearch

namespace CVLab.BoundaryContext

universe u v w x y z r

variable {Env : Type x} {Summary : Type r} {Command : Type y} {Input : Type v} {Output : Type w}
variable (context : BoundaryContext Env Command Input Output)

/-- A state exposes its whole current response function on commands and slot outputs. -/
def asMachine : BoundaryMachine Env (Command × Output) ((Command × Output) → Input) where
  advance stimulus state := (context.respond state stimulus.1 stimulus.2).2
  emit state stimulus := (context.respond state stimulus.1 stimulus.2).1

def ofMachine (machine : BoundaryMachine Env (Command × Output) ((Command × Output) → Input)) :
    BoundaryContext Env Command Input Output where
  respond state command output := (machine.emit state (command, output), machine.advance (command, output) state)

def quotientContext : BoundaryContext context.asMachine.Behavior Command Input Output :=
  ofMachine context.asMachine.quotientMachine

def quotientContextEncoding : context.asMachine.Encoding context.quotientContext.asMachine :=
  context.asMachine.quotientEncoding

variable {context}
variable {other : BoundaryContext Summary Command Input Output}

theorem Encoding.respond {map : context.asMachine.Encoding other.asMachine}
    (state : Env) (command : Command) (output : Output) :
    other.respond (map.encode state) command output =
      ((context.respond state command output).1, map.encode (context.respond state command output).2) :=
  Prod.ext (congrFun (map.emit_preserved state) (command, output)) (map.advance_preserved (command, output) state)

variable {Left : Type u} {Right : Type z}

def plugEncoding (map : context.asMachine.Encoding other.asMachine)
    (slot : BoundaryMachine Left Input Output) :
    (context.plug slot).Encoding (other.plug slot) where
  encode state := (state.1, map.encode state.2)
  emit_preserved _ := rfl
  advance_preserved command state := by
    simp only [plug]
    rw [Encoding.respond (map := map)]

theorem replay_preserved (map : context.asMachine.Encoding other.asMachine)
    (slot : BoundaryMachine Left Input Output) (state : Left × Env)
    (commands : List Command) :
    other.replay slot (state.1, map.encode state.2) commands = context.replay slot state commands := by
  induction commands generalizing state with
  | nil => rfl
  | cons command rest ih =>
    change (other.respond (map.encode state.2) command (slot.emit state.1)).1 ::
        other.replay slot ((other.plug slot).advance command ((context.plugEncoding map slot).encode state)) rest =
      (context.respond state.2 command (slot.emit state.1)).1 ::
        context.replay slot ((context.plug slot).advance command state) rest
    have next := ih ((context.plug slot).advance command state)
    change other.replay slot ((context.plugEncoding map slot).encode ((context.plug slot).advance command state))
      rest = _ at next
    rw [(context.plugEncoding map slot).advance_preserved, next, Encoding.respond (map := map)]

theorem agrees_iff_encoded_environment (map : context.asMachine.Encoding other.asMachine)
    (left : BoundaryMachine Left Input Output) (right : BoundaryMachine Right Input Output)
    (a : Left) (b : Right) (env : Env) :
    other.Agrees left right a b (map.encode env) ↔ context.Agrees left right a b env := by
  rw [other.agrees_iff_replay, context.agrees_iff_replay]
  unfold PassesReplay
  constructor <;> intro same commands <;>
    simpa only [replay_preserved map left (a, env)] using same commands

def replayComparisonEncoding (map : context.asMachine.Encoding other.asMachine)
    (left : BoundaryMachine Left Input Output) (right : BoundaryMachine Right Input Output) :
    (context.replayComparison left right).Encoding (other.replayComparison left right) where
  encode state := (state.1, map.encode state.2)
  emit_preserved _ := rfl
  advance_preserved command state := by
    simp only [replayComparison]
    rw [Encoding.respond (map := map)]

theorem reachable_comparison_image (map : context.asMachine.Encoding other.asMachine)
    (left : BoundaryMachine Left Input Output) (right : BoundaryMachine Right Input Output)
    (a : Left) (b : Right) (env : Env) (state : (Left × Right) × Summary) :
    other.ReachableComparison left right a b (map.encode env) state ↔
      ∃ original, context.ReachableComparison left right a b env original ∧
        (context.replayComparisonEncoding map left right).encode original = state := by
  let encoding := context.replayComparisonEncoding map left right
  constructor
  · rintro ⟨commands, rfl⟩
    exact ⟨(context.replayComparison left right).run ((a, b), env) commands, ⟨commands, rfl⟩,
      (encoding.run_preserved ((a, b), env) commands).symm⟩
  · rintro ⟨_, ⟨commands, rfl⟩, rfl⟩
    exact ⟨commands, encoding.run_preserved ((a, b), env) commands⟩

variable (context)

theorem quotient_replay (slot : BoundaryMachine Left Input Output) (a : Left) (env : Env)
    (commands : List Command) :
    context.quotientContext.replay slot (a, context.asMachine.project env) commands =
      context.replay slot (a, env) commands :=
  replay_preserved context.quotientContextEncoding slot (a, env) commands

theorem equivalent_environments_replay (slot : BoundaryMachine Left Input Output) (a : Left) (env otherEnv : Env)
    (same : context.asMachine.Equivalent env otherEnv) (commands : List Command) :
    context.replay slot (a, env) commands = context.replay slot (a, otherEnv) commands := by
  rw [← context.quotient_replay slot a env, ← context.quotient_replay slot a otherEnv,
    (context.asMachine.project_eq_iff env otherEnv).mpr same]

/-- A fixed stream of stimuli exposes the response at every step. -/
def responseTrace (env : Env) : List (Command × Output) → List Input
  | [] => []
  | stimulus :: rest => (context.respond env stimulus.1 stimulus.2).1 ::
      responseTrace (context.respond env stimulus.1 stimulus.2).2 rest

theorem responseTrace_last (env : Env) (stimuli : List (Command × Output)) (test : Command × Output) :
    context.responseTrace env (stimuli ++ [test]) = context.responseTrace env stimuli ++
      [context.asMachine.emit (context.asMachine.run env stimuli) test] := by
  induction stimuli generalizing env with
  | nil => rfl
  | cons stimulus rest ih =>
    simp only [List.cons_append, responseTrace, BoundaryMachine.run, asMachine, ih]

theorem asMachine_equivalent_iff_trace (env otherEnv : Env) :
    context.asMachine.Equivalent env otherEnv ↔
      ∀ stimuli, context.responseTrace env stimuli = context.responseTrace otherEnv stimuli := by
  constructor
  · intro same stimuli
    induction stimuli generalizing env otherEnv with
    | nil => rfl
    | cons stimulus rest ih =>
      simp only [responseTrace]
      have response : (context.respond env stimulus.1 stimulus.2).1 =
          (context.respond otherEnv stimulus.1 stimulus.2).1 := congrFun same.now stimulus
      rw [response]
      exact congrArg ((context.respond otherEnv stimulus.1 stimulus.2).1 :: ·) (ih _ _ (same.after stimulus))
  · intro same stimuli
    funext test
    have full := same (stimuli ++ [test])
    rw [context.responseTrace_last, context.responseTrace_last, same stimuli] at full
    exact List.cons.inj (List.append_cancel_left full) |>.1

theorem partner_run (partner : BoundaryMachine Env Output Input) (state : Env)
    (stimuli : List (Unit × Output)) :
    (ofPartner partner).asMachine.run state stimuli = partner.run state (stimuli.map Prod.snd) := by
  induction stimuli generalizing state with
  | nil => rfl
  | cons stimulus rest ih => exact ih (partner.advance stimulus.2 state)

theorem partner_equivalent_iff (partner : BoundaryMachine Env Output Input) (initialOutput : Output) (a b : Env) :
    (ofPartner partner).asMachine.Equivalent a b ↔ partner.Equivalent a b := by
  constructor
  · intro same outputs
    have response := congrFun (same (outputs.map fun output => ((), output))) ((), initialOutput)
    change partner.emit ((ofPartner partner).asMachine.run a (outputs.map fun output => ((), output))) =
      partner.emit ((ofPartner partner).asMachine.run b (outputs.map fun output => ((), output))) at response
    simpa [partner_run, List.map_map, Function.comp_def] using response
  · intro same stimuli
    funext stimulus
    change partner.emit ((ofPartner partner).asMachine.run a stimuli) =
      partner.emit ((ofPartner partner).asMachine.run b stimuli)
    rw [partner_run, partner_run]
    exact same (stimuli.map Prod.snd)

def ofPartnerEncoding {partner : BoundaryMachine Env Output Input} {other : BoundaryMachine Summary Output Input}
    (map : partner.Encoding other) : (ofPartner partner).asMachine.Encoding (ofPartner other).asMachine where
  encode := map.encode
  emit_preserved state := funext fun _ => map.emit_preserved state
  advance_preserved stimulus state := map.advance_preserved stimulus.2 state

end CVLab.BoundaryContext
