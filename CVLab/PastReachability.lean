import CVLab.ReachCertificate

namespace CVLab

universe u v w

/-- Exact possible endpoints after consuming the given pre-transition transcript. -/
def pastEndpoints {State : Type u} {Letter : Type v} (edge : Letter → State → State → Prop)
    (starts : State → Prop) (past : List Letter) : State → Prop :=
  past.foldl (fun pool letter next => ∃ state, pool state ∧ edge letter state next) starts

theorem pastEndpoints_congr {State : Type u} {Letter : Type v} {edge alternative : Letter → State → State → Prop}
    (agree : ∀ letter a b, edge letter a b ↔ alternative letter a b)
    (starts : State → Prop) (past : List Letter) :
    pastEndpoints edge starts past = pastEndpoints alternative starts past := by
  have same : edge = alternative := funext fun letter => funext fun a => funext fun b => propext (agree letter a b)
  rw [same]

theorem pastEndpoints_append {State : Type u} {Letter : Type v} (edge : Letter → State → State → Prop)
    (starts : State → Prop) (first rest : List Letter) :
    pastEndpoints edge starts (first ++ rest) = pastEndpoints edge (pastEndpoints edge starts first) rest :=
  List.foldl_append

theorem pastEndpoints_map {State : Type u} {Letter : Type v} {Label : Type w}
    (edge : Letter → State → State → Prop) (project : Label → Letter) (starts : State → Prop)
    (past : List Label) :
    pastEndpoints edge starts (past.map project) = pastEndpoints (fun letter => edge (project letter)) starts past := by
  induction past generalizing starts with
  | nil => rfl
  | cons letter rest ih => exact ih (fun next => ∃ state, starts state ∧ edge (project letter) state next)

/-- Conditional on one common transcript, independent choices give a product of endpoint sets. -/
theorem pastEndpoints_product {Index : Type u} {State : Index → Type v} {Letter : Type w}
    (edge : ∀ i, Letter → State i → State i → Prop) (starts : ∀ i, State i → Prop)
    (past : List Letter) (endState : ∀ i, State i) :
    pastEndpoints (fun l a b => ∀ i, edge i l (a i) (b i)) (fun a => ∀ i, starts i (a i)) past endState ↔
      ∀ i, pastEndpoints (edge i) (starts i) past (endState i) := by
  induction past generalizing starts with
  | nil => rfl
  | cons letter rest ih =>
    let nextStarts (i : Index) (b : State i) := ∃ a, starts i a ∧ edge i letter a b
    have together : (fun b : ∀ i, State i => ∃ a : ∀ i, State i, (∀ i, starts i (a i)) ∧ ∀ i, edge i letter (a i) (b i)) =
        (fun b => ∀ i, nextStarts i (b i)) := by
      funext b
      apply propext
      constructor
      · rintro ⟨a, chosen, moves⟩ i
        exact ⟨a i, chosen i, moves i⟩
      · intro each
        exact ⟨fun i => Classical.choose (each i), fun i => (Classical.choose_spec (each i)).1,
          fun i => (Classical.choose_spec (each i)).2⟩
    change pastEndpoints _ _ rest endState ↔ ∀ i, pastEndpoints (edge i) (nextStarts i) rest (endState i)
    change pastEndpoints _ (fun b : ∀ i, State i => ∃ a : ∀ i, State i,
      (∀ i, starts i (a i)) ∧ ∀ i, edge i letter (a i) (b i)) rest endState ↔ _
    rw [together]
    exact ih nextStarts

theorem pastEndpoints_pair {A B Letter : Type} (left : Letter → A → A → Prop) (right : Letter → B → B → Prop)
    (seedsLeft : A → Prop) (seedsRight : B → Prop) (past : List Letter) (endState : A × B) :
    pastEndpoints (fun label a b => left label a.1 b.1 ∧ right label a.2 b.2)
      (fun state => seedsLeft state.1 ∧ seedsRight state.2) past endState ↔
      pastEndpoints left seedsLeft past endState.1 ∧ pastEndpoints right seedsRight past endState.2 := by
  induction past generalizing seedsLeft seedsRight with
  | nil => rfl
  | cons letter rest ih =>
    let nextLeft (b : A) := ∃ a, seedsLeft a ∧ left letter a b
    let nextRight (b : B) := ∃ a, seedsRight a ∧ right letter a b
    have together : (fun b : A × B => ∃ a : A × B,
        (seedsLeft a.1 ∧ seedsRight a.2) ∧ left letter a.1 b.1 ∧ right letter a.2 b.2) =
        (fun b => nextLeft b.1 ∧ nextRight b.2) := by
      funext b
      apply propext
      constructor
      · rintro ⟨a, ⟨chosenL, chosenR⟩, movesL, movesR⟩
        exact ⟨⟨a.1, chosenL, movesL⟩, ⟨a.2, chosenR, movesR⟩⟩
      · rintro ⟨⟨a, chosenL, movesL⟩, ⟨b, chosenR, movesR⟩⟩
        exact ⟨(a,b), ⟨chosenL, chosenR⟩, movesL, movesR⟩
    change pastEndpoints _ _ rest endState ↔
      pastEndpoints left nextLeft rest endState.1 ∧ pastEndpoints right nextRight rest endState.2
    change pastEndpoints _ (fun b : A × B => ∃ a : A × B,
      (seedsLeft a.1 ∧ seedsRight a.2) ∧ left letter a.1 b.1 ∧ right letter a.2 b.2) rest endState ↔ _
    rw [together]
    exact ih nextLeft nextRight

namespace BoundaryMachine

variable {State Input Letter Output : Type} (machine : BoundaryMachine State Input Output) (read : State → Letter)

/-- Record the report immediately before each command. The endpoint is read separately. -/
def pastReports (state : State) : List Input → List Letter
  | [] => []
  | command :: more => read state :: pastReports (machine.advance command state) more

def reportedEdge (letter : Letter) (state next : State) : Prop :=
  read state = letter ∧ ∃ input, machine.advance input state = next

theorem pastEndpoints_iff_runs (starts : State → Prop) (word : List Letter) (next : State) :
    pastEndpoints (machine.reportedEdge read) starts word next ↔
      ∃ state, starts state ∧ ∃ commands, machine.pastReports read state commands = word ∧ machine.run state commands = next := by
  induction word generalizing starts with
  | nil =>
    change starts next ↔ _
    refine ⟨fun h => ⟨next, h, [], rfl, rfl⟩, ?_⟩
    rintro ⟨state, start, commands, report, finish⟩
    cases commands with
    | nil => exact finish ▸ start
    | cons command rest => contradiction
  | cons letter rest ih =>
    let after (b : State) := ∃ a, starts a ∧ machine.reportedEdge read letter a b
    change pastEndpoints (machine.reportedEdge read) after rest next ↔ _
    rw [ih]
    constructor
    · rintro ⟨_, ⟨a, started, sent, command, rfl⟩, cmds, sees, ends⟩
      exact ⟨a, started, command :: cmds, by simpa only [pastReports, sent] using congrArg (letter :: ·) sees, ends⟩
    · rintro ⟨a, started, cmds, sees, ends⟩
      cases cmds with
      | nil => contradiction
      | cons command more =>
        obtain ⟨first, remaining⟩ := List.cons.inj sees
        exact ⟨machine.advance command a, ⟨a, started, first, command, rfl⟩, more, remaining, ends⟩

end BoundaryMachine

section Feedback

open BoundaryMachine

variable {Index : Type} {State Command Message Report : Index → Type}
variable (slots : ∀ i, BoundaryMachine (State i) (Command i × Message i) (Report i))
variable (connect : (∀ i, Report i) → ∀ i, Message i)

def pastFeedback : BoundaryMachine (∀ i, State i) (∀ i, Command i) (∀ i, Report i) :=
  feedbackMachine slots (fun commands reports i => (commands i, connect reports i))

private theorem pastFeedback_edge (letter : ∀ i, Report i) (a b : ∀ i, State i) :
    (pastFeedback slots connect).reportedEdge (pastFeedback slots connect).emit letter a b ↔
      ∀ i, (slots i).emit (a i) = letter i ∧
        ∃ command, (slots i).advance (command, connect letter i) (a i) = b i := by
  constructor
  · rintro ⟨rfl, commands, rfl⟩ i
    exact ⟨rfl, commands i, rfl⟩
  · intro each
    have reports : (pastFeedback slots connect).emit a = letter := funext (fun i => (each i).1)
    refine ⟨reports, fun i => Classical.choose (each i).2, ?_⟩
    funext i
    change (slots i).advance (Classical.choose (each i).2, connect ((pastFeedback slots connect).emit a) i) (a i) = b i
    rw [reports]
    exact Classical.choose_spec (each i).2

/-- For independently driven typed slots, reusing one wired transcript is sound and
complete even when the requested terminal states are hidden during the transcript. -/
theorem pastFeedback_endpoints_iff (seeds : ∀ i, State i → Prop) (past : List (∀ i, Report i)) (endState : ∀ i, State i) :
    let whole := pastFeedback slots connect
    (∃ seed, (∀ i, seeds i (seed i)) ∧ ∃ commands,
      whole.pastReports whole.emit seed commands = past ∧ whole.run seed commands = endState) ↔
      ∀ i, pastEndpoints (fun letter a b =>
        (slots i).emit a = letter i ∧ ∃ command, (slots i).advance (command, connect letter i) a = b)
        (seeds i) past (endState i) := by
  dsimp only
  rw [← (pastFeedback slots connect).pastEndpoints_iff_runs (pastFeedback slots connect).emit
    (fun seed => ∀ i, seeds i (seed i)) past endState,
    pastEndpoints_congr (pastFeedback_edge slots connect)]
  exact pastEndpoints_product (fun i letter a b => (slots i).emit a = letter i ∧
    ∃ command, (slots i).advance (command, connect letter i) a = b) seeds past endState

end Feedback

section Candidates

open BoundaryMachine

variable {State Command Letter : Type} [DecidableEq State]
variable (advance : Letter → Command → State → State) (accepts : Letter → State → Bool)
variable (commands : List Command)

@[nospecialize] def pastCandidateStep (pool : List State) (letter : Letter) : List State :=
  distinctStates (pool.flatMap fun state =>
    if accepts letter state then commands.map (fun command => advance letter command state) else [])

@[nospecialize] def pastCandidates (seeds : List State) (past : List Letter) : List State :=
  past.foldl (pastCandidateStep advance accepts commands) seeds

theorem pastCandidates_exact (seeds : List State) (past : List Letter) (state : State) :
    state ∈ pastCandidates advance accepts commands seeds past ↔
      pastEndpoints (fun l a b => accepts l a = true ∧ ∃ command ∈ commands, advance l command a = b)
        (· ∈ seeds) past state := by
  have step (pool : List State) (letter : Letter) (next : State) :
      next ∈ pastCandidateStep advance accepts commands pool letter ↔
        ∃ a ∈ pool, accepts letter a = true ∧ ∃ command ∈ commands, advance letter command a = next := by
    simp only [pastCandidateStep, mem_distinctStates, List.mem_flatMap]
    constructor
    · rintro ⟨a, member, generated⟩
      by_cases matched : accepts letter a = true
      · exact ⟨a, member, matched, List.mem_map.mp (by simpa only [if_pos matched] using generated)⟩
      · simp [matched] at generated
    · rintro ⟨a, member, matched, generated⟩
      exact ⟨a, member, by rw [if_pos matched]; exact List.mem_map.mpr generated⟩
  induction past generalizing seeds with
  | nil => rfl
  | cons first more ih =>
    change _ ∈ pastCandidates advance accepts commands (pastCandidateStep advance accepts commands seeds first) more ↔
      pastEndpoints _ _ more state
    refine (ih (pastCandidateStep advance accepts commands seeds first)).trans (Iff.of_eq ?_)
    congr 1
    funext next
    exact propext (step seeds first next)

end Candidates

end CVLab
