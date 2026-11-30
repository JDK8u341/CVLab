import CVLab.BoundaryBehavior

namespace CVLab

namespace BoundaryMachine

variable {State Input Output : Type}

/-- A synchronous output history includes the output after the last command. -/
def outputHistory (machine : BoundaryMachine State Input Output) (state : State) : List Input → List Output
  | [] => [machine.emit state]
  | command :: rest => machine.emit state :: machine.outputHistory (machine.advance command state) rest

theorem outputHistory_length (machine : BoundaryMachine State Input Output) (state : State)
    (commands : List Input) : (machine.outputHistory state commands).length = commands.length + 1 := by
  induction commands generalizing state with
  | nil => rfl
  | cons command rest ih => simp [outputHistory, ih]

def HasHistory (machine : BoundaryMachine State Input Output) (starts : State → Prop)
    (commands : List Input) (outputs : List Output) : Prop :=
  ∃ state, starts state ∧ machine.outputHistory state commands = outputs

def mapOutput {Visible : Type} (machine : BoundaryMachine State Input Output) (read : Output → Visible) :
    BoundaryMachine State Input Visible where
  advance := machine.advance
  emit := read ∘ machine.emit

theorem Encoding.outputHistory_preserved {Other : Type} {machine : BoundaryMachine State Input Output}
    {target : BoundaryMachine Other Input Output} (encoding : machine.Encoding target) (state : State)
    (commands : List Input) : target.outputHistory (encoding.encode state) commands = machine.outputHistory state commands := by
  induction commands generalizing state with
  | nil => simp [outputHistory, encoding.emit_preserved]
  | cons command rest ih => simp only [outputHistory, encoding.emit_preserved, encoding.advance_preserved, ih]

end BoundaryMachine

section Feedback

variable {Index Environment : Type} {State Other Input Output : Index → Type}
variable (machines : ∀ i, BoundaryMachine (State i) (Input i) (Output i))
variable (wiring : Environment → (∀ i, Output i) → (∀ i, Input i))

def suppliedInputs (commands : List Environment) (transcript : List (∀ i, Output i)) (i : Index) : List (Input i) :=
  List.zipWith (fun command outputs => wiring command outputs i) commands transcript

theorem history_projects (states : ∀ i, State i) (commands : List Environment) (i : Index) :
    let transcript := (feedbackMachine machines wiring).outputHistory states commands
    (machines i).outputHistory (states i) (suppliedInputs wiring commands transcript i) =
      transcript.map (fun out => out i) := by
  induction commands generalizing states with
  | nil => rfl
  | cons command rest ih =>
    change _ :: _ = _ :: _
    rw [List.cons.injEq]
    exact ⟨rfl, ih ((feedbackMachine machines wiring).advance command states)⟩

private theorem history_of_projections (commands : List Environment) (states : ∀ i, State i)
    (transcript : List (∀ i, Output i)) (length : transcript.length = commands.length + 1)
    (localHistory : ∀ i, (machines i).outputHistory (states i) (suppliedInputs wiring commands transcript i) =
      transcript.map (fun out => out i)) :
    (feedbackMachine machines wiring).outputHistory states commands = transcript := by
  induction commands generalizing states transcript with
  | nil =>
    cases transcript with
    | nil => simp at length
    | cons out tail =>
      have empty : tail = [] := List.length_eq_zero_iff.mp (by simpa using length)
      subst tail
      apply congrArg (fun value => [value])
      funext i
      exact (List.cons.inj (localHistory i)).1
  | cons command rest ih =>
    cases transcript with
    | nil => simp at length
    | cons out tail =>
      have emits : (feedbackMachine machines wiring).emit states = out := funext fun i =>
        (List.cons.inj (localHistory i)).1
      change (feedbackMachine machines wiring).emit states ::
        (feedbackMachine machines wiring).outputHistory ((feedbackMachine machines wiring).advance command states) rest = out :: tail
      rw [emits]
      apply congrArg (out :: ·)
      apply ih _ _ (by simp only [List.length_cons] at length; omega)
      intro i
      have advances : (feedbackMachine machines wiring).advance command states i =
          (machines i).advance (wiring command out i) (states i) := by
        change (machines i).advance (wiring command ((feedbackMachine machines wiring).emit states) i) (states i) = _
        rw [emits]
      rw [advances]
      exact (List.cons.inj (localHistory i)).2

theorem feedback_history_joint_iff (starts : (∀ i, State i) → Prop) (commands : List Environment)
    (transcript : List (∀ i, Output i)) :
    (feedbackMachine machines wiring).HasHistory starts commands transcript ↔
      transcript.length = commands.length + 1 ∧ ∃ states, starts states ∧ ∀ i,
        (machines i).outputHistory (states i) (suppliedInputs wiring commands transcript i) = transcript.map fun out => out i := by
  constructor
  · rintro ⟨states, legal, rfl⟩
    exact ⟨(feedbackMachine machines wiring).outputHistory_length states commands,
      states, legal, history_projects machines wiring states commands⟩
  · rintro ⟨length, states, legal, projections⟩
    exact ⟨states, legal, history_of_projections machines wiring commands states transcript length projections⟩

/-- With independent initial slot choices, one common wired transcript is a complete composition interface. -/
theorem feedback_history_iff (starts : ∀ i, State i → Prop) (commands : List Environment)
    (transcript : List (∀ i, Output i)) :
    (feedbackMachine machines wiring).HasHistory (fun state => ∀ i, starts i (state i)) commands transcript ↔
      transcript.length = commands.length + 1 ∧ ∀ i,
        (machines i).HasHistory (starts i) (suppliedInputs wiring commands transcript i) (transcript.map fun out => out i) := by
  rw [feedback_history_joint_iff]
  constructor
  · rintro ⟨length, states, legal, projections⟩
    exact ⟨length, fun i => ⟨states i, legal i, projections i⟩⟩
  · rintro ⟨length, each⟩
    let states := fun i => Classical.choose (each i)
    exact ⟨length, states, fun i => (Classical.choose_spec (each i)).1,
      fun i => (Classical.choose_spec (each i)).2⟩

/-- Local replacements preserving full input/output histories also preserve the wired histories. -/
theorem feedback_history_congr (other : ∀ i, BoundaryMachine (Other i) (Input i) (Output i))
    (starts : ∀ i, State i → Prop) (after : ∀ i, Other i → Prop)
    (localSame : ∀ i commands transcript,
      (machines i).HasHistory (starts i) commands transcript ↔ (other i).HasHistory (after i) commands transcript)
    (commands : List Environment) (transcript : List (∀ i, Output i)) :
    (feedbackMachine machines wiring).HasHistory (fun state => ∀ i, starts i (state i)) commands transcript ↔
      (feedbackMachine other wiring).HasHistory (fun state => ∀ i, after i (state i)) commands transcript := by
  rw [feedback_history_iff, feedback_history_iff]
  simp only [localSame]

/-- Projection takes place after finding a single common transcript for all slots. -/
theorem feedback_projected_history_iff {Visible : Type} (read : (∀ i, Output i) → Visible)
    (starts : ∀ i, State i → Prop) (commands : List Environment) (word : List Visible) :
    (∃ states, (∀ i, starts i (states i)) ∧
      ((feedbackMachine machines wiring).outputHistory states commands).map read = word) ↔
    ∃ transcript : List (∀ i, Output i), transcript.map read = word ∧ transcript.length = commands.length + 1 ∧
      ∀ i, (machines i).HasHistory (starts i) (suppliedInputs wiring commands transcript i) (transcript.map fun out => out i) := by
  constructor
  · rintro ⟨states, legal, projects⟩
    exact ⟨_, projects, (feedback_history_iff machines wiring starts commands _).mp ⟨states, legal, rfl⟩⟩
  · rintro ⟨transcript, projects, length, valid⟩
    obtain ⟨states, legal, produces⟩ := (feedback_history_iff machines wiring starts commands transcript).mpr ⟨length, valid⟩
    exact ⟨states, legal, (congrArg (List.map read) produces).trans projects⟩

end Feedback

section Nested

variable {Index Environment : Type} {Slots : Index → Type}
variable {State Input Output : (i : Index) → Slots i → Type} {Command Visible : Index → Type}
variable (leaf : ∀ i j, BoundaryMachine (State i j) (Input i j) (Output i j))
variable (inner : ∀ i, Command i → (∀ j, Output i j) → (∀ j, Input i j))
variable (read : ∀ i, (∀ j, Output i j) → Visible i)
variable (outer : Environment → (∀ i, Visible i) → (∀ i, Command i))

def nestedFeedback := feedbackMachine (fun i => (feedbackMachine (leaf i) (inner i)).mapOutput (read i)) outer

@[nospecialize] def flatFeedback :
    BoundaryMachine (∀ p : Sigma Slots, State p.1 p.2) Environment (∀ i, Visible i) :=
  (feedbackMachine (fun p : Sigma Slots => leaf p.1 p.2)
    (fun command outputs p =>
      inner p.1 (outer command (fun i => read i (fun j => outputs ⟨i,j⟩)) p.1)
        (fun j => outputs ⟨p.1,j⟩) p.2)).mapOutput (fun outputs i => read i (fun j => outputs ⟨i,j⟩))

/-- Flattening preserves the outer history even when each inner frame hides some leaf ports. -/
def flattenFeedbackEncoding : (nestedFeedback leaf inner read outer).Encoding (flatFeedback leaf inner read outer) where
  encode states p := states p.1 p.2
  emit_preserved _ := rfl
  advance_preserved _ _ := rfl

theorem flattenFeedback_history (states : ∀ i j, State i j) (commands : List Environment) :
    (flatFeedback leaf inner read outer).outputHistory (fun p => states p.1 p.2) commands =
      (nestedFeedback leaf inner read outer).outputHistory states commands :=
  (flattenFeedbackEncoding leaf inner read outer).outputHistory_preserved states commands

end Nested

end CVLab
