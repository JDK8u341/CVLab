import CVLab.SynchronousHistory
import CVLab.ForbiddenFactors

namespace CVLab

/-- Projection may choose a different realization of the complete history for every view. -/
def ProjectsTo {Symbol Visible : Type} (language : List Symbol → Prop) (read : Symbol → Visible)
    (word : List Visible) : Prop :=
  ∃ full, language full ∧ full.map read = word

def WindowComplete {Symbol Visible : Type} (language : List Symbol → Prop)
    (views : List (Symbol → Visible)) (bound : Nat) : Prop :=
  ∀ word, language word ↔
    (∀ factor, factor <:+: word → factor.length ≤ bound → language factor) ∧
    ∀ view ∈ views, ProjectsTo language view (word.map view)

namespace BoundaryMachine

/-- A free-command language with a predicate of initial states, also accepting the empty history if a start exists. -/
def HistoryAllowed {State Input Output : Type} (machine : BoundaryMachine State Input Output)
    (starts : State → Prop) (word : List Output) : Prop :=
  ∃ start, starts start ∧ (word = [] ∨ ∃ commands, machine.outputHistory start commands = word)

variable {State Output Visible : Type} {k : Nat}
variable (machine : BoundaryMachine State (Fin k) Output)
variable [DecidableEq State] [DecidableEq Output] [DecidableEq Visible]

omit [DecidableEq State] [DecidableEq Output] [DecidableEq Visible] in
private theorem wireTrace_eq_history (state : State) (commands : List (Fin k)) (read : Output → Visible) :
    machine.wireTrace (read ∘ machine.emit) state commands = (machine.outputHistory state commands).map read := by
  induction commands generalizing state with
  | nil => rfl
  | cons cmd rest ih =>
    exact congrArg (read (machine.emit state) :: ·) (ih (machine.advance cmd state))

omit [DecidableEq Output] in
theorem projectsTo_iff_wireAllowed (starts : List State) (read : Output → Visible) (word : List Visible) :
    ProjectsTo (machine.HistoryAllowed (· ∈ starts)) read word ↔
      machine.WireAllowed (read ∘ machine.emit) starts word := by
  cases word with
  | nil =>
    simp only [ProjectsTo, List.map_eq_nil_iff]
    constructor
    · rintro ⟨_, ⟨start, present, _⟩, _⟩
      intro h
      change starts = [] at h
      rw [h] at present
      exact List.not_mem_nil present
    · intro allowed
      obtain ⟨start, present⟩ := List.exists_mem_of_ne_nil _ allowed
      exact ⟨[], ⟨start, present, .inl rfl⟩, rfl⟩
  | cons x xs =>
    rw [machine.wireAllowed_iff_trace _ _ _ (by simp)]
    constructor
    · rintro ⟨_, ⟨start, present, rfl | ⟨commands, rfl⟩⟩, agrees⟩
      · simp at agrees
      · exact ⟨start, present, commands, (machine.wireTrace_eq_history start commands read).trans agrees⟩
    · rintro ⟨start, present, commands, labels⟩
      exact ⟨_, ⟨start, present, .inr ⟨commands, rfl⟩⟩,
        (machine.wireTrace_eq_history start commands read).symm.trans labels⟩

theorem historyAllowed_iff_wireAllowed (starts : List State) (word : List Output) :
    machine.HistoryAllowed (· ∈ starts) word ↔ machine.WireAllowed machine.emit starts word := by
  simpa [ProjectsTo] using machine.projectsTo_iff_wireAllowed starts id word

theorem projected_wireAllowed (starts : List State) (read : Output → Visible) (word : List Visible) :
    ProjectsTo (machine.WireAllowed machine.emit starts) read word ↔
      machine.WireAllowed (read ∘ machine.emit) starts word := by
  rw [← machine.projectsTo_iff_wireAllowed]
  simp only [ProjectsTo, machine.historyAllowed_iff_wireAllowed]

omit [DecidableEq State] in
theorem windowComplete_iff_completeWindows {n : Nat} (indexed : BoundaryMachine (Fin n) (Fin k) Output)
    (starts : List (Fin n)) (views : List (Output → Visible)) (bound : Nat) :
    WindowComplete (indexed.WireAllowed indexed.emit starts) views bound ↔
      indexed.CompleteWindows indexed.emit starts views bound := by
  simp only [WindowComplete, CompleteWindows, indexed.projected_wireAllowed]

end BoundaryMachine

section Product

variable {Index : Type} {State Input Output : Index → Type}
variable (machines : ∀ i, BoundaryMachine (State i) (Input i) (Output i))

/-- Parallel copies take independently chosen commands at each time. -/
def independentMachine := feedbackMachine machines (fun commands _ => commands)

private theorem supplied_independent {commands : List (∀ i, Input i)} {word : List (∀ i, Output i)}
    (fits : commands.length ≤ word.length) (i : Index) :
    suppliedInputs (fun commands _ => commands : (∀ i, Input i) → (∀ i, Output i) → ∀ i, Input i)
      commands word i = commands.map (· i) := by
  induction commands generalizing word with
  | nil => rfl
  | cons head rest ih =>
    cases word with
    | nil => simp at fits
    | cons first suffix =>
      exact congrArg (head i :: ·) (ih (by simpa using fits))

private theorem combine_commands (length : Nat) (byCopy : ∀ i, List (Input i))
    (fits : ∀ i, (byCopy i).length = length) :
    ∃ commands : List (∀ i, Input i), commands.length = length ∧ ∀ i, commands.map (· i) = byCopy i := by
  let commands := List.ofFn fun t : Fin length => fun i => (byCopy i)[t.val]'(fits i ▸ t.isLt)
  refine ⟨commands, List.length_ofFn, fun i => ?_⟩
  apply List.ext_getElem
  · rw [List.length_map, List.length_ofFn, fits i]
  · intro t inColumn inCopy
    simp only [commands, List.getElem_map, List.getElem_ofFn]

/-- A full trace of the independent product is realizable exactly when all component traces are. -/
theorem independent_historyAllowed_iff (starts : ∀ i, State i → Prop) (word : List (∀ i, Output i)) :
    (independentMachine machines).HistoryAllowed (fun state => ∀ i, starts i (state i)) word ↔
      ∀ i, (machines i).HistoryAllowed (starts i) (word.map (· i)) := by
  classical
  cases word with
  | nil =>
    constructor
    · rintro ⟨state, present, _⟩ i
      exact ⟨state i, present i, .inl rfl⟩
    · intro all
      let start := fun i => Classical.choose (all i)
      exact ⟨start, fun i => (Classical.choose_spec (all i)).1, .inl rfl⟩
  | cons first rest =>
    let word := first :: rest
    constructor
    · rintro ⟨state, present, empty | ⟨cmd, labels⟩⟩
      · contradiction
      · obtain ⟨_, each⟩ := (feedback_history_iff machines (fun commands _ => commands) starts cmd word).mp
          ⟨state, present, labels⟩
        intro i
        obtain ⟨start, legal, trace⟩ := each i
        exact ⟨start, legal, .inr ⟨_, trace⟩⟩
    · intro all
      have witnesses (i : Index) : ∃ commands : List (Input i),
          commands.length = rest.length ∧
          (machines i).HasHistory (starts i) commands (word.map (· i)) := by
        obtain ⟨state, present, empty | ⟨commands, labels⟩⟩ := all i
        · simp [word] at empty
        · have size := (machines i).outputHistory_length state commands
          rw [labels, List.length_map] at size
          exact ⟨commands, by simp only [word, List.length_cons] at size; omega, ⟨state, present, labels⟩⟩
      let cmd := fun i => Classical.choose (witnesses i)
      obtain ⟨commands, length, columns⟩ := combine_commands rest.length cmd fun i =>
        (Classical.choose_spec (witnesses i)).1
      have size : word.length = commands.length + 1 := by simp [word, length]
      obtain ⟨state, present, labels⟩ := (feedback_history_iff machines (fun commands _ => commands) starts commands word).mpr
        ⟨size, fun i => by
          rw [supplied_independent (by omega), columns i]
          exact (Classical.choose_spec (witnesses i)).2⟩
      exact ⟨state, present, .inr ⟨commands, labels⟩⟩

end Product

end CVLab
