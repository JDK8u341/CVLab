import CVLab.ReachableFeedback

namespace CVLab.BoundaryMachine

variable {State Symbol Output : Type} {k : Nat}
variable (machine : BoundaryMachine State (Fin k) Output) (signal : State → Symbol)

/-- A path records the wire value at each visited state, including its endpoints. -/
def wireTrace (s : State) : List (Fin k) → List Symbol
  | [] => [signal s]
  | u :: rest => signal s :: wireTrace (machine.advance u s) rest

private theorem wireTrace_take (s : State) (commands : List (Fin k)) (n : Nat) :
    (machine.wireTrace signal s commands).take (n + 1) = machine.wireTrace signal s (commands.take n) := by
  induction n generalizing s commands with
  | zero => cases commands <;> rfl
  | succ n ih => cases commands <;> simp [wireTrace, List.take_succ_cons, ih]

section Search

variable [DecidableEq State] [DecidableEq Symbol]

private def allFollowers (states : List State) : List State :=
  distinctStates (states.flatMap fun state => (List.finRange k).map fun u => machine.advance u state)

private theorem mem_allFollowers (states : List State) (target : State) :
    target ∈ machine.allFollowers states ↔ ∃ s ∈ states, ∃ u, machine.advance u s = target := by
  simp only [allFollowers, mem_distinctStates, List.mem_flatMap, List.mem_map, mem_finRange, true_and]

def wireFollow (states : List State) (symbol : Symbol) : List State :=
  (machine.allFollowers states).filter fun s => decide (signal s = symbol)

theorem mem_wireFollow (states : List State) (symbol : Symbol) (target : State) :
    target ∈ machine.wireFollow signal states symbol ↔
      (∃ s ∈ states, ∃ u, machine.advance u s = target) ∧ signal target = symbol := by
  simp only [wireFollow, List.mem_filter, machine.mem_allFollowers, decide_eq_true_eq]

def wireEnds (states : List State) : List Symbol → List State
  | [] => states
  | first :: suffix => suffix.foldl (machine.wireFollow signal) (states.filter fun s => decide (signal s = first))

theorem wireEnds_append (states : List State) (firstPart suffix : List Symbol) (nonempty : firstPart ≠ []) :
    machine.wireEnds signal states (firstPart ++ suffix) = suffix.foldl (machine.wireFollow signal)
      (machine.wireEnds signal states firstPart) := by
  cases firstPart with
  | nil => exact (nonempty rfl).elim
  | cons first tail => simp [wireEnds, List.foldl_append]

theorem mem_wireEnds (states : List State) (word : List Symbol) (nonempty : word ≠ []) (target : State) :
    target ∈ machine.wireEnds signal states word ↔
      ∃ start ∈ states, ∃ commands, machine.run start commands = target ∧ machine.wireTrace signal start commands = word := by
  induction word generalizing states with
  | nil => exact (nonempty rfl).elim
  | cons first tail ih =>
    cases tail with
    | nil =>
      simp only [wireEnds, List.foldl_nil, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨present, rfl⟩
        exact ⟨target, present, [], rfl, rfl⟩
      · rintro ⟨start, present, commands, reaches, labels⟩
        cases commands with
        | nil =>
          change start = target at reaches
          subst start
          exact ⟨present, List.cons.inj labels |>.1⟩
        | cons u rest => cases rest <;> simp [wireTrace] at labels
    | cons second suffix =>
      let pool := machine.allFollowers (states.filter fun s => decide (signal s = first))
      change target ∈ machine.wireEnds signal pool (second :: suffix) ↔ _
      rw [ih _ (by simp)]
      constructor
      · rintro ⟨current, member, commands, reaches, labels⟩
        obtain ⟨start, selected, u, rfl⟩ := (machine.mem_allFollowers _ _).mp member
        obtain ⟨present, firstLabel⟩ := List.mem_filter.mp selected
        refine ⟨start, present, u :: commands, reaches, ?_⟩
        change signal start :: machine.wireTrace signal (machine.advance u start) commands = _
        rw [of_decide_eq_true firstLabel, labels]
      · rintro ⟨start, present, commands, reaches, labels⟩
        cases commands with
        | nil => simp [wireTrace] at labels
        | cons u rest =>
          have ⟨firstLabel, tailLabels⟩ := List.cons.inj labels
          exact ⟨machine.advance u start, (machine.mem_allFollowers _ _).mpr
            ⟨start, List.mem_filter.mpr ⟨present, decide_eq_true firstLabel⟩, u, rfl⟩, rest, reaches, tailLabels⟩

def WireAllowed (states : List State) (word : List Symbol) : Prop := machine.wireEnds signal states word ≠ []

/-- The determinized recognizer stores the possible last states after an observed word. -/
@[nospecialize] def wireRecognizer (starts : List State) : BoundaryMachine (Option (List State)) Symbol Bool where
  advance symbol known := some (match known with
    | none => starts.filter fun s => decide (signal s = symbol)
    | some states => machine.wireFollow signal states symbol)
  emit known := !(known.getD starts).isEmpty

private theorem wireRecognizer_run_some (starts states : List State) (word : List Symbol) :
    (machine.wireRecognizer signal starts).run (some states) word =
      some (word.foldl (machine.wireFollow signal) states) := by
  induction word generalizing states with
  | nil => rfl
  | cons symbol rest ih => exact ih (machine.wireFollow signal states symbol)

theorem wireRecognizer_correct (starts : List State) (word : List Symbol) :
    (machine.wireRecognizer signal starts).emit ((machine.wireRecognizer signal starts).run none word) = true ↔
      machine.WireAllowed signal starts word := by
  cases word with
  | nil => cases starts <;> simp [run, wireRecognizer, WireAllowed, wireEnds]
  | cons symbol tail =>
    change (machine.wireRecognizer signal starts).emit
      ((machine.wireRecognizer signal starts).run (some (starts.filter fun s => decide (signal s = symbol))) tail) = true ↔ _
    rw [machine.wireRecognizer_run_some signal]
    simp [wireRecognizer, WireAllowed, wireEnds]

theorem wireAllowed_iff_trace (states : List State) (word : List Symbol) (nonempty : word ≠ []) :
    machine.WireAllowed signal states word ↔ ∃ start ∈ states, ∃ commands, machine.wireTrace signal start commands = word := by
  constructor
  · intro allowed
    obtain ⟨target, present⟩ := List.exists_mem_of_ne_nil _ allowed
    obtain ⟨start, root, commands, _, trace⟩ := (machine.mem_wireEnds signal states word nonempty target).mp present
    exact ⟨start, root, commands, trace⟩
  · rintro ⟨start, present, commands, trace⟩ empty
    have contains := (machine.mem_wireEnds signal states word nonempty _).mpr ⟨start, present, commands, rfl, trace⟩
    rw [empty] at contains
    exact List.not_mem_nil contains

private theorem starts_exist_of_allowed {states : List State} {word : List Symbol}
    (allowed : machine.WireAllowed signal states word) : states ≠ [] := by
  cases word with
  | nil => exact allowed
  | cons first rest =>
    obtain ⟨start, present, _, _⟩ := (machine.wireAllowed_iff_trace signal states _ (by simp)).mp allowed
    intro empty
    rw [empty] at present
    exact List.not_mem_nil present

private theorem wireAllowed_drop_first {states : List State}
    (closed : ∀ s ∈ states, ∀ u, machine.advance u s ∈ states) {first : Symbol} {tail : List Symbol}
    (allowed : machine.WireAllowed signal states (first :: tail)) : machine.WireAllowed signal states tail := by
  cases tail with
  | nil => exact machine.starts_exist_of_allowed signal allowed
  | cons second tail =>
    obtain ⟨start, present, commands, trace⟩ :=
      (machine.wireAllowed_iff_trace signal states _ (by simp)).mp allowed
    cases commands with
    | nil => simp [wireTrace] at trace
    | cons u rest =>
      exact (machine.wireAllowed_iff_trace signal states _ (by simp)).mpr
        ⟨machine.advance u start, closed start present u, rest, List.cons.inj trace |>.2⟩

private theorem wireAllowed_prefix {states : List State} {firstPart suffix : List Symbol}
    (allowed : machine.WireAllowed signal states (firstPart ++ suffix)) : machine.WireAllowed signal states firstPart := by
  by_cases empty : firstPart = []
  · subst firstPart
    exact machine.starts_exist_of_allowed signal allowed
  have nonempty : firstPart ++ suffix ≠ [] := by simp [empty]
  obtain ⟨start, present, commands, trace⟩ := (machine.wireAllowed_iff_trace signal states _ nonempty).mp allowed
  have length : firstPart.length = (firstPart.length - 1) + 1 := by cases firstPart <;> simp_all
  apply (machine.wireAllowed_iff_trace signal states firstPart empty).mpr
  refine ⟨start, present, commands.take (firstPart.length - 1), ?_⟩
  rw [← machine.wireTrace_take, trace, ← length, List.take_left]

theorem wireAllowed_factor {states : List State}
    (closed : ∀ s ∈ states, ∀ u, machine.advance u s ∈ states) {factor word : List Symbol}
    (inWord : factor <:+: word) (allowed : machine.WireAllowed signal states word) :
    machine.WireAllowed signal states factor := by
  obtain ⟨left, right, rfl⟩ := inWord
  rw [List.append_assoc] at allowed
  induction left with
  | nil => exact machine.wireAllowed_prefix signal allowed
  | cons first rest ih => exact ih (machine.wireAllowed_drop_first signal closed allowed)

/-- Prefix and suffix witnesses suffice to accept every proper contiguous factor. -/
theorem wireAllowed_proper_factor {states : List State}
    (closed : ∀ s ∈ states, ∀ u, machine.advance u s ∈ states) {first last : Symbol} {middle factor : List Symbol}
    (firstPart : machine.WireAllowed signal states (first :: middle))
    (suffix : machine.WireAllowed signal states (middle ++ [last]))
    (inWord : factor <:+: first :: middle ++ [last])
    (shorter : factor.length < (first :: middle ++ [last]).length) : machine.WireAllowed signal states factor := by
  obtain ⟨left, right, split⟩ := inWord
  cases left with
  | nil =>
    simp only [List.nil_append] at split
    have nonempty : right ≠ [] := by
      intro empty
      rw [empty, List.append_nil] at split
      exact (Nat.lt_irrefl _) (split ▸ shorter)
    have shorterSplit : factor ++ right.dropLast = first :: middle := by
      have drop := congrArg List.dropLast split
      simpa only [List.dropLast_append_of_ne_nil nonempty, List.dropLast_concat] using drop
    exact machine.wireAllowed_factor signal closed ⟨[], right.dropLast, shorterSplit⟩ firstPart
  | cons head rest =>
    have remainder : rest ++ factor ++ right = middle ++ [last] := List.cons.inj split |>.2
    exact machine.wireAllowed_factor signal closed ⟨rest, right, remainder⟩ suffix

end Search

theorem Encoding.wireTrace_preserved {Other : Type} {source : BoundaryMachine State (Fin k) Output}
    {target : BoundaryMachine Other (Fin k) Output} (map : source.Encoding target)
    (read : Output → Symbol) (state : State) (commands : List (Fin k)) :
    target.wireTrace (read ∘ target.emit) (map.encode state) commands = source.wireTrace (read ∘ source.emit) state commands := by
  induction commands generalizing state with
  | nil => simp [wireTrace, map.emit_preserved]
  | cons command rest ih => simp only [wireTrace, Function.comp_apply, map.emit_preserved, map.advance_preserved, ih]

theorem Encoding.wireAllowed_image {Other : Type} [DecidableEq State] [DecidableEq Other] [DecidableEq Symbol]
    {source : BoundaryMachine State (Fin k) Output} {target : BoundaryMachine Other (Fin k) Output}
    (map : source.Encoding target) (read : Output → Symbol) (starts : List State) (word : List Symbol) :
    target.WireAllowed (read ∘ target.emit) (starts.map map.encode) word ↔
      source.WireAllowed (read ∘ source.emit) starts word := by
  cases word with
  | nil => simp [WireAllowed, wireEnds]
  | cons first rest =>
    rw [target.wireAllowed_iff_trace _ _ _ (by simp), source.wireAllowed_iff_trace _ _ _ (by simp)]
    constructor
    · rintro ⟨start, reached, commands, trace⟩
      obtain ⟨state, present, rfl⟩ := List.mem_map.mp reached
      exact ⟨state, present, commands, (map.wireTrace_preserved read state commands).symm.trans trace⟩
    · rintro ⟨state, present, commands, trace⟩
      exact ⟨map.encode state, List.mem_map_of_mem present, commands, (map.wireTrace_preserved read state commands).trans trace⟩

private theorem wireAllowed_start_set [DecidableEq State] [DecidableEq Symbol] (a b : List State)
    (same : ∀ s, s ∈ a ↔ s ∈ b) (word : List Symbol) :
    machine.WireAllowed signal a word ↔ machine.WireAllowed signal b word := by
  cases word with
  | nil =>
    change a ≠ [] ↔ b ≠ []
    constructor <;> intro present empty
    · obtain ⟨s, member⟩ := List.exists_mem_of_ne_nil _ present
      simpa only [empty, List.not_mem_nil] using (same s).mp member
    · obtain ⟨s, member⟩ := List.exists_mem_of_ne_nil _ present
      simpa only [empty, List.not_mem_nil] using (same s).mpr member
  | cons first rest =>
    rw [machine.wireAllowed_iff_trace _ _ _ (by simp), machine.wireAllowed_iff_trace _ _ _ (by simp)]
    simp only [same]

/-- Exploring an exact quotient and then reading its reachable wires gives the original trace language. -/
theorem Encoding.reachable_wire_language {n m : Nat} [DecidableEq Symbol]
    {source : BoundaryMachine (Fin n) (Fin k) Output} {target : BoundaryMachine (Fin m) (Fin k) Output}
    (map : source.Encoding target) (read : Output → Symbol) (seeds : List (Fin n)) (word : List Symbol) :
    target.WireAllowed (read ∘ target.emit) (target.reachableStates (seeds.map map.encode)) word ↔
      source.WireAllowed (read ∘ source.emit) (source.reachableStates seeds) word := by
  have same (state : Fin m) : state ∈ target.reachableStates (seeds.map map.encode) ↔
      state ∈ (source.reachableStates seeds).map map.encode := by
    rw [target.mem_reachableStates, map.reachFrom_image, List.mem_map]
    simp only [source.mem_reachableStates]
  exact (target.wireAllowed_start_set _ _ _ same word).trans (map.wireAllowed_image read _ word)

end CVLab.BoundaryMachine
