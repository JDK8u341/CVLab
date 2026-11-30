import CVLab.IndependentHistory

namespace CVLab.BoundaryMachine

variable {State Output Symbol : Type} {inputs : Nat}
variable (machine : BoundaryMachine State (Fin inputs) Output) (read : State → Symbol)

def TraceAllowed (starts : State → Prop) (word : List Symbol) : Prop :=
  ∃ state, starts state ∧ (word = [] ∨ ∃ commands, machine.wireTrace read state commands = word)

theorem wireTrace_map_read {Visible : Type} (view : Symbol → Visible) (state : State) (commands : List (Fin inputs)) :
    machine.wireTrace (view ∘ read) state commands = (machine.wireTrace read state commands).map view := by
  induction commands generalizing state with
  | nil => rfl
  | cons cmd cmds ih => exact congrArg (view (read state) :: ·) (ih (machine.advance cmd state))

theorem projectsTo_iff_traceAllowed (starts : State → Prop) {Visible : Type}
    (view : Symbol → Visible) (word : List Visible) :
    ProjectsTo (machine.TraceAllowed read starts) view word ↔ machine.TraceAllowed (view ∘ read) starts word := by
  constructor
  · rintro ⟨full, ⟨state, seed, rfl | ⟨commands, reports⟩⟩, labels⟩
    · exact ⟨state, seed, .inl labels.symm⟩
    · exact ⟨state, seed, .inr ⟨commands, by rw [machine.wireTrace_map_read read, reports, labels]⟩⟩
  · rintro ⟨state, seed, rfl | ⟨commands, reports⟩⟩
    · exact ⟨[], ⟨state, seed, .inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨state, seed, .inr ⟨commands, rfl⟩⟩, (machine.wireTrace_map_read read view state commands).symm.trans reports⟩

private theorem wireTrace_append (state : State) (first rest : List (Fin inputs)) :
    machine.wireTrace read state (first ++ rest) =
      machine.wireTrace read state first ++ (machine.wireTrace read (machine.run state first) rest).tail := by
  induction first generalizing state with
  | nil => cases rest <;> rfl
  | cons command head ih =>
    exact congrArg (read state :: ·) (ih (machine.advance command state))

/-- A reachable prefix, a fixed transition, and an exit path certify all repetition counts. -/
theorem traceAllowed_pump (starts : State → Prop) (state : State) (reached : starts state)
    (enter leave : List (Fin inputs)) (cycle : Fin inputs)
    (lead : List Symbol) (pulse : Symbol) (exit : List Symbol)
    (entry : machine.wireTrace read state enter = lead ++ [pulse])
    (fixed : machine.advance cycle (machine.run state enter) = machine.run state enter)
    (reports : read (machine.run state enter) = pulse)
    (suffix : (machine.wireTrace read (machine.run state enter) leave).tail = exit) (extra : Nat) :
    machine.TraceAllowed read starts (lead ++ [pulse] ++ List.replicate extra pulse ++ exit) := by
  let pivot := machine.run state enter
  have remain (count : Nat) : machine.wireTrace read pivot (List.replicate count cycle ++ leave) =
      List.replicate count pulse ++ machine.wireTrace read pivot leave := by
    induction count with
    | zero => rfl
    | succ count ih =>
      change read pivot :: machine.wireTrace read (machine.advance cycle pivot) (List.replicate count cycle ++ leave) = _
      rw [fixed, reports, ih]
      rfl
  refine ⟨state, reached, .inr ⟨enter ++ (List.replicate extra cycle ++ leave), ?_⟩⟩
  rw [wireTrace_append, entry]
  change lead ++ [pulse] ++ (machine.wireTrace read pivot (List.replicate extra cycle ++ leave)).tail = _
  rw [remain]
  have begins : machine.wireTrace read pivot leave = pulse :: exit := by
    cases leave <;> simpa [wireTrace, pivot, reports] using congrArg (pulse :: ·) suffix
  rw [begins]
  have tail : (List.replicate extra pulse ++ pulse :: exit).tail = List.replicate extra pulse ++ exit := by
    cases extra with
    | zero => rfl
    | succ n =>
      change List.replicate n pulse ++ pulse :: exit = List.replicate (n + 1) pulse ++ exit
      rw [List.replicate_succ', List.append_assoc]
      rfl
  rw [tail]
  simp only [List.append_assoc]

private theorem wireTrace_take' (state : State) (commands : List (Fin inputs)) (n : Nat) :
    (machine.wireTrace read state commands).take (n + 1) = machine.wireTrace read state (commands.take n) := by
  induction n generalizing state commands with
  | zero => cases commands <;> rfl
  | succ n ih => cases commands <;> simp [wireTrace, List.take_succ_cons, ih]

private theorem traceAllowed_prefix (starts : State → Prop) {before after : List Symbol}
    (legal : machine.TraceAllowed read starts (before ++ after)) : machine.TraceAllowed read starts before := by
  obtain ⟨state, reached, empty | ⟨commands, reports⟩⟩ := legal
  · exact ⟨state, reached, .inl (List.append_eq_nil_iff.mp empty).1⟩
  · cases before with
    | nil => exact ⟨state, reached, .inl rfl⟩
    | cons x xs =>
      refine ⟨state, reached, .inr ⟨commands.take xs.length, ?_⟩⟩
      rw [← machine.wireTrace_take', reports]
      exact List.take_left (l₁ := x :: xs) (l₂ := after)

private theorem traceAllowed_drop (starts : State → Prop)
    (closed : ∀ s, starts s → ∀ u, starts (machine.advance u s))
    {first : Symbol} {tail : List Symbol} (legal : machine.TraceAllowed read starts (first :: tail)) :
    machine.TraceAllowed read starts tail := by
  obtain ⟨state, reached, empty | ⟨commands, reports⟩⟩ := legal
  · contradiction
  · cases commands with
    | nil => exact ⟨state, reached, .inl (List.cons.inj reports).2.symm⟩
    | cons u rest => exact ⟨_, closed state reached u, .inr ⟨rest, (List.cons.inj reports).2⟩⟩

theorem traceAllowed_factor (starts : State → Prop)
    (closed : ∀ s, starts s → ∀ u, starts (machine.advance u s))
    {factor word : List Symbol} (inside : factor <:+: word) (legal : machine.TraceAllowed read starts word) :
    machine.TraceAllowed read starts factor := by
  obtain ⟨left, right, rfl⟩ := inside
  rw [List.append_assoc] at legal
  induction left with
  | nil => exact machine.traceAllowed_prefix read starts legal
  | cons first rest ih => exact ih (machine.traceAllowed_drop read starts closed legal)

theorem traceAllowed_proper_factor (starts : State → Prop)
    (closed : ∀ s, starts s → ∀ u, starts (machine.advance u s))
    {first last : Symbol} {middle factor : List Symbol}
    (front : machine.TraceAllowed read starts (first :: middle))
    (back : machine.TraceAllowed read starts (middle ++ [last]))
    (inside : factor <:+: first :: middle ++ [last])
    (shorter : factor.length < (first :: middle ++ [last]).length) :
    machine.TraceAllowed read starts factor := by
  obtain ⟨left, right, split⟩ := inside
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
    exact machine.traceAllowed_factor read starts closed ⟨[], right.dropLast, shorterSplit⟩ front
  | cons head rest =>
    have remaining : rest ++ factor ++ right = middle ++ [last] := (List.cons.inj split).2
    exact machine.traceAllowed_factor read starts closed ⟨rest, right, remaining⟩ back

theorem trace_rejected_by_fibre [DecidableEq State] [DecidableEq Symbol]
    (starts : State → Prop) (candidates : List State) (first : Symbol) (rest : List Symbol)
    (covers : ∀ state, starts state → read state = first → state ∈ candidates)
    (noEnd : machine.wireEnds read candidates (first :: rest) = []) :
    ¬ machine.TraceAllowed read starts (first :: rest) := by
  rintro ⟨state, seed, empty | ⟨commands, reports⟩⟩
  · contradiction
  · have emits : read state = first := by cases commands <;> exact (List.cons.inj reports).1
    have endMember := (machine.mem_wireEnds read candidates _ (by simp) (machine.run state commands)).mpr
      ⟨state, covers state seed emits, commands, rfl, reports⟩
    rw [noEnd] at endMember
    exact List.not_mem_nil endMember

end CVLab.BoundaryMachine
