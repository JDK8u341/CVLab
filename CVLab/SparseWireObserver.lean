import CVLab.SparseWindows
import CVLab.ReachCertificate

namespace CVLab.BoundaryMachine

variable {State Symbol Output : Type} {inputs : Nat}
private def wireInsert (before : State → State → Bool) (state : State) : List State → List State
  | [] => [state]
  | head :: tail =>
    if before state head then state :: head :: tail else head :: wireInsert before state tail

private theorem mem_wireInsert (before : State → State → Bool) (query state : State) (states : List State) :
    query ∈ wireInsert before state states ↔ query = state ∨ query ∈ states := by
  induction states with
  | nil => simp [wireInsert]
  | cons head tail ih =>
    by_cases ordered : before state head = true
    · simp [wireInsert, ordered]
    · simp only [wireInsert, ordered, Bool.false_eq_true, if_false, List.mem_cons, ih]
      exact or_left_comm

private def wireSort (before : State → State → Bool) : List State → List State
  | [] => []
  | state :: states => wireInsert before state (wireSort before states)

private theorem mem_wireSort (before : State → State → Bool) (query : State) (states : List State) :
    query ∈ wireSort before states ↔ query ∈ states := by
  induction states with
  | nil => rfl
  | cons state states ih => simp only [wireSort, mem_wireInsert, ih, List.mem_cons]

variable (machine : BoundaryMachine State (Fin inputs) Output) [DecidableEq State] [DecidableEq Symbol]
variable (read : State → Symbol) (starts : List State) (order : State → State → Bool)

@[nospecialize] def orderedWireObserver : BoundaryMachine (Option (List State)) Symbol Bool where
  emit := (machine.wireRecognizer read starts).emit
  advance symbol pool := ((machine.wireRecognizer read starts).advance symbol pool).map (wireSort order)

private def sameWireCandidates : Option (List State) → Option (List State) → Prop
  | none, none => True
  | some a, some b => ∀ state, state ∈ a ↔ state ∈ b
  | _, _ => False

private theorem sameCandidates_step (symbol : Symbol) (a b : Option (List State))
    (same : sameWireCandidates a b) :
    sameWireCandidates ((machine.orderedWireObserver read starts order).advance symbol a)
      ((machine.wireRecognizer read starts).advance symbol b) := by
  cases a with
  | none =>
    cases b with
    | none => intro state; exact mem_wireSort _ _ _
    | some xs => contradiction
  | some xs =>
    cases b with
    | none => contradiction
    | some ys =>
      intro state
      change state ∈ wireSort order (machine.wireFollow read xs symbol) ↔ state ∈ machine.wireFollow read ys symbol
      change ∀ s, s ∈ xs ↔ s ∈ ys at same
      simp only [mem_wireSort, machine.mem_wireFollow, same]

private theorem sameCandidates_report (a b : Option (List State)) (same : sameWireCandidates a b) :
    (machine.orderedWireObserver read starts order).emit a = (machine.wireRecognizer read starts).emit b := by
  cases a with
  | none => cases b <;> first | rfl | contradiction
  | some xs =>
    cases b with
    | none => contradiction
    | some ys =>
      change Bool.not xs.isEmpty = Bool.not ys.isEmpty
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.isEmpty_iff]
      change ∀ state, state ∈ xs ↔ state ∈ ys at same
      constructor
      · rintro rfl
        exact List.eq_nil_iff_forall_not_mem.mpr fun state found => List.not_mem_nil ((same state).mpr found)
      · rintro rfl
        exact List.eq_nil_iff_forall_not_mem.mpr fun state found => List.not_mem_nil ((same state).mp found)

theorem orderedWireObserver_correct (word : List Symbol) :
    let observer := machine.orderedWireObserver read starts order
    observer.emit (observer.run none word) = true ↔ machine.WireAllowed read starts word := by
  let new := machine.orderedWireObserver read starts order
  let old := machine.wireRecognizer read starts
  have runs (a b : Option (List State)) (same : sameWireCandidates a b) :
      sameWireCandidates (new.run a word) (old.run b word) := by
    induction word generalizing a b with
    | nil => exact same
    | cons symbol rest ih => exact ih _ _ (machine.sameCandidates_step read starts order symbol a b same)
  have reports := machine.sameCandidates_report read starts order _ _ (runs none none trivial)
  change new.emit (new.run none word) = old.emit (old.run none word) at reports
  change new.emit (new.run none word) = true ↔ _
  rw [reports]
  exact machine.wireRecognizer_correct read starts word

@[nospecialize] def sparseWireLetters (pool : Option (List State)) : List Symbol :=
  match pool with
  | none => starts.map read
  | some states =>
    states.flatMap fun state => (List.finRange inputs).map fun command => read (machine.advance command state)

theorem sparseWireLetters_covers (pool : Option (List State)) (symbol : Symbol)
    (accepted : (machine.orderedWireObserver read starts order).emit
      ((machine.orderedWireObserver read starts order).advance symbol pool) = true) :
    symbol ∈ machine.sparseWireLetters read starts pool := by
  cases pool with
  | none =>
    change Bool.not (wireSort order (starts.filter fun state => decide (read state = symbol))).isEmpty = true at accepted
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at accepted
    obtain ⟨witness, present⟩ := List.exists_mem_of_ne_nil _ accepted
    obtain ⟨start, reads⟩ := List.mem_filter.mp ((mem_wireSort _ _ _).mp present)
    exact List.mem_map.mpr ⟨witness, start, of_decide_eq_true reads⟩
  | some known =>
    change Bool.not (wireSort order (machine.wireFollow read known symbol)).isEmpty = true at accepted
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at accepted
    obtain ⟨witness, present⟩ := List.exists_mem_of_ne_nil _ accepted
    obtain ⟨⟨state, reachable, command, same⟩, reads⟩ :=
      (machine.mem_wireFollow read known symbol witness).mp ((mem_wireSort _ _ _).mp present)
    exact List.mem_flatMap.mpr ⟨state, reachable, List.mem_map.mpr ⟨command, mem_finRange _, same ▸ reads⟩⟩

theorem traceAllowed_of_list (word : List Symbol) :
    machine.TraceAllowed read (· ∈ starts) word ↔ machine.WireAllowed read starts word := by
  cases word with
  | nil =>
    constructor
    · rintro ⟨state, present, _⟩ empty
      have eq : starts = [] := empty
      rw [eq] at present
      exact List.not_mem_nil present
    · intro nonempty
      obtain ⟨state, present⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨state, present, .inl rfl⟩
  | cons first rest =>
    rw [machine.wireAllowed_iff_trace read starts _ (by simp)]
    constructor
    · rintro ⟨state, seed, empty | witness⟩
      · contradiction
      · exact ⟨state, seed, witness⟩
    · rintro ⟨state, seed, witness⟩
      exact ⟨state, seed, .inr witness⟩

/-- Exact sorted observers and sparse follower labels instantiate the catalogue theorem for a physical machine. -/
theorem complete_of_sparse_wire_check {Visible : Type} [DecidableEq Visible] (view : Symbol → Visible)
    (closed : ∀ state ∈ starts, ∀ command, machine.advance command state ∈ starts)
    (catalogue : Array (SparseWindowNode (Option (List State)) (Option (List State))))
    (locate : SparseWindowNode (Option (List State)) (Option (List State)) → Option Nat)
    (bound : Nat) (positive : 0 < bound)
    (roots : checkSparseWindowRoots (machine.orderedWireObserver read starts order)
      (machine.orderedWireObserver (view ∘ read) starts order) view
      (machine.sparseWireLetters read starts) catalogue locate bound none none = true)
    (rows : checkSparseWindowRows (machine.orderedWireObserver read starts order)
      (machine.orderedWireObserver (view ∘ read) starts order) view
      (machine.sparseWireLetters read starts) catalogue locate = true) :
    WindowComplete (machine.TraceAllowed read (· ∈ starts)) [view] bound := by
  apply sparseWindow_complete (machine.orderedWireObserver read starts order)
    (machine.orderedWireObserver (view ∘ read) starts order) view (machine.sparseWireLetters read starts)
      none none _ (fun a w part legal => machine.traceAllowed_factor read _ closed part legal) _ _
      (machine.sparseWireLetters_covers read starts order) catalogue locate bound positive roots rows
  · intro word
    exact (machine.orderedWireObserver_correct read starts order word).trans (machine.traceAllowed_of_list read starts word).symm
  · intro word
    exact (machine.orderedWireObserver_correct (view ∘ read) starts order word).trans
      ((machine.traceAllowed_of_list (view ∘ read) starts word).symm.trans
        (machine.projectsTo_iff_traceAllowed read (· ∈ starts) view word).symm)

theorem complete_of_sparse_reach_check {Visible : Type} [DecidableEq Visible] (view : Symbol → Visible)
    (seeds : List State) (table : Array (ReachCertificateRow State (Fin inputs)))
    (lookup : State → Option Nat) (reachable : machine.checkReachCertificate seeds table lookup = true)
    (catalogue : Array (SparseWindowNode (Option (List State)) (Option (List State))))
    (locate : SparseWindowNode (Option (List State)) (Option (List State)) → Option Nat)
    (bound : Nat) (positive : 0 < bound)
    (roots :
      let states := table.toList.map ReachCertificateRow.state
      checkSparseWindowRoots (machine.orderedWireObserver read states order)
        (machine.orderedWireObserver (view ∘ read) states order) view
        (machine.sparseWireLetters read states) catalogue locate bound none none = true)
    (rows :
      let states := table.toList.map ReachCertificateRow.state
      checkSparseWindowRows (machine.orderedWireObserver read states order)
        (machine.orderedWireObserver (view ∘ read) states order) view
        (machine.sparseWireLetters read states) catalogue locate = true) :
    WindowComplete (machine.TraceAllowed read (machine.ReachFrom seeds)) [view] bound := by
  let states := table.toList.map ReachCertificateRow.state
  have exactState (state : State) : state ∈ states ↔ machine.ReachFrom seeds state :=
    machine.reachCertificate_exact seeds table lookup reachable state
  have closed (state : State) (found : state ∈ states) (command : Fin inputs) :
      machine.advance command state ∈ states :=
    (exactState _).mpr (reachFrom_next ((exactState state).mp found) command)
  have predicates : (· ∈ states) = machine.ReachFrom seeds := funext (fun state => propext (exactState state))
  rw [← predicates]
  exact machine.complete_of_sparse_wire_check read states order view closed catalogue locate bound positive roots rows

end CVLab.BoundaryMachine
