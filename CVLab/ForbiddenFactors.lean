import CVLab.WindowComposition

namespace CVLab.BoundaryMachine

variable {n inputs : Nat} {Output Symbol Visible : Type}
variable [DecidableEq Symbol] [DecidableEq Visible]
variable (source : BoundaryMachine (Fin n) (Fin inputs) Output) (signal : Fin n → Symbol)
variable (starts : List (Fin n)) (views : List (Symbol → Visible))

def MinimallyForbidden (language : List Symbol → Prop) (word : List Symbol) : Prop :=
  ¬ language word ∧ ∀ factor, factor <:+: word → factor.length < word.length → language factor

def CompleteWindows (bound : Nat) : Prop :=
  ∀ word, source.WireAllowed signal starts word ↔
    (∀ factor, factor <:+: word → factor.length ≤ bound → source.WireAllowed signal starts factor) ∧
    (∀ view ∈ views, source.WireAllowed (view ∘ signal) starts (word.map view))

omit [DecidableEq Symbol] in
private theorem exists_minimal_factor (language : List Symbol → Prop) (word : List Symbol) (illegal : ¬ language word) :
    ∃ factor, factor <:+: word ∧ MinimallyForbidden language factor := by
  have descend : ∀ length (w : List Symbol), w.length = length → ¬ language w →
      ∃ factor, factor <:+: w ∧ MinimallyForbidden language factor := by
    intro length
    induction length using Nat.strongRecOn with
    | ind length smaller =>
      intro w size bad
      classical
      by_cases more : ∃ x, x <:+: w ∧ x.length < length ∧ ¬ language x
      · obtain ⟨x, inside, shorter, rejected⟩ := more
        obtain ⟨factor, within, minimal⟩ := smaller x.length shorter x rfl rejected
        exact ⟨factor, within.trans inside, minimal⟩
      · refine ⟨w, List.infix_rfl, bad, fun factor inside short => ?_⟩
        exact Classical.byContradiction fun rejected => more ⟨factor, inside, size ▸ short, rejected⟩
  exact descend word.length word rfl illegal

/-- Windows and whole projections are complete exactly when their surviving minimal obstructions are short. -/
theorem window_projection_iff_minimal_bound (closed : ∀ s ∈ starts, ∀ u, source.advance u s ∈ starts) (bound : Nat) :
    source.CompleteWindows signal starts views bound ↔
    (∀ word, MinimallyForbidden (source.WireAllowed signal starts) word →
      (∀ view ∈ views, source.WireAllowed (view ∘ signal) starts (word.map view)) → word.length ≤ bound) := by
  constructor
  · intro precise word minimal kept
    apply Nat.le_of_not_gt
    intro tooLong
    apply minimal.1
    exact (precise word).mpr ⟨fun factor inside short => minimal.2 factor inside (Nat.lt_of_le_of_lt short tooLong), kept⟩
  · intro bounded word
    constructor
    · intro legal
      exact ⟨fun _ inside _ => source.wireAllowed_factor signal closed inside legal,
        fun view _ => source.wireAllowed_project signal starts view word legal⟩
    · rintro ⟨windows, checked⟩
      apply Classical.byContradiction
      intro rejected
      obtain ⟨factor, inside, minimal⟩ := exists_minimal_factor _ _ rejected
      have each (view : Symbol → Visible) (used : view ∈ views) :
          source.WireAllowed (view ∘ signal) starts (factor.map view) :=
        source.wireAllowed_factor (view ∘ signal) closed (inside.map view) (checked view used)
      exact minimal.1 (windows factor inside (bounded factor minimal each))

theorem completeWindows_mono (closed : ∀ s ∈ starts, ∀ u, source.advance u s ∈ starts)
    {moreViews : List (Symbol → Visible)} {small large : Nat}
    (includes : ∀ view ∈ views, view ∈ moreViews) (longer : small ≤ large)
    (complete : source.CompleteWindows signal starts views small) :
    source.CompleteWindows signal starts moreViews large := by
  apply (source.window_projection_iff_minimal_bound signal starts moreViews closed large).mpr
  intro word minimal retained
  exact Nat.le_trans ((source.window_projection_iff_minimal_bound signal starts views closed small).mp
    complete word minimal (fun view present => retained view (includes view present))) longer

/-- Each long minimal obstruction supplies a set of views that can reject it. Completeness is exactly coverage of these sets. -/
theorem completeWindows_iff_hits (closed : ∀ s ∈ starts, ∀ u, source.advance u s ∈ starts) (bound : Nat) :
    source.CompleteWindows signal starts views bound ↔
      ∀ word, MinimallyForbidden (source.WireAllowed signal starts) word → bound < word.length →
        ∃ view ∈ views, ¬ source.WireAllowed (view ∘ signal) starts (word.map view) := by
  rw [source.window_projection_iff_minimal_bound signal starts views closed]
  constructor
  · intro sufficient word minimal long
    apply Classical.byContradiction
    intro missed
    have kept (view : Symbol → Visible) (present : view ∈ views) :
        source.WireAllowed (view ∘ signal) starts (word.map view) :=
      Classical.byContradiction fun rejects => missed ⟨view, present, rejects⟩
    exact Nat.not_le_of_lt long (sufficient word minimal kept)
  · intro hits word minimal kept
    apply Nat.le_of_not_gt
    intro long
    obtain ⟨view, present, rejects⟩ := hits word minimal long
    exact rejects (kept view present)

theorem Encoding.reachable_completeWindows {m : Nat} {target : BoundaryMachine (Fin m) (Fin inputs) Output}
    (encoding : source.Encoding target) (read : Output → Symbol) (seeds : List (Fin n)) (bound : Nat) :
    target.CompleteWindows (read ∘ target.emit) (target.reachableStates (seeds.map encoding.encode)) views bound ↔
      source.CompleteWindows (read ∘ source.emit) (source.reachableStates seeds) views bound := by
  have full (word : List Symbol) := encoding.reachable_wire_language read seeds word
  have projected (view : Symbol → Visible) (word : List Visible) :
      target.WireAllowed (view ∘ read ∘ target.emit) (target.reachableStates (seeds.map encoding.encode)) word ↔
        source.WireAllowed (view ∘ read ∘ source.emit) (source.reachableStates seeds) word :=
    encoding.reachable_wire_language (view ∘ read) seeds word
  simp only [CompleteWindows, full, projected]

theorem minimallyForbidden_snoc_iff (closed : ∀ s ∈ starts, ∀ u, source.advance u s ∈ starts)
    (firstPart : List Symbol) (last : Symbol) :
    MinimallyForbidden (source.WireAllowed signal starts) (firstPart ++ [last]) ↔
      source.WireAllowed signal starts firstPart ∧
        ¬ source.WireAllowed signal starts (firstPart ++ [last]) ∧
        source.WireAllowed signal starts (firstPart ++ [last]).tail := by
  constructor
  · rintro ⟨rejected, proper⟩
    refine ⟨proper _ (List.prefix_append _ _).isInfix (by simp), rejected, ?_⟩
    cases firstPart with
    | nil => exact proper [] List.nil_infix (by simp)
    | cons first middle => exact proper _ (List.suffix_cons first _).isInfix (by simp)
  · rintro ⟨accepted, rejected, tail⟩
    refine ⟨rejected, ?_⟩
    intro factor inWord short
    cases firstPart with
    | nil =>
      have empty : factor = [] := List.length_eq_zero_iff.mp (by simpa using short)
      simpa only [empty] using accepted
    | cons first middle =>
      exact source.wireAllowed_proper_factor signal closed accepted tail inWord short

structure ForbiddenMonitorState (n : Nat) (Symbol : Type) where
  whole : WindowMonitorState n Symbol
  tail : PackedObserverState n
  deriving DecidableEq

def initialForbiddenMonitor (n : Nat) (views : List (Symbol → Visible)) : ForbiddenMonitorState n Symbol :=
  ⟨initialMonitor n views, observerInitial n⟩

@[nospecialize] def forbiddenMonitor : BoundaryMachine (ForbiddenMonitorState n Symbol) Symbol Bool where
  emit state := (source.windowMonitor signal starts views).emit state.whole
  advance letter state := ⟨(source.windowMonitor signal starts views).advance letter state.whole,
    if state.whole.previous.isSome then (source.packedObserver signal starts).advance letter state.tail else state.tail⟩

theorem forbiddenMonitor_run (word : List Symbol) :
    let state := (source.forbiddenMonitor signal starts views).run (initialForbiddenMonitor n views) word
    state.whole = (source.windowMonitor signal starts views).run (initialMonitor n views) word ∧
    state.tail = (source.packedObserver signal starts).run (observerInitial n) word.tail := by
  dsimp only
  induction word using append_induction with
  | base => exact ⟨rfl, rfl⟩
  | step word letter ih =>
    rw [(source.forbiddenMonitor signal starts views).run_append, (source.windowMonitor signal starts views).run_append]
    constructor
    · change (source.windowMonitor signal starts views).advance letter
        ((source.forbiddenMonitor signal starts views).run (initialForbiddenMonitor n views) word).whole = _
      rw [ih.1]
      rfl
    · change (if ((source.forbiddenMonitor signal starts views).run (initialForbiddenMonitor n views) word).whole.previous.isSome
        then (source.packedObserver signal starts).advance letter
          ((source.forbiddenMonitor signal starts views).run (initialForbiddenMonitor n views) word).tail
        else ((source.forbiddenMonitor signal starts views).run (initialForbiddenMonitor n views) word).tail) = _
      rw [ih.1, (source.monitor_run signal starts views word).1, ih.2]
      cases word with
      | nil => rfl
      | cons head tail =>
        have present : (head :: tail).getLast?.isSome := by simp
        rw [if_pos present]
        exact ((source.packedObserver signal starts).run_append (observerInitial n) tail [letter]).symm

theorem forbiddenMonitor_accepts (word : List Symbol) :
    let machine := source.forbiddenMonitor signal starts views
    machine.emit (machine.run (initialForbiddenMonitor n views) word) = true ↔ source.WireAllowed signal starts word := by
  have run := (source.forbiddenMonitor_run signal starts views word).1
  dsimp only
  change (source.packedObserver signal starts).emit
    ((source.forbiddenMonitor signal starts views).run (initialForbiddenMonitor n views) word).whole.joint = true ↔ _
  rw [run, (source.monitor_run signal starts views word).2.1]
  exact source.packedObserver_correct signal starts word

@[nospecialize] def keepsViews (flags : List Bool) (state : ForbiddenMonitorState n Symbol) : Bool :=
  ((views.zipWith (fun view code => (source.packedObserver (view ∘ signal) starts).emit code) state.whole.projections).zipWith
    (fun accepted selected => !selected || accepted) flags).all id

def selectedViews (views : List (Symbol → Visible)) (flags : List Bool) : List (Symbol → Visible) :=
  ((views.zip flags).filter fun entry => entry.2).map Prod.fst

theorem keepsViews_correct (flags : List Bool) (word : List Symbol) :
    let state := (source.forbiddenMonitor signal starts views).run (initialForbiddenMonitor n views) word
    source.keepsViews signal starts views flags state = true ↔
      ∀ view ∈ selectedViews views flags, source.WireAllowed (view ∘ signal) starts (word.map view) := by
  dsimp only [keepsViews]
  rw [(source.forbiddenMonitor_run signal starts views word).1, (source.monitor_run signal starts views word).2.2,
    List.zipWith_map_right, List.zipWith_self, List.zipWith_map_left]
  induction views generalizing flags with
  | nil => simp [selectedViews]
  | cons view views ih =>
    cases flags with
    | nil => simp [selectedViews]
    | cons selected rest =>
      cases selected
      · simp [selectedViews] at ih ⊢
        exact ih rest
      · simp [selectedViews, List.all, source.packedObserver_correct (view ∘ signal) starts (word.map view), ih rest]

def eligibleFailure (flags : List Bool) (state : ForbiddenMonitorState n Symbol) : Bool :=
  !(source.forbiddenMonitor signal starts views).emit state &&
    (source.packedObserver signal starts).emit state.tail && source.keepsViews signal starts views flags state

theorem eligibleFailure_iff (closed : ∀ s ∈ starts, ∀ u, source.advance u s ∈ starts)
    (flags : List Bool) (word : List Symbol) (letter : Symbol) (prefixLegal : source.WireAllowed signal starts word) :
    let next := (source.forbiddenMonitor signal starts views).run (initialForbiddenMonitor n views) (word ++ [letter])
    source.eligibleFailure signal starts views flags next = true ↔
      MinimallyForbidden (source.WireAllowed signal starts) (word ++ [letter]) ∧
        ∀ view ∈ selectedViews views flags, source.WireAllowed (view ∘ signal) starts ((word ++ [letter]).map view) := by
  dsimp only
  have notReport : ∀ b : Bool, (!b) = true ↔ ¬ b = true := by decide
  simp only [eligibleFailure, Bool.and_eq_true, notReport, source.forbiddenMonitor_accepts,
    (source.forbiddenMonitor_run signal starts views (word ++ [letter])).2,
    source.packedObserver_correct signal starts, source.keepsViews_correct, source.minimallyForbidden_snoc_iff signal starts closed,
    prefixLegal, true_and]

end CVLab.BoundaryMachine
