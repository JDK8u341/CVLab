import CVLab.PackedWireLanguage

namespace CVLab.BoundaryMachine

variable {n inputs symbols : Nat} {Output Symbol Visible : Type}

structure WindowMonitorState (n : Nat) (Symbol : Type) where
  previous : Option Symbol
  joint : PackedObserverState n
  projections : List (PackedObserverState n)
  deriving DecidableEq

def initialMonitor (n : Nat) (views : List (Symbol → Visible)) : WindowMonitorState n Symbol :=
  ⟨none, observerInitial n, views.map fun _ => observerInitial n⟩

variable [DecidableEq Symbol] [DecidableEq Visible]
variable (source : BoundaryMachine (Fin n) (Fin inputs) Output) (signal : Fin n → Symbol)
variable (starts : List (Fin n)) (views : List (Symbol → Visible))

@[nospecialize] def windowMonitor : BoundaryMachine (WindowMonitorState n Symbol) Symbol Bool where
  emit state := (source.packedObserver signal starts).emit state.joint
  advance symbol state :=
    ⟨some symbol, (source.packedObserver signal starts).advance symbol state.joint,
      views.zipWith (fun view code => (source.packedObserver (view ∘ signal) starts).advance (view symbol) code)
        state.projections⟩

@[nospecialize] def monitorAcceptsViews (state : WindowMonitorState n Symbol) : Bool :=
  (views.zipWith (fun view code => (source.packedObserver (view ∘ signal) starts).emit code) state.projections).all id

private theorem append_induction {α : Type} {P : List α → Prop} (base : P [])
    (step : ∀ xs x, P xs → P (xs ++ [x])) (xs : List α) : P xs := by
  have reversed : ∀ rev : List α, P rev.reverse := by
    intro rev
    induction rev with
    | nil => exact base
    | cons h t ih => simpa only [List.reverse_cons] using step _ h ih
  simpa only [List.reverse_reverse] using reversed xs.reverse

private theorem monitor_run (word : List Symbol) :
    let monitor := source.windowMonitor signal starts views
    let state := monitor.run (initialMonitor n views) word
    state.previous = word.getLast? ∧
    state.joint = (source.packedObserver signal starts).run (observerInitial n) word ∧
    state.projections = views.map (fun view =>
      (source.packedObserver (view ∘ signal) starts).run (observerInitial n) (word.map view)) := by
  dsimp only
  induction word using append_induction with
  | base => exact ⟨rfl, rfl, rfl⟩
  | step word symbol ih =>
    rw [(source.windowMonitor signal starts views).run_append, (source.packedObserver signal starts).run_append]
    refine ⟨by simp [run, windowMonitor], ?_, ?_⟩
    · change (source.packedObserver signal starts).advance symbol
        ((source.windowMonitor signal starts views).run (initialMonitor n views) word).joint = _
      rw [ih.2.1]
      rfl
    · change views.zipWith (fun view code => (source.packedObserver (view ∘ signal) starts).advance (view symbol) code)
        ((source.windowMonitor signal starts views).run (initialMonitor n views) word).projections = _
      rw [ih.2.2, List.zipWith_map_right, List.zipWith_self]
      apply List.map_congr_left
      intro view _
      simp only [List.map_append, List.map_cons, List.map_nil]
      exact ((source.packedObserver (view ∘ signal) starts).run_append (observerInitial n) (word.map view) [view symbol]).symm

private theorem monitor_accepts_views (word : List Symbol) :
    source.monitorAcceptsViews signal starts views ((source.windowMonitor signal starts views).run (initialMonitor n views) word) = true ↔
      ∀ view ∈ views, source.WireAllowed (view ∘ signal) starts (word.map view) := by
  unfold monitorAcceptsViews
  rw [(source.monitor_run signal starts views word).2.2, List.zipWith_map_right, List.zipWith_self]
  simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, id_eq]
  constructor <;> intro checked view member
  · exact (source.packedObserver_correct (view ∘ signal) starts (word.map view)).mp (checked view member)
  · exact (source.packedObserver_correct (view ∘ signal) starts (word.map view)).mpr (checked view member)

def PassesWindows (valid : Option Symbol → Symbol → Bool) (word : List Symbol) : Prop :=
  ∀ before symbol after, word = before ++ symbol :: after → valid before.getLast? symbol = true

/-- A closed finite list of monitor states certifies the sufficiency of the specified views and short windows. -/
theorem monitor_certifies (closed : ∀ s ∈ starts, ∀ u, source.advance u s ∈ starts)
    (valid : Option Symbol → Symbol → Bool) (catalogue : List (WindowMonitorState n Symbol))
    (initial : initialMonitor n views ∈ catalogue)
    (safe : ∀ state ∈ catalogue, (source.windowMonitor signal starts views).emit state = true)
    (moves : ∀ state ∈ catalogue, ∀ symbol, valid state.previous symbol = true →
      source.monitorAcceptsViews signal starts views ((source.windowMonitor signal starts views).advance symbol state) = true →
      (source.windowMonitor signal starts views).advance symbol state ∈ catalogue)
    (word : List Symbol) (windows : PassesWindows valid word)
    (observed : ∀ view ∈ views, source.WireAllowed (view ∘ signal) starts (word.map view)) :
    source.WireAllowed signal starts word := by
  let monitor := source.windowMonitor signal starts views
  have checked : monitor.run (initialMonitor n views) word ∈ catalogue := by
    induction word using append_induction with
    | base => exact initial
    | step word symbol ih =>
      have smaller : PassesWindows valid word := by
        intro before read after split
        apply windows before read (after ++ [symbol])
        simp [split, List.append_assoc]
      have previousViews (view : Symbol → Visible) (used : view ∈ views) :
          source.WireAllowed (view ∘ signal) starts (word.map view) := by
        apply source.wireAllowed_factor (view ∘ signal) closed ?_ (observed view used)
        rw [List.map_append]
        exact (List.prefix_append _ _).isInfix
      rw [monitor.run_append]
      apply moves _ (ih smaller previousViews) symbol
      · rw [(source.monitor_run signal starts views word).1]
        exact windows word symbol [] rfl
      · have reports := (source.monitor_accepts_views signal starts views (word ++ [symbol])).mpr observed
        change source.monitorAcceptsViews signal starts views (monitor.run (initialMonitor n views) (word ++ [symbol])) = true at reports
        rw [monitor.run_append] at reports
        exact reports
  have report := safe _ checked
  change (source.packedObserver signal starts).emit (monitor.run (initialMonitor n views) word).joint = true at report
  rw [(source.monitor_run signal starts views word).2.1] at report
  exact (source.packedObserver_correct signal starts word).mp report

section Masks

variable (labels : Fin n → Fin symbols)

def windowSymbols (previous : Option (Fin symbols)) : List (Fin symbols) :=
  match previous with
  | none => starts.map labels
  | some last => (starts.filter fun s => decide (labels s = last)).flatMap
      fun s => (List.finRange inputs).map fun u => labels (source.advance u s)

def windowMask (previous : Option (Fin symbols)) : Nat := packStateSet (source.windowSymbols starts labels previous)

theorem windowMask_correct (previous : Option (Fin symbols)) (symbol : Fin symbols) :
    (source.windowMask starts labels previous).testBit symbol.val = true ↔
      source.WireAllowed labels starts (previous.toList ++ [symbol]) := by
  have membership (list : List (Fin symbols)) :
      (packStateSet list).testBit symbol.val = true ↔ symbol ∈ list := by
    rw [packStateSet_bit]
    exact ⟨fun ⟨s, member, equal⟩ => Fin.ext equal ▸ member, fun member => ⟨symbol, member, rfl⟩⟩
  have nonempty {α : Type} (list : List α) : list ≠ [] ↔ ∃ s, s ∈ list := by
    refine ⟨List.exists_mem_of_ne_nil _, ?_⟩
    rintro ⟨s, present⟩ empty
    rw [empty] at present
    exact List.not_mem_nil present
  unfold windowMask WireAllowed
  rw [membership, nonempty]
  cases previous with
  | none => simp [windowSymbols, wireEnds, List.mem_filter]
  | some last =>
    simp only [windowSymbols, List.mem_flatMap, List.mem_map, mem_finRange, true_and, List.mem_filter, decide_eq_true_eq,
      Option.toList_some, List.cons_append, List.nil_append, wireEnds, List.foldl_cons, List.foldl_nil, source.mem_wireFollow]
    constructor
    · rintro ⟨s, ⟨present, label⟩, u, reads⟩
      exact ⟨source.advance u s, ⟨⟨s, ⟨present, label⟩, u, rfl⟩, reads⟩⟩
    · rintro ⟨t, ⟨⟨s, present, u, rfl⟩, label⟩⟩
      exact ⟨s, present, u, label⟩

end Masks

@[nospecialize] def verifyWindowMonitor (alphabet : List Symbol) (valid : Option Symbol → Symbol → Bool)
    (catalogue : List (WindowMonitorState n Symbol)) : Bool :=
  let monitor := source.windowMonitor signal starts views
  decide (initialMonitor n views ∈ catalogue) && catalogue.all fun state =>
    monitor.emit state && alphabet.all fun symbol =>
      if valid state.previous symbol then
        let move := monitor.advance symbol state
        !source.monitorAcceptsViews signal starts views move || decide (move ∈ catalogue)
      else true

theorem wireAllowed_project (view : Symbol → Visible) (word : List Symbol)
    (allowed : source.WireAllowed signal starts word) : source.WireAllowed (view ∘ signal) starts (word.map view) := by
  cases word with
  | nil => exact allowed
  | cons first rest =>
    obtain ⟨state, present, controls, trace⟩ := (source.wireAllowed_iff_trace signal starts _ (by simp)).mp allowed
    have projected (s : Fin n) (commands : List (Fin inputs)) :
        source.wireTrace (view ∘ signal) s commands = (source.wireTrace signal s commands).map view := by
      induction commands generalizing s with
      | nil => rfl
      | cons cmd tail ih => simp only [wireTrace, Function.comp_apply, List.map_cons, ih]
    exact (source.wireAllowed_iff_trace (view ∘ signal) starts _ (by simp)).mpr
      ⟨state, present, controls, (projected state controls).trans (congrArg (List.map view) trace)⟩

theorem verified_window_composition (closed : ∀ s ∈ starts, ∀ u, source.advance u s ∈ starts)
    (alphabet : List Symbol) (covers : ∀ symbol, symbol ∈ alphabet) (valid : Option Symbol → Symbol → Bool)
    (gate : ∀ previous symbol, valid previous symbol = true ↔ source.WireAllowed signal starts (previous.toList ++ [symbol]))
    (catalogue : List (WindowMonitorState n Symbol))
    (checked : source.verifyWindowMonitor signal starts views alphabet valid catalogue = true) (word : List Symbol) :
    source.WireAllowed signal starts word ↔
      (∀ factor, factor <:+: word → factor.length ≤ 2 → source.WireAllowed signal starts factor) ∧
        ∀ view ∈ views, source.WireAllowed (view ∘ signal) starts (word.map view) := by
  constructor
  · intro legal
    exact ⟨fun _ contained _ => source.wireAllowed_factor signal closed contained legal,
      fun view _ => source.wireAllowed_project signal starts view word legal⟩
  · rintro ⟨windows, projected⟩
    simp only [verifyWindowMonitor, Bool.and_eq_true] at checked
    apply source.monitor_certifies signal starts views closed valid catalogue (of_decide_eq_true checked.1)
      ?_ ?_ word ?_ projected
    · intro state member
      have details := List.all_eq_true.mp checked.2 state member
      rw [Bool.and_eq_true] at details
      exact details.1
    · intro state member symbol window viewsLegal
      have details := List.all_eq_true.mp checked.2 state member
      rw [Bool.and_eq_true] at details
      have next := List.all_eq_true.mp details.2 symbol (covers symbol)
      simp only [window, if_true, viewsLegal, Bool.not_true, Bool.false_or] at next
      exact of_decide_eq_true next
    · intro before symbol after wordShape
      apply (gate ..).mpr
      apply windows
      · rcases List.eq_nil_or_concat before with rfl | ⟨firstPart, previous, rfl⟩
        · exact ⟨[], after, wordShape.symm⟩
        · exact ⟨firstPart, after, by simpa [List.concat_eq_append, List.append_assoc] using wordShape.symm⟩
      · cases before.getLast? <;> simp

end CVLab.BoundaryMachine
