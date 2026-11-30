import CVLab.ForbiddenFactors

namespace CVLab.BoundaryMachine

variable {n inputs : Nat} {Output Symbol Visible : Type}
variable [DecidableEq Symbol] [DecidableEq Visible]
variable (source : BoundaryMachine (Fin n) (Fin inputs) Output) (signal : Fin n → Symbol)
variable (starts : List (Fin n)) (views : List (Symbol → Visible))

structure ForbiddenBoundEntry (n : Nat) (Symbol : Type) where
  state : ForbiddenMonitorState n Symbol
  budget : Option Nat
  deriving DecidableEq

private def stepBudget (prior next : Option Nat) : Bool :=
  match next with
  | none => true
  | some next => match prior with
    | none => false
    | some prior => decide (next < prior)

private theorem stepBudget_some (prior : Option Nat) (remaining : Nat) (checked : stepBudget prior (some remaining) = true) :
    ∃ priorValue, prior = some priorValue ∧ remaining < priorValue := by
  cases prior with
  | none => simp [stepBudget] at checked
  | some prior => exact ⟨prior, rfl, of_decide_eq_true checked⟩

private def rootBudget (bound : Nat) (budget : Option Nat) : Bool :=
  match budget with
  | none => true
  | some budget => decide (budget ≤ bound)

private def rankEntry (catalogue : List (ForbiddenBoundEntry n Symbol)) (s : ForbiddenMonitorState n Symbol) :
    Option (ForbiddenBoundEntry n Symbol) := catalogue.find? fun entry => decide (entry.state = s)

@[nospecialize] def verifyForbiddenBound (alphabet : List Symbol) (flags : List Bool) (bound : Nat) (initialBudget : Option Nat)
    (catalogue : List (ForbiddenBoundEntry n Symbol)) : Bool :=
  let monitor := source.forbiddenMonitor signal starts views
  (decide ((⟨initialForbiddenMonitor n views, initialBudget⟩ : ForbiddenBoundEntry n Symbol) ∈ catalogue) &&
    rootBudget bound initialBudget) &&
  catalogue.all fun entry => monitor.emit entry.state && alphabet.all fun letter =>
    let next := monitor.advance letter entry.state
    if monitor.emit next then
      match rankEntry catalogue next with
      | some nextEntry => stepBudget entry.budget nextEntry.budget
      | none => false
    else if source.eligibleFailure signal starts views flags next then stepBudget entry.budget (some 0) else true

/-- A finite bound holds for every surviving minimal forbidden word, including inputs longer than the catalogue. -/
theorem verified_forbidden_bound (closed : ∀ s ∈ starts, ∀ u, source.advance u s ∈ starts)
    (alphabet : List Symbol) (covers : ∀ s, s ∈ alphabet) (flags : List Bool) (bound : Nat) (initialBudget : Option Nat)
    (catalogue : List (ForbiddenBoundEntry n Symbol))
    (checked : source.verifyForbiddenBound signal starts views alphabet flags bound initialBudget catalogue = true) :
    ∀ word, MinimallyForbidden (source.WireAllowed signal starts) word →
      (∀ view ∈ selectedViews views flags, source.WireAllowed (view ∘ signal) starts (word.map view)) → word.length ≤ bound := by
  let monitor := source.forbiddenMonitor signal starts views
  simp only [verifyForbiddenBound, Bool.and_eq_true] at checked
  let root : ForbiddenBoundEntry n Symbol := ⟨initialForbiddenMonitor n views, initialBudget⟩
  have rootMember : root ∈ catalogue := of_decide_eq_true checked.1.1
  have rootLegal : source.WireAllowed signal starts [] := by
    have included := List.all_eq_true.mp checked.2 root rootMember
    rw [Bool.and_eq_true] at included
    exact (source.forbiddenMonitor_accepts signal starts views []).mp included.1
  have checkNext (entry : ForbiddenBoundEntry n Symbol) (member : entry ∈ catalogue) (letter : Symbol) :
      let next := monitor.advance letter entry.state
      (if monitor.emit next then
        match rankEntry catalogue next with
        | some nextEntry => stepBudget entry.budget nextEntry.budget
        | none => false
      else if source.eligibleFailure signal starts views flags next then stepBudget entry.budget (some 0) else true) = true := by
    have row := List.all_eq_true.mp checked.2 entry member
    rw [Bool.and_eq_true] at row
    exact List.all_eq_true.mp row.2 letter (covers letter)
  have onPrefix (word : List Symbol) (allowed : source.WireAllowed signal starts word) :
      ∃ entry ∈ catalogue, entry.state = monitor.run (initialForbiddenMonitor n views) word ∧
        ∀ remaining, entry.budget = some remaining → ∃ top, initialBudget = some top ∧ word.length + remaining ≤ top := by
    induction word using append_induction with
    | base => exact ⟨root, rootMember, rfl, fun remaining eq => ⟨remaining, eq, by simp⟩⟩
    | step word letter ih =>
      have prefixLegal := source.wireAllowed_factor signal closed (List.prefix_append word [letter]).isInfix allowed
      obtain ⟨entry, member, stateEq, track⟩ := ih prefixLegal
      let next := monitor.advance letter entry.state
      have live : monitor.emit next = true := by
        have accepts := (source.forbiddenMonitor_accepts signal starts views (word ++ [letter])).mpr allowed
        change monitor.emit (monitor.run (initialForbiddenMonitor n views) (word ++ [letter])) = true at accepts
        rwa [monitor.run_append, ← stateEq] at accepts
      have row := checkNext entry member letter
      change (if monitor.emit next then
        match rankEntry catalogue next with
        | some nextEntry => stepBudget entry.budget nextEntry.budget
        | none => false
      else if source.eligibleFailure signal starts views flags next then stepBudget entry.budget (some 0) else true) = true at row
      rw [if_pos live] at row
      cases found : rankEntry catalogue next with
      | none => rw [found] at row; contradiction
      | some child =>
        rw [found] at row
        have present : child ∈ catalogue := List.mem_of_find?_eq_some found
        have same : child.state = next := by
          unfold rankEntry at found
          exact of_decide_eq_true (List.find?_some (p := fun (e : ForbiddenBoundEntry n Symbol) => decide (e.state = next)) found)
        refine ⟨child, present, ?_, fun remaining eq => ?_⟩
        · rw [same, monitor.run_append, ← stateEq]
          rfl
        · obtain ⟨prior, priorEq, decreases⟩ := stepBudget_some entry.budget remaining (eq ▸ row)
          obtain ⟨top, topEq, length⟩ := track prior priorEq
          exact ⟨top, topEq, by simp only [List.length_append, List.length_singleton]; omega⟩
  intro word minimal kept
  rcases List.eq_nil_or_concat word with rfl | ⟨before, letter, rfl⟩
  · exact False.elim (minimal.1 rootLegal)
  simp only [List.concat_eq_append] at minimal kept ⊢
  have beforeLegal := (source.minimallyForbidden_snoc_iff signal starts closed before letter).mp minimal |>.1
  obtain ⟨entry, member, stateEq, track⟩ := onPrefix before beforeLegal
  let next := monitor.advance letter entry.state
  have stops : source.eligibleFailure signal starts views flags next = true := by
    have terminal := (source.eligibleFailure_iff signal starts views closed flags before letter beforeLegal).mpr ⟨minimal, kept⟩
    change source.eligibleFailure signal starts views flags (monitor.run (initialForbiddenMonitor n views) (before ++ [letter])) = true at terminal
    rwa [monitor.run_append, ← stateEq] at terminal
  have rejects : monitor.emit next = false := by
    unfold eligibleFailure at stops
    simp only [Bool.and_eq_true] at stops
    cases report : monitor.emit next <;> simp_all [monitor]
  have row := checkNext entry member letter
  change (if monitor.emit next then
    match rankEntry catalogue next with
    | some nextEntry => stepBudget entry.budget nextEntry.budget
    | none => false
  else if source.eligibleFailure signal starts views flags next then stepBudget entry.budget (some 0) else true) = true at row
  simp only [rejects, Bool.false_eq_true, if_false, stops, if_true] at row
  obtain ⟨prior, priorEq, lastFits⟩ := stepBudget_some entry.budget 0 row
  obtain ⟨top, topEq, length⟩ := track prior priorEq
  have fits : top ≤ bound := by
    have rootFits := checked.1.2
    rw [topEq] at rootFits
    exact of_decide_eq_true rootFits
  simp only [List.length_append, List.length_singleton]
  omega

theorem bounded_description_of_check (closed : ∀ s ∈ starts, ∀ u, source.advance u s ∈ starts)
    (alphabet : List Symbol) (covers : ∀ s, s ∈ alphabet) (flags : List Bool) (bound : Nat) (initialBudget : Option Nat)
    (catalogue : List (ForbiddenBoundEntry n Symbol))
    (checked : source.verifyForbiddenBound signal starts views alphabet flags bound initialBudget catalogue = true) (word : List Symbol) :
    source.WireAllowed signal starts word ↔
      (∀ factor, factor <:+: word → factor.length ≤ bound → source.WireAllowed signal starts factor) ∧
      (∀ view ∈ selectedViews views flags, source.WireAllowed (view ∘ signal) starts (word.map view)) :=
  (source.window_projection_iff_minimal_bound signal starts (selectedViews views flags) closed bound).mpr
    (source.verified_forbidden_bound signal starts views closed alphabet covers flags bound initialBudget catalogue checked) word

/-- A reachable cycle and a final eligible failure witness that this selection has no finite window bound. -/
theorem forbidden_unbounded_of_loop (closed : ∀ s ∈ starts, ∀ u, source.advance u s ∈ starts)
    (flags : List Bool) (firstPart loop exit : List Symbol) (letter : Symbol) (nonempty : loop ≠ [])
    (certificate : let monitor := source.forbiddenMonitor signal starts views
     let state := monitor.run (initialForbiddenMonitor n views) firstPart
     monitor.run state loop = state ∧ monitor.emit (monitor.run state exit) = true ∧
      source.eligibleFailure signal starts views flags (monitor.advance letter (monitor.run state exit)) = true) :
    ∀ bound, ∃ word, bound < word.length ∧ MinimallyForbidden (source.WireAllowed signal starts) word ∧
      ∀ view ∈ selectedViews views flags, source.WireAllowed (view ∘ signal) starts (word.map view) := by
  intro bound
  let monitor := source.forbiddenMonitor signal starts views
  let state := monitor.run (initialForbiddenMonitor n views) firstPart
  obtain ⟨cycle, accepts, fails⟩ := certificate
  have repeats (k : Nat) : monitor.run state (List.replicate k loop).flatten = state := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, monitor.run_append, cycle, ih]
  have length (k : Nat) : k ≤ (List.replicate k loop).flatten.length := by
    have leaves := List.length_pos_iff.mpr nonempty
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.length_append]
      omega
  let before := firstPart ++ (List.replicate bound loop).flatten ++ exit
  have route : monitor.run (initialForbiddenMonitor n views) before = monitor.run state exit := by
    unfold before
    rw [monitor.run_append, monitor.run_append]
    exact congrArg (fun s => monitor.run s exit) (repeats bound)
  have legal : source.WireAllowed signal starts before := by
    apply (source.forbiddenMonitor_accepts signal starts views before).mp
    change monitor.emit (monitor.run (initialForbiddenMonitor n views) before) = true
    rwa [route]
  refine ⟨before ++ [letter], ?_, ?_⟩
  · have enough := length bound
    simp only [before, List.length_append, List.length_singleton]
    omega
  · apply (source.eligibleFailure_iff signal starts views closed flags before letter legal).mp
    change source.eligibleFailure signal starts views flags (monitor.run (initialForbiddenMonitor n views) (before ++ [letter])) = true
    rw [monitor.run_append, route]
    exact fails

end CVLab.BoundaryMachine
