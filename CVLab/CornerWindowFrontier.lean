import CVLab.Certificates.ForbiddenFrontier
import CVLab.CornerProtocolResults

namespace CVLab

open BoundaryMachine

private def cornerOmissions (satellites top right : Bool) : List (Fin 3) :=
  (if satellites then [0] else []) ++ (if top then [1] else []) ++ (if right then [2] else [])

/-- The selected two-port histories, in order: both satellites, core/top, core/right. -/
def cornerPairViews (satellites top right : Bool) : List (Fin 32 → Nat) :=
  (cornerOmissions satellites top right).map retainPorts

private theorem optional_pair (flag : Bool) (omission index : Fin 3) :
    index ∈ (if flag then [omission] else []) ↔ flag = true ∧ index = omission := by
  cases flag <;> simp

private theorem cornerOmissions_mono {s t r s' t' r' : Bool}
    (hs : s = true → s' = true) (ht : t = true → t' = true) (hr : r = true → r' = true) :
    ∀ index ∈ cornerOmissions s t r, index ∈ cornerOmissions s' t' r' := by
  intro index present
  simp only [cornerOmissions, List.mem_append, optional_pair] at present ⊢
  rcases present with (⟨flag, eq⟩ | ⟨flag, eq⟩) | ⟨flag, eq⟩
  · exact Or.inl (Or.inl ⟨hs flag, eq⟩)
  · exact Or.inl (Or.inr ⟨ht flag, eq⟩)
  · exact Or.inr ⟨hr flag, eq⟩

private theorem cornerPairViews_subset {s t r s' t' r' : Bool}
    (hs : s = true → s' = true) (ht : t = true → t' = true) (hr : r = true → r' = true) :
    ∀ view ∈ cornerPairViews s t r, view ∈ cornerPairViews s' t' r' := by
  intro view present
  obtain ⟨index, member, rfl⟩ := List.mem_map.mp present
  exact List.mem_map_of_mem (cornerOmissions_mono hs ht hr index member)

private abbrev CornerMachine := BoundaryMachine (Fin 256) (Fin 2) (Fin 32)

private def CheckedObstruction (machine : CornerMachine) (states : List (Fin 256))
    (omissions : List (Fin 3)) (before : List (Fin 32)) (last : Fin 32) : Prop :=
  machine.WireAllowed machine.emit states before ∧
  ¬ machine.WireAllowed machine.emit states (before ++ [last]) ∧
  machine.WireAllowed machine.emit states (before ++ [last]).tail ∧
  ∀ index : Fin 3, index ∈ omissions →
    machine.WireAllowed (retainPorts index ∘ machine.emit) states ((before ++ [last]).map (retainPorts index))

private theorem obstruction_lower (machine : CornerMachine) (states : List (Fin 256))
    (closed : ∀ s ∈ states, ∀ u, machine.advance u s ∈ states)
    {s t r : Bool} {bound : Nat} {before : List (Fin 32)} {last : Fin 32}
    (checked : CheckedObstruction machine states (cornerOmissions s t r) before last)
    (complete : machine.CompleteWindows machine.emit states (cornerPairViews s t r) bound) :
    (before ++ [last]).length ≤ bound := by
  obtain ⟨prefixOK, wholeBad, tailOK, projects⟩ := checked
  apply (machine.window_projection_iff_minimal_bound machine.emit states (cornerPairViews s t r) closed bound).mp complete
  · exact (machine.minimallyForbidden_snoc_iff machine.emit states closed before last).mpr ⟨prefixOK, wholeBad, tailOK⟩
  · intro read present
    obtain ⟨index, member, rfl⟩ := List.mem_map.mp present
    exact projects index member

private theorem far_closed (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ s ∈ CornerReachable.rawStates, ∀ u, (drivenCorner rule (3,3)).advance u s ∈ CornerReachable.rawStates := by
  have lifeClosed := CornerReachable.rawModel.reachable_list_closed drivenSeeds CornerReachable.rawStates CornerReachable.raw_search
  intro s present u
  rcases supported with rfl | rfl
  · exact lifeClosed s present u
  · rw [← farDriver_reached_step_eq s present u]
    exact lifeClosed s present u

private theorem far_two (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let machine := drivenCorner rule (3,3)
    machine.CompleteWindows machine.emit CornerReachable.rawStates (cornerPairViews false true false) 2 := by
  rcases supported with rfl | rfl
  · exact LifeFarWindows.exact
  · exact highLifeFarWindows_exact

private theorem far_three (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let machine := drivenCorner rule (3,3)
    machine.CompleteWindows machine.emit CornerReachable.rawStates (cornerPairViews false false false) 3 := by
  dsimp only
  rcases supported with rfl | rfl
  · exact LifeFarThreeWindows.exact
  · intro word
    have full (xs : List (Fin 32)) := farDriver_same_observed_language CornerReachable.rawModel.emit xs
    have law := LifeFarThreeWindows.exact word
    change CornerReachable.rawModel.WireAllowed CornerReachable.rawModel.emit CornerReachable.rawStates word ↔
      (∀ factor, factor <:+: word → factor.length ≤ 3 →
        CornerReachable.rawModel.WireAllowed CornerReachable.rawModel.emit CornerReachable.rawStates factor) ∧ _ at law
    simpa only [cornerPairViews, cornerOmissions, Bool.false_eq_true, if_false, List.nil_append, List.map_nil,
      List.not_mem_nil, false_implies, implies_true, and_true, full] using law

set_option maxRecDepth 30000 in
private theorem far_obstructions (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let machine := drivenCorner rule (3,3)
    CheckedObstruction machine CornerReachable.rawStates (cornerOmissions true true true) [3] 3 ∧
      CheckedObstruction machine CornerReachable.rawStates (cornerOmissions true false true) [23,23] 23 := by
  rcases supported with rfl | rfl <;> unfold CheckedObstruction WireAllowed <;> decide +kernel

/-- With the remote driver the optimum is two if core/top is retained, and three otherwise. -/
theorem farCornerWindowFrontier (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (satellites top right : Bool) (bound : Nat) :
    let machine := drivenCorner rule (3,3)
    machine.CompleteWindows machine.emit CornerReachable.rawStates (cornerPairViews satellites top right) bound ↔
      (if top then 2 else 3) ≤ bound := by
  dsimp only
  let machine := drivenCorner rule (3,3)
  let states := CornerReachable.rawStates
  have closed := far_closed rule supported
  obtain ⟨two, three⟩ := far_obstructions rule supported
  cases top
  · change machine.CompleteWindows machine.emit states (cornerPairViews satellites false right) bound ↔ 3 ≤ bound
    constructor
    · intro complete
      exact obstruction_lower machine states closed three
        (machine.completeWindows_mono _ _ _ closed (cornerPairViews_subset (by simp) id (by simp)) (Nat.le_refl _) complete)
    · intro enough
      exact machine.completeWindows_mono _ _ _ closed (cornerPairViews_subset (by simp) (by simp) (by simp))
        enough (far_three rule supported)
  · change machine.CompleteWindows machine.emit states (cornerPairViews satellites true right) bound ↔ 2 ≤ bound
    constructor
    · intro complete
      exact obstruction_lower machine states closed two
        (machine.completeWindows_mono _ _ _ closed (cornerPairViews_subset (by simp) id (by simp)) (Nat.le_refl _) complete)
    · intro enough
      exact machine.completeWindows_mono _ _ _ closed (cornerPairViews_subset (by simp) id (by simp))
        enough (far_two rule supported)

set_option maxRecDepth 30000 in
private theorem near_obstructions (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let machine := drivenCorner rule (2,3)
    let states := machine.reachableStates drivenSeeds
    CheckedObstruction machine states (cornerOmissions true true true) [1] 18 ∧
      CheckedObstruction machine states (cornerOmissions true true false) [1,6] 0 ∧
      CheckedObstruction machine states (cornerOmissions true false true) [22,18] 0 := by
  rcases supported with rfl | rfl
  · let machine := LifeAdjacentDriver.source
    let reached := machine.reachableStates drivenSeeds
    change CheckedObstruction machine reached _ _ _ ∧ CheckedObstruction machine reached _ _ _ ∧
      CheckedObstruction machine reached _ _ _
    unfold reached machine
    rw [LifeAdjacentDriver.search]
    unfold CheckedObstruction WireAllowed
    decide +kernel
  · let machine := HighLifeAdjacentDriver.source
    let reached := machine.reachableStates drivenSeeds
    change CheckedObstruction machine reached _ _ _ ∧ CheckedObstruction machine reached _ _ _ ∧
      CheckedObstruction machine reached _ _ _
    unfold reached machine
    rw [HighLifeAdjacentDriver.search]
    unfold CheckedObstruction WireAllowed
    decide +kernel

private theorem near_two (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let machine := drivenCorner rule (2,3)
    let states := machine.reachableStates drivenSeeds
    machine.CompleteWindows machine.emit states (cornerPairViews false true true) 2 := by
  rcases supported with rfl | rfl
  · change LifeAdjacentDriver.source.CompleteWindows _ (LifeAdjacentDriver.source.reachableStates drivenSeeds) _ _
    rw [LifeAdjacentDriver.search]
    exact LifeNearWindows.exact
  · change HighLifeAdjacentDriver.source.CompleteWindows _ (HighLifeAdjacentDriver.source.reachableStates drivenSeeds) _ _
    rw [HighLifeAdjacentDriver.search]
    exact HighLifeNearWindows.exact

private theorem near_lower (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (satellites top right : Bool) (bound : Nat) :
    let machine := drivenCorner rule (2,3)
    let states := machine.reachableStates drivenSeeds
    machine.CompleteWindows machine.emit states (cornerPairViews satellites top right) bound →
      (if top && right then 2 else 3) ≤ bound := by
  dsimp only
  let machine := drivenCorner rule (2,3)
  let states := machine.reachableStates drivenSeeds
  have closed := machine.reachable_list_closed drivenSeeds states rfl
  obtain ⟨two, topThree, rightThree⟩ := near_obstructions rule supported
  intro complete
  cases top <;> cases right
  · exact obstruction_lower machine states closed topThree
      (machine.completeWindows_mono _ _ _ closed (cornerPairViews_subset (by simp) (by simp) id) (Nat.le_refl _) complete)
  · exact obstruction_lower machine states closed rightThree
      (machine.completeWindows_mono _ _ _ closed (cornerPairViews_subset (by simp) id id) (Nat.le_refl _) complete)
  · exact obstruction_lower machine states closed topThree
      (machine.completeWindows_mono _ _ _ closed (cornerPairViews_subset (by simp) id id) (Nat.le_refl _) complete)
  · exact obstruction_lower machine states closed two
      (machine.completeWindows_mono _ _ _ closed (cornerPairViews_subset (by simp) id id) (Nat.le_refl _) complete)

set_option maxHeartbeats 2000000 in
/-- For Life with the adjacent driver, exactly the two core views together lower the optimum from three to two. -/
theorem lifeNearWindowFrontier (satellites top right : Bool) (bound : Nat) :
    let machine := LifeAdjacentDriver.source
    let states := LifeAdjacentDriver.states
    machine.CompleteWindows machine.emit states (cornerPairViews satellites top right) bound ↔
      (if top && right then 2 else 3) ≤ bound := by
  dsimp only
  let machine := LifeAdjacentDriver.source
  let states := LifeAdjacentDriver.states
  have closed := machine.reachable_list_closed drivenSeeds states LifeAdjacentDriver.search
  constructor
  · have lower := near_lower life (Or.inl rfl) satellites top right bound
    change machine.CompleteWindows machine.emit (LifeAdjacentDriver.source.reachableStates drivenSeeds)
      (cornerPairViews satellites top right) bound → _ at lower ⊢
    rw [LifeAdjacentDriver.search] at lower ⊢
    exact lower
  · intro enough
    by_cases both : (top && right) = true
    · obtain ⟨topOn, rightOn⟩ : top = true ∧ right = true := by simpa only [Bool.and_eq_true] using both
      have base := near_two life (Or.inl rfl)
      change machine.CompleteWindows machine.emit (machine.reachableStates drivenSeeds) _ _ at base
      rw [LifeAdjacentDriver.search] at base
      rw [if_pos both] at enough
      exact machine.completeWindows_mono _ _ _ closed
        (cornerPairViews_subset (by simp) (fun _ => topOn) (fun _ => rightOn)) enough base
    · have base : machine.CompleteWindows machine.emit states (cornerPairViews false false false) 3 :=
        LifeNearThreeWindows.exact
      rw [if_neg both] at enough
      exact machine.completeWindows_mono _ _ _ closed
        (cornerPairViews_subset (by simp) (by simp) (by simp)) enough base

set_option maxRecDepth 30000 in
/-- The HighLife cycle survives even when the complete history of both satellites is required. -/
theorem adjacentHighLife_satellites_unbounded (bound : Nat) :
    let machine := HighLifeAdjacentDriver.source
    let states := HighLifeAdjacentDriver.states
    ∃ word : List (Fin 32), bound < word.length ∧ MinimallyForbidden (machine.WireAllowed machine.emit states) word ∧
      machine.WireAllowed (retainPorts 0 ∘ machine.emit) states (word.map (retainPorts 0)) := by
  let model := HighLifeNearRecognizer.sourceTable.machine
  let starts := List.finRange 69
  let views : List (Fin 32 → Nat) := [retainPorts 0]
  let monitor := model.forbiddenMonitor model.emit starts views
  let state := monitor.run (initialForbiddenMonitor 69 views) [26,27]
  have cycle : monitor.run state [27] = state ∧ monitor.emit state = true ∧
      model.eligibleFailure model.emit starts views [true] (monitor.advance 31 state) = true := by decide +kernel
  obtain ⟨word, long, bad, keeps⟩ := model.forbidden_unbounded_of_loop model.emit starts views
    (fun _ _ _ => mem_finRange _) [true] [26,27] [27] [] 31 (by simp) cycle bound
  have transfer {Visible : Type} [DecidableEq Visible] (read : Fin 32 → Visible) (xs : List Visible) :
      model.WireAllowed (read ∘ model.emit) starts xs ↔ HighLifeAdjacentDriver.source.WireAllowed
        (read ∘ HighLifeAdjacentDriver.source.emit) HighLifeAdjacentDriver.states xs := by
    unfold model starts
    rw [HighLifeNearRecognizer.source_checked]
    exact HighLifeAdjacentDriver.source.restrictClosed_wire_language HighLifeAdjacentDriver.states
      (HighLifeAdjacentDriver.source.reachable_list_closed _ _ HighLifeAdjacentDriver.search) read xs
  obtain ⟨rejected, factors⟩ := bad
  exact ⟨word, long, ⟨fun ok => rejected ((transfer id word).mpr ok),
    fun factor inside short => (transfer id factor).mp (factors factor inside short)⟩,
    (transfer (retainPorts 0) (word.map (retainPorts 0))).mp
      (keeps (retainPorts 0) (by simp [selectedViews, views]))⟩

/-- For adjacent HighLife, at least one core view is needed at every finite window length. -/
theorem highLifeNearWindowFrontier (satellites top right : Bool) (bound : Nat) :
    let machine := HighLifeAdjacentDriver.source
    let states := HighLifeAdjacentDriver.states
    machine.CompleteWindows machine.emit states (cornerPairViews satellites top right) bound ↔
      (top || right) = true ∧ (if top && right then 2 else 3) ≤ bound := by
  dsimp only
  let machine := HighLifeAdjacentDriver.source
  let states := HighLifeAdjacentDriver.states
  have closed := machine.reachable_list_closed drivenSeeds states HighLifeAdjacentDriver.search
  constructor
  · intro complete
    have lower := near_lower highLife (Or.inr rfl) satellites top right bound
    change machine.CompleteWindows machine.emit (machine.reachableStates drivenSeeds)
      (cornerPairViews satellites top right) bound → _ at lower
    rw [HighLifeAdjacentDriver.search] at lower
    refine ⟨?_, lower complete⟩
    by_cases either : (top || right) = true
    · exact either
    · obtain ⟨word, long, bad, kept⟩ := adjacentHighLife_satellites_unbounded bound
      have noCore : top = false ∧ right = false := by cases top <;> cases right <;> simp_all
      obtain ⟨topOff, rightOff⟩ := noCore
      have viewBound := (machine.window_projection_iff_minimal_bound machine.emit states (cornerPairViews satellites top right)
        closed bound).mp complete
      have projects : ∀ view ∈ cornerPairViews satellites top right,
          machine.WireAllowed (view ∘ machine.emit) states (word.map view) := by
        intro view present
        have onlySide := cornerPairViews_subset (s' := true) (t' := false) (r' := false)
          (by simp) (fun h => topOff ▸ h) (fun h => rightOff ▸ h) view present
        have eq : view = retainPorts 0 := by simpa [cornerPairViews, cornerOmissions] using onlySide
        simpa only [eq] using kept
      exact False.elim (Nat.not_le_of_lt long (viewBound word bad projects))
  · rintro ⟨either, enough⟩
    cases top <;> cases right
    · simp at either
    · have base : machine.CompleteWindows machine.emit states (cornerPairViews false false true) 3 :=
        HighLifeNearThreeWindowsView2.exact
      exact machine.completeWindows_mono _ _ _ closed (cornerPairViews_subset (by simp) id id) enough base
    · have base : machine.CompleteWindows machine.emit states (cornerPairViews false true false) 3 :=
        HighLifeNearThreeWindowsView1.exact
      exact machine.completeWindows_mono _ _ _ closed (cornerPairViews_subset (by simp) id id) enough base
    · have base := near_two highLife (Or.inr rfl)
      change machine.CompleteWindows machine.emit (machine.reachableStates drivenSeeds) _ _ at base
      rw [HighLifeAdjacentDriver.search] at base
      exact machine.completeWindows_mono _ _ _ closed (cornerPairViews_subset (by simp) id id) enough base

end CVLab
