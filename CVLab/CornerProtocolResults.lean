import CVLab.Certificates.CornerWindows
import CVLab.SynchronousHistory

namespace CVLab

theorem highLifeFarWindows_exact (word : List (Fin 32)) :
    let machine := drivenCorner highLife (3,3)
    let starts := CornerReachable.rawStates
    machine.WireAllowed machine.emit starts word ↔
      (∀ factor, factor <:+: word → factor.length ≤ 2 → machine.WireAllowed machine.emit starts factor) ∧
        ∀ view ∈ LifeFarWindows.views, machine.WireAllowed (view ∘ machine.emit) starts (word.map view) := by
  have full (xs : List (Fin 32)) := farDriver_same_observed_language CornerReachable.rawModel.emit xs
  have projected (view : Fin 32 → Nat) (xs : List Nat) :=
    farDriver_same_observed_language (view ∘ CornerReachable.rawModel.emit) xs
  have law := LifeFarWindows.exact word
  change CornerReachable.rawModel.WireAllowed CornerReachable.rawModel.emit CornerReachable.rawStates word ↔
    (∀ factor, factor <:+: word → factor.length ≤ 2 →
      CornerReachable.rawModel.WireAllowed CornerReachable.rawModel.emit CornerReachable.rawStates factor) ∧
        ∀ view ∈ LifeFarWindows.views,
          CornerReachable.rawModel.WireAllowed (view ∘ CornerReachable.rawModel.emit) CornerReachable.rawStates (word.map view) at law
  simp only [full, projected] at law
  exact law

private def ShortViewsFail (machine : BoundaryMachine (Fin 256) (Fin 2) (Fin 32))
    (states : List (Fin 256)) (omitted : Fin 3) (triple : Fin 32 × Fin 32 × Fin 32) : Prop :=
  let (a,b,c) := triple
  machine.WireAllowed machine.emit states [a,b] ∧ machine.WireAllowed machine.emit states [b,c] ∧
    machine.WireAllowed (retainPorts omitted ∘ machine.emit) states ([a,b,c].map (retainPorts omitted)) ∧
    ¬ machine.WireAllowed machine.emit states [a,b,c]

private theorem show_short_view_failure (machine : BoundaryMachine (Fin 256) (Fin 2) (Fin 32))
    (states : List (Fin 256)) (closed : ∀ s ∈ states, ∀ u, machine.advance u s ∈ states)
    (omitted : Fin 3) (triple : Fin 32 × Fin 32 × Fin 32) (checked : ShortViewsFail machine states omitted triple) :
    ∃ word : List (Fin 32), word.length = 3 ∧ ¬ machine.WireAllowed machine.emit states word ∧
      machine.WireAllowed (retainPorts omitted ∘ machine.emit) states (word.map (retainPorts omitted)) ∧
      (∀ factor, factor <:+: word → factor.length ≤ 2 → machine.WireAllowed machine.emit states factor) := by
  obtain ⟨a,b,c⟩ := triple
  obtain ⟨first, last, projection, rejected⟩ := checked
  refine ⟨[a,b,c], rfl, rejected, projection, ?_⟩
  intro factor inWord small
  exact machine.wireAllowed_proper_factor _ closed (first := a) (middle := [b]) (last := c)
    first last inWord (Nat.lt_succ_of_le small)

private def nextToCornerWitness (omitted : Fin 3) : Fin 32 × Fin 32 × Fin 32 :=
  if omitted = 0 then (0,0,2) else if omitted = 1 then (1,6,0) else (22,18,0)

set_option maxRecDepth 30000 in
private theorem adjacent_projection_cases (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let machine := drivenCorner rule (2,3)
    ∀ removed : Fin 3, ShortViewsFail machine (machine.reachableStates drivenSeeds) removed (nextToCornerWitness removed) := by
  rcases supported with rfl | rfl
  · show ∀ removed : Fin 3, ShortViewsFail LifeAdjacentDriver.source
        (LifeAdjacentDriver.source.reachableStates drivenSeeds) removed (nextToCornerWitness removed)
    rw [LifeAdjacentDriver.search]
    unfold ShortViewsFail BoundaryMachine.WireAllowed
    decide +kernel
  · show ∀ removed : Fin 3, ShortViewsFail HighLifeAdjacentDriver.source
        (HighLifeAdjacentDriver.source.reachableStates drivenSeeds) removed (nextToCornerWitness removed)
    rw [HighLifeAdjacentDriver.search]
    unfold ShortViewsFail BoundaryMachine.WireAllowed
    decide +kernel

/-- Each single choice of a pair projection fails near the corner, even with every short joint window checked. -/
theorem adjacentDriver_any_single_pair_incomplete (rule : Rule) (supported : rule = life ∨ rule = highLife) (omitted : Fin 3) :
    let machine := drivenCorner rule (2,3)
    let states := machine.reachableStates drivenSeeds
    ∃ word : List (Fin 32), word.length = 3 ∧ ¬ machine.WireAllowed machine.emit states word ∧
      machine.WireAllowed (retainPorts omitted ∘ machine.emit) states (word.map (retainPorts omitted)) ∧
      (∀ factor, factor <:+: word → factor.length ≤ 2 → machine.WireAllowed machine.emit states factor) := by
  let source := drivenCorner rule (2,3)
  exact show_short_view_failure source _ (source.reachable_list_closed drivenSeeds _ rfl) _ _
    (adjacent_projection_cases rule supported omitted)

private def farViewWitness (omitted : Fin 3) : Fin 32 × Fin 32 × Fin 32 :=
  if omitted = 0 then (0,0,2) else (23,23,23)

set_option maxRecDepth 30000 in
private theorem far_projection_cases (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ removed : Fin 3, removed ≠ 1 →
      ShortViewsFail (drivenCorner rule (3,3)) CornerReachable.rawStates removed (farViewWitness removed) := by
  rcases supported with rfl | rfl <;> unfold ShortViewsFail BoundaryMachine.WireAllowed <;> decide +kernel

/-- The core/top view is the unique sufficient single pair for the remote driver with two-snapshot tests. -/
theorem farDriver_other_single_pairs_incomplete (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (omitted : Fin 3) (different : omitted ≠ 1) :
    let machine := drivenCorner rule (3,3)
    let states := CornerReachable.rawStates
    ∃ word : List (Fin 32), word.length = 3 ∧ ¬ machine.WireAllowed machine.emit states word ∧
      machine.WireAllowed (retainPorts omitted ∘ machine.emit) states (word.map (retainPorts omitted)) ∧
      (∀ factor, factor <:+: word → factor.length ≤ 2 → machine.WireAllowed machine.emit states factor) := by
  have closed : ∀ s ∈ CornerReachable.rawStates, ∀ u, (drivenCorner rule (3,3)).advance u s ∈ CornerReachable.rawStates := by
    have lifeClosed := CornerReachable.rawModel.reachable_list_closed drivenSeeds CornerReachable.rawStates CornerReachable.raw_search
    intro s present u
    rcases supported with rfl | rfl
    · exact lifeClosed s present u
    · rw [← farDriver_reached_step_eq s present u]
      exact lifeClosed s present u
  exact show_short_view_failure (drivenCorner rule (3,3)) _ closed _ _ (far_projection_cases rule supported omitted different)

end CVLab
