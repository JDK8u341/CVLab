import CVLab.Certificates.CornerReachable

namespace CVLab

open CornerReachable

set_option maxRecDepth 40000 in
private theorem same_reached_transition : (rawStates.all fun state => decide (
    ∀ command : Fin 2,
      rawModel.advance command state = (drivenCorner highLife (3,3)).advance command state)) = true := by
  decide +kernel

theorem farDriver_reached_step_eq (state : Fin 256) (present : state ∈ rawStates) (command : Fin 2) :
    rawModel.advance command state = (drivenCorner highLife (3,3)).advance command state :=
  (of_decide_eq_true (List.all_eq_true.mp same_reached_transition state present)) command

/-- This seeded protocol never enables a rule difference, even under arbitrarily long input streams. -/
theorem farDriver_same_states (seed : Fin 256) (member : seed ∈ drivenSeeds) (commands : List (Fin 2)) :
    (drivenCorner life (3,3)).run seed commands = (drivenCorner highLife (3,3)).run seed commands := by
  apply rawModel.run_eq_on_reachable (drivenCorner highLife (3,3)) drivenSeeds ?_ commands seed
    ⟨seed, member, [], rfl⟩
  intro state reached
  have present := (rawModel.mem_reachableStates drivenSeeds state).mpr reached
  rw [raw_search] at present
  exact farDriver_reached_step_eq state present

theorem farDriver_rules_differ_off_protocol :
    (111 : Fin 256) ∉ rawStates ∧
    (drivenCorner life (3,3)).advance 0 111 = 173 ∧
    (drivenCorner highLife (3,3)).advance 0 111 = 189 := by decide +kernel

private theorem far_observation_same (seed : Fin 256) (member : seed ∈ drivenSeeds) (commands : List (Fin 2)) :
    (drivenCorner life (3,3)).emit ((drivenCorner life (3,3)).run seed commands) =
      (drivenCorner highLife (3,3)).emit ((drivenCorner highLife (3,3)).run seed commands) :=
  congrArg rawModel.emit (farDriver_same_states seed member commands)

theorem farDriver_reachable_counts :
    drivenSeeds.length = 42 ∧ rawStates.length = 67 ∧ productStates.length = 55 := by decide +kernel

/-- The minimum built on the local product realizes the seeded traces for both rules. -/
theorem farDriver_minimum_realizes (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (seed : Fin 256) (member : seed ∈ drivenSeeds) (commands : List (Fin 2)) :
    rawMinimum.machine.emit (rawMinimum.machine.run
      (rawMinimum.code (rawModel.seedIndex drivenSeeds rawStates raw_search seed member)) commands) =
      (drivenCorner rule (3,3)).emit ((drivenCorner rule (3,3)).run seed commands) := by
  have traced := rawModel.reachableBehavior_seed_trace drivenSeeds rawStates raw_search rawMinimum seed member commands
  rcases supported with rfl | rfl
  · exact traced
  · exact traced.trans (far_observation_same seed member commands)

theorem farDriver_seeded_minimum (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (implementation : BoundaryMachine (Fin count) (Fin 2) (Fin 32)) (start : Fin 256 → Fin count)
    (agrees : ∀ seed ∈ drivenSeeds, ∀ commands,
      implementation.emit (implementation.run (start seed) commands) =
        (drivenCorner rule (3,3)).emit ((drivenCorner rule (3,3)).run seed commands)) : 40 ≤ count := by
  apply rawModel.reachable_trace_lower_bound drivenSeeds rawStates raw_search rawMinimum implementation start
  intro seed member commands
  have given := agrees seed member commands
  rcases supported with rfl | rfl
  · exact given
  · exact given.trans (far_observation_same seed member commands).symm

end CVLab
