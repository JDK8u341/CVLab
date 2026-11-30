import CVLab.TiledFourSlot

namespace CVLab

def fourSlotPopulation (state : Fin 512) : Nat :=
  ((List.range 9).filter state.val.testBit).length

private def adjacentSmallPopulationCheck (rule : Rule) : Bool :=
  fourSlotSeeds.all fun a => fourSlotSeeds.all fun b =>
    if fourSlotPopulation a + fourSlotPopulation b < 3 then
      decide (∀ left right tile : Fin 2,
        (placedFourSlotMachine 2 3 rule).advance (fourSlotPairValues left right) (fourSlotPairValues a b) tile =
          (tiledFourSlotMachine 2 rule).advance (fourSlotPairValues left right) (fourSlotPairValues a b) tile)
    else true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem adjacentSmallPopulation_verified (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    adjacentSmallPopulationCheck rule = true := by
  rcases supported with rfl | rfl <;> decide +kernel

/-- Three initially live cells are the minimum for a one-step interaction among sparse seed pairs. -/
theorem adjacentFourSlot_minimal_population (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (∀ a ∈ fourSlotSeeds, ∀ b ∈ fourSlotSeeds, fourSlotPopulation a + fourSlotPopulation b < 3 →
      ∀ left right : Fin 2, (placedFourSlotMachine 2 3 rule).advance (fourSlotPairValues left right) (fourSlotPairValues a b) =
        (tiledFourSlotMachine 2 rule).advance (fourSlotPairValues left right) (fourSlotPairValues a b)) ∧
    (0 : Fin 512) ∈ fourSlotSeeds ∧ (7 : Fin 512) ∈ fourSlotSeeds ∧
      fourSlotPopulation 0 + fourSlotPopulation 7 = 3 ∧
      (placedFourSlotMachine 2 3 rule).advance (fun _ => 0) (fourSlotPairValues 0 7) ≠
        (tiledFourSlotMachine 2 rule).advance (fun _ => 0) (fourSlotPairValues 0 7) := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro a aSeed b bSeed smaller left right
    have verified := adjacentSmallPopulation_verified rule supported
    unfold adjacentSmallPopulationCheck at verified
    have current := List.all_eq_true.mp (List.all_eq_true.mp verified a aSeed) b bSeed
    rw [if_pos smaller] at current
    exact funext (of_decide_eq_true current left right)
  · intro equal
    have atTile := congrFun equal 0
    obtain ⟨adjacent, separate⟩ := adjacentFourSlot_interaction rule supported
    exact (by decide : (256 : Fin 512) ≠ 0) (adjacent.symm.trans (atTile.trans separate))

end CVLab
