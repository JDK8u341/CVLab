import CVLab.IndependentLifting
import CVLab.TiledFourSlot
import CVLab.FiniteBehavior
import CVLab.FeedbackLifting

namespace CVLab

open BoundaryMachine

abbrev FourSlotReached (rule : Rule) :=
  {state : Fin 512 // state ∈ (fourSlotSource rule).reachableStates fourSlotSeeds}

def reachedFourSlot (rule : Rule) : BoundaryMachine (FourSlotReached rule) (Fin 2) (Fin 128) where
  emit state := (fourSlotSource rule).emit state.val
  advance command state := ⟨(fourSlotSource rule).advance command state.val,
    (fourSlotSource rule).reachable_list_closed fourSlotSeeds _ rfl _ state.property command⟩

def tiledReachedFourSlot (copies : Nat) (rule : Rule) :=
  independentMachine fun _ : Fin copies => reachedFourSlot rule

def tiledReachedEncoding (copies : Nat) (rule : Rule) :
    (tiledReachedFourSlot copies rule).Encoding (tiledFourSlotMachine copies rule) where
  encode states i := (states i).val
  emit_preserved state := by rw [tiledFourSlotMachine_independent]; rfl
  advance_preserved command states := by rw [tiledFourSlotMachine_independent]; rfl

def fourSlotOutputBit (bit : Fin 7) (symbol : Fin 128) : Bool := symbol.val.testBit bit.val

private def emptyReached (rule : Rule) : FourSlotReached rule :=
  ⟨0, ((fourSlotSource rule).mem_reachableStates fourSlotSeeds 0).mpr ⟨0, by decide +kernel, [], rfl⟩⟩

private theorem empty_tile (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (∀ command : Fin 2, (fourSlotSource rule).advance command 0 = 0) ∧ (fourSlotSource rule).emit 0 = 0 := by
  rcases supported with rfl | rfl <;> decide +kernel

/-- Every controlled observation on the reachable product has a unique sum of local controlled observations. -/
theorem tiledFourSlot_wordSpan_unique (copies : Nat) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (f : Observation (Fin copies → FourSlotReached rule)) :
    (tiledReachedFourSlot copies rule).WordSpan (independentCoordinate (fun _ => fourSlotOutputBit)) f ↔
      ∃ parts : Fin copies → Observation (FourSlotReached rule),
        (∀ i, (reachedFourSlot rule).WordSpan fourSlotOutputBit (parts i)) ∧
        f = componentSum (List.finRange copies) parts ∧
        ∀ other : Fin copies → Observation (FourSlotReached rule),
          (∀ i, (reachedFourSlot rule).WordSpan fourSlotOutputBit (other i)) →
          f = componentSum (List.finRange copies) other → parts = other := by
  let machines := fun _ : Fin copies => reachedFourSlot rule
  let coord := fun _ : Fin copies => fourSlotOutputBit
  let indices := List.finRange copies
  have decomposition := independent_wordSpan_iff machines coord (fun _ => 0) indices
    (finRange_distinct copies) mem_finRange f
  refine decomposition.trans ⟨?_, ?_⟩
  · rintro ⟨parts, localSpan, sum⟩
    refine ⟨parts, localSpan, sum, fun other otherSpan otherSum => ?_⟩
    have vanish (i : Fin copies) (g : Observation (FourSlotReached rule))
        (member : (reachedFourSlot rule).WordSpan fourSlotOutputBit g) : g (emptyReached rule) = false := by
      apply wordSpan_vanishes_on_fixed machines coord (i := i) (emptyReached rule) _ _ member
      · intro command
        exact Subtype.ext ((empty_tile rule supported).1 command)
      · intro bit
        change fourSlotOutputBit bit ((fourSlotSource rule).emit 0) = false
        rw [(empty_tile rule supported).2]
        exact Nat.zero_testBit _
    exact componentSum_injective indices (finRange_distinct copies) mem_finRange (fun _ => emptyReached rule)
      parts other (fun i => vanish i _ (localSpan i)) (fun i => vanish i _ (otherSpan i)) (sum.symm.trans otherSum)
  · rintro ⟨parts, localSpan, sum, _⟩
    exact ⟨parts, localSpan, sum⟩

private def adjacentOutputBit (index : Fin 2 × Fin 7) (output : Fin 2 → Fin 128) : Bool :=
  fourSlotOutputBit index.2 (output index.1)

/-- The next output at the left tile's third satellite, with both external drives off. -/
def adjacentSatellite (rule : Rule) : Observation (Fin 2 → Fin 512) :=
  (placedFourSlotMachine 2 3 rule).wordObservation adjacentOutputBit (0,6) [fun _ => 0]

theorem adjacentSatellite_wordSpan (rule : Rule) :
    (placedFourSlotMachine 2 3 rule).WordSpan adjacentOutputBit (adjacentSatellite rule) :=
  .generator ⟨(0,6), [fun _ => 0], rfl⟩

set_option maxRecDepth 30000 in
private theorem adjacentSatellite_four_cases (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    adjacentSatellite rule (fourSlotPairValues 0 0) = false ∧
    adjacentSatellite rule (fourSlotPairValues 0 7) = true ∧
    adjacentSatellite rule (fourSlotPairValues 8 0) = false ∧
    adjacentSatellite rule (fourSlotPairValues 8 7) = false := by
  rcases supported with rfl | rfl <;> decide +kernel

/-- An observation of the coupled board cannot be read linearly from any concatenation of local features. -/
theorem adjacentSatellite_not_separate (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ¬ SeparateObservation (fun (states : Fin 512 × Fin 512) => adjacentSatellite rule (fourSlotPairValues states.1 states.2)) := by
  rintro ⟨left, right, formula⟩
  have witness := separate_observations_four_corners left right 0 8 0 7
  rw [← formula 0 0, ← formula 0 7, ← formula 8 0, ← formula 8 7] at witness
  dsimp only at witness
  obtain ⟨empty, rightOnly, leftOnly, both⟩ := adjacentSatellite_four_cases rule supported
  rw [empty, rightOnly, leftOnly, both] at witness
  contradiction

end CVLab
