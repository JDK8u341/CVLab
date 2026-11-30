import CVLab.Certificates.TwoStepSpatialLife
import CVLab.Certificates.TwoStepSpatialHighLife
import CVLab.TwoStepPortErasure

namespace CVLab

set_option maxRecDepth 18000 in
set_option maxHeartbeats 35000000 in
theorem twoStepInternalErasure_fails (rule : Rule) (supported : rule = life ∨ rule = highLife) (erased : Fin 3) :
    ¬ TwoStepPlanarRight rule [0,twoStepErasureLabel erased] ∧
      RelaxedTwoTileEndpoint rule erased (twoStepErasureLabel erased) 0 := by
  rcases supported with rfl | rfl
  · apply twoStepErasure_counterexample life lifeTwoStepSamples.columns lifeTwoStepTransfers_exact _ _ erased
    · intro i witnessed
      have possible := (lifeTwoStepMachine_exact [0,twoStepErasureLabel i]).mpr witnessed
      have rejected : ∀ j : Fin 3,
          let model := packedEndpointMachine 144 lifeTwoStepSamples.columns (packedEndpointBoundary 144 twoStepLeftBoundary)
          model.emit (model.run (packedEndpointBoundary 144 twoStepRightBoundary) [0,twoStepErasureLabel j]) = false := by
        decide +kernel
      exact Bool.noConfusion ((rejected i).symm.trans possible)
    · decide +kernel
  · apply twoStepErasure_counterexample highLife highLifeTwoStepSamples.columns highLifeTwoStepTransfers_exact _ _ erased
    · intro i witnessed
      have possible := (highLifeTwoStepMachine_exact [0,twoStepErasureLabel i]).mpr witnessed
      have rejected : ∀ j : Fin 3,
          let model := packedEndpointMachine 144 highLifeTwoStepSamples.columns (packedEndpointBoundary 144 twoStepLeftBoundary)
          model.emit (model.run (packedEndpointBoundary 144 twoStepRightBoundary) [0,twoStepErasureLabel j]) = false := by
        decide +kernel
      exact Bool.noConfusion ((rejected i).symm.trans possible)
    · decide +kernel

/-- The public spatial word, written in scanning order, separates the two rules after two updates. -/
def twoStepSeparatingWord : List (Fin 128) := [0,16,65,94,24,2]

theorem twoStepSpatial_rules_differ :
    ¬ TwoStepPlanarRight life twoStepSeparatingWord ∧ TwoStepPlanarRight highLife twoStepSeparatingWord := by
  have lifeExact := lifeTwoStepMachine_exact twoStepSeparatingWord
  have highExact := highLifeTwoStepMachine_exact twoStepSeparatingWord
  dsimp only at lifeExact highExact
  rw [← lifeExact, ← highExact]
  decide +kernel


end CVLab
