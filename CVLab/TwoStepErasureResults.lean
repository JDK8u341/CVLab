import CVLab.Certificates.TwoStepSpatialLife
import CVLab.Certificates.TwoStepSpatialHighLife
import CVLab.TwoStepPortErasure
import CVLab.EndpointCutContext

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

def twoStepPortTable (rule : Rule) : PortTable :=
  if rule false 6 then highLifeTwoStepSamples.columns else lifeTwoStepSamples.columns

/-- An arbitrary split of the two-step planar language is an exact join of the two physical contexts. -/
theorem twoStepPlanar_viaCut (rule : Rule) (supported : rule = life ∨ rule = highLife) (right left : List (Fin 128)) :
    TwoStepPlanarRight rule (right ++ left) ↔
      SharedPort (EndpointLeftContext (twoStepPortTable rule) twoStepLeftBoundary)
        (EndpointRightContext (twoStepPortTable rule) twoStepRightBoundary) left right := by
  have joins := endpointContexts_exact (twoStepPortTable rule) twoStepLeftBoundary twoStepRightBoundary right left
  rcases supported with rfl | rfl
  · exact (lifeTwoStepMachine_exact (right ++ left)).symm.trans joins
  · exact (highLifeTwoStepMachine_exact (right ++ left)).symm.trans joins

end CVLab
