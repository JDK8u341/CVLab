import CVLab.Certificates.ThreeStepColorsLife
import CVLab.Certificates.ThreeStepColorsHighLife
import CVLab.EndpointUnionPaths

namespace CVLab

set_option maxRecDepth 16000
set_option maxHeartbeats 30000000

def threeStepTable (rule : Rule) : PortTable :=
  if rule false 6 then highLifeThreeStepReplay.scope.table else lifeThreeStepReplay.scope.table

private theorem threeStepPalette_bounded : ∀ c : Fin threeStepColors.size, colorClass threeStepColors c < 2 ^ 165 := by
  decide +kernel

private theorem threeStepPalette_covers (p : Fin 165) :
    ∃ c : Fin threeStepColors.size, (colorClass threeStepColors c).testBit p.val = true := by
  have checked : ∀ raw : Fin 165, (List.finRange threeStepColors.size).any
      (fun c => (colorClass threeStepColors c).testBit raw.val) = true := by decide +kernel
  obtain ⟨c,_,member⟩ := List.any_eq_true.mp (checked p)
  exact ⟨c,member⟩

theorem threeStep_color_unique (p : Fin 165) (a b : Fin threeStepColors.size)
    (first : (colorClass threeStepColors a).testBit p.val = true)
    (second : (colorClass threeStepColors b).testBit p.val = true) : a = b := by
  have separate : ∀ a b : Fin threeStepColors.size, a ≠ b →
      colorClass threeStepColors a &&& colorClass threeStepColors b = 0 := by decide +kernel
  apply Classical.byContradiction
  intro distinct
  have absent := congrArg (fun mask : Nat => mask.testBit p.val) (separate a b distinct)
  simp only [Nat.testBit_and, first, second, Bool.true_and, Nat.zero_testBit] at absent
  contradiction

theorem threeStep_partialColors_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (word : List (Fin 128)) (selected : Fin (word.reverse.length + 1) → Prop) :
    QuietPlanarRight rule 2 word ↔ PartialColorPath (threeStepTable rule) threeStepColors
      (quietLeftBoundary ∘ threeStepIndex.portAt) (quietRightBoundary ∘ threeStepIndex.portAt) word selected := by
  have physical :
      let raw := packedEndpointMachine 165 (threeStepTable rule)
        (packedEndpointBoundary 165 (quietLeftBoundary ∘ threeStepIndex.portAt))
      raw.emit (raw.run (packedEndpointBoundary 165 (quietRightBoundary ∘ threeStepIndex.portAt)) word) = true ↔
        QuietPlanarRight rule 2 word := by
    rcases supported with rfl | rfl
    · exact lifeThreeStepMachine_exact word
    · exact highLifeThreeStepMachine_exact word
  have coded :
      let model := codedUnionObserver 165 (threeStepTable rule) threeStepColors
        (packedEndpointBoundary 165 (quietLeftBoundary ∘ threeStepIndex.portAt))
      model.emit (model.run (colorImage threeStepColors
        (packedEndpointBoundary 165 (quietRightBoundary ∘ threeStepIndex.portAt))) word) = true ↔
        QuietPlanarRight rule 2 word := by
    rcases supported with rfl | rfl
    · exact life_three_step_colors_exact word
    · exact highLife_three_step_colors_exact word
  exact physical.symm.trans (partialColorPath_exact_of_cover (threeStepTable rule) threeStepColors
    threeStepPalette_bounded threeStepPalette_covers (quietLeftBoundary ∘ threeStepIndex.portAt)
    (quietRightBoundary ∘ threeStepIndex.portAt) word selected (physical.mpr ∘ coded.mp))

/-- A concrete separation in scanning order, shared by the exact 165-port and 80-color scanners. -/
def threeStepSeparatingWord : List (Fin 128) := [0,0,83,10,0,70]

theorem threeStepSpatial_rules_differ :
    ¬ QuietPlanarRight life 2 threeStepSeparatingWord ∧ QuietPlanarRight highLife 2 threeStepSeparatingWord := by
  have lifeExact := lifeThreeStepMachine_exact threeStepSeparatingWord
  have highLifeExact := highLifeThreeStepMachine_exact threeStepSeparatingWord
  dsimp only at lifeExact highLifeExact
  rw [← lifeExact, ← highLifeExact]
  decide +kernel

end CVLab
