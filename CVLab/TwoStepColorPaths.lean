import CVLab.Certificates.TwoStepColorsLife
import CVLab.Certificates.TwoStepColorsHighLife
import CVLab.PartialEndpointColors
import CVLab.TwoStepErasureResults

namespace CVLab

set_option maxRecDepth 24000
set_option maxHeartbeats 35000000

theorem twoStepColors_same_palette : highLifeTwoStepColors = lifeTwoStepColors := by
  decide +kernel

theorem twoStepColors_palette_size : lifeTwoStepColors.size = 26 := rfl

private theorem palette_bounded : ∀ c : Fin lifeTwoStepColors.size, colorClass lifeTwoStepColors c < 2 ^ 144 := by
  decide +kernel

theorem twoStepColors_code_unique (port : TwoStepPort) (a b : Fin lifeTwoStepColors.size)
    (first : (colorClass lifeTwoStepColors a).testBit port.val = true)
    (second : (colorClass lifeTwoStepColors b).testBit port.val = true) : a = b := by
  have checked : ∀ a b : Fin lifeTwoStepColors.size, a ≠ b →
      colorClass lifeTwoStepColors a &&& colorClass lifeTwoStepColors b = 0 := by
    decide +kernel
  apply Classical.byContradiction
  intro different
  have empty := congrArg (fun mask : Nat => mask.testBit port.val) (checked a b different)
  simp only [Nat.testBit_and, first, second, Bool.true_and, Nat.zero_testBit] at empty
  contradiction

theorem twoStep_colorPath_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (word : List (Fin 128)) :
    TwoStepPlanarRight rule word ↔
      ColorPath (twoStepPortTable rule) lifeTwoStepColors twoStepLeftBoundary twoStepRightBoundary word := by
  rcases supported with rfl | rfl
  · exact (life_two_step_colors_exact word).symm.trans (colorPath_exact lifeTwoStepSamples.columns
      lifeTwoStepColors palette_bounded twoStepLeftBoundary twoStepRightBoundary word)
  · have same := highLife_two_step_colors_exact word
    unfold highLifeColoredTwoStepTable at same
    rw [twoStepColors_same_palette] at same
    exact same.symm.trans (colorPath_exact highLifeTwoStepSamples.columns
      lifeTwoStepColors palette_bounded twoStepLeftBoundary twoStepRightBoundary word)

private def forward : Nat := 0x10410455555534d34d75d75d34d34d145145
private def backward : Nat := 0x3ffffffffff03ffffffffff000fff000fff

private theorem starts : ∀ port : TwoStepPort, twoStepRightBoundary port = true → forward.testBit port.val = true := by
  decide +kernel

private theorem ends : ∀ port : TwoStepPort, twoStepLeftBoundary port = true → backward.testBit port.val = true := by
  decide +kernel

private theorem covered (port : TwoStepPort) (reach : forward.testBit port.val = true)
    (extendable : backward.testBit port.val = true) :
    ∃ code : Fin lifeTwoStepColors.size, (colorClass lifeTwoStepColors code).testBit port.val = true := by
  have checked : ∀ p : TwoStepPort, forward.testBit p.val = true → backward.testBit p.val = true →
      (List.finRange lifeTwoStepColors.size).any
        (fun code => (colorClass lifeTwoStepColors code).testBit p.val) = true := by
    decide +kernel
  obtain ⟨code,_,inClass⟩ := List.any_eq_true.mp (checked port reach extendable)
  exact ⟨code,inClass⟩

private theorem life_closed : ∀ p : TwoStepPort,
    (checkForwardPort lifeTwoStepSamples.columns forward p &&
      checkBackwardPort lifeTwoStepSamples.columns backward p) = true := by
  decide +kernel

private theorem highLife_closed : ∀ p : TwoStepPort,
    (checkForwardPort highLifeTwoStepSamples.columns forward p &&
      checkBackwardPort highLifeTwoStepSamples.columns backward p) = true := by
  decide +kernel

/-- The same 26-color interface works on any selected subset of cuts, with exact outer boundaries. -/
theorem twoStep_partialColors_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (word : List (Fin 128)) (selected : Fin (word.reverse.length + 1) → Prop) :
    TwoStepPlanarRight rule word ↔
      PartialColorPath (twoStepPortTable rule) lifeTwoStepColors twoStepLeftBoundary twoStepRightBoundary word selected := by
  have raw :
      let model := packedEndpointMachine 144 (twoStepPortTable rule) (packedEndpointBoundary 144 twoStepLeftBoundary)
      model.emit (model.run (packedEndpointBoundary 144 twoStepRightBoundary) word) = true ↔ TwoStepPlanarRight rule word := by
    rcases supported with rfl | rfl
    · exact lifeTwoStepMachine_exact word
    · exact highLifeTwoStepMachine_exact word
  have closed (p : TwoStepPort) :
      (checkForwardPort (twoStepPortTable rule) forward p &&
        checkBackwardPort (twoStepPortTable rule) backward p) = true := by
    rcases supported with rfl | rfl
    · exact life_closed p
    · exact highLife_closed p
  simp only [Bool.and_eq_true] at closed
  exact raw.symm.trans (partialColorPath_exact (twoStepPortTable rule) lifeTwoStepColors palette_bounded
    twoStepLeftBoundary twoStepRightBoundary forward backward starts ends (fun p => (closed p).1)
    (fun p => (closed p).2) covered word selected (fun paths => raw.mpr ((twoStep_colorPath_exact rule supported word).mpr paths)))

end CVLab
