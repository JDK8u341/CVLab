import CVLab.Certificates.ThreeStepCutCliqueLife
import CVLab.Certificates.ThreeStepCutCliqueHighLife
import CVLab.ThreeStepColorPaths
import CVLab.EndpointCutExactColor

namespace CVLab

def threeStepCutLeft (rule : Rule) := EndpointLeftContext (threeStepTable rule) (quietLeftBoundary ∘ threeStepIndex.portAt)
def threeStepCutRight (rule : Rule) := EndpointRightContext (threeStepTable rule) (quietRightBoundary ∘ threeStepIndex.portAt)

private def findThreeStepColor (p : Fin 165) : Option (Fin 80) :=
  (List.finRange 80).find? fun c => (colorClass threeStepColors c).testBit p.val

def threeStepCutCode (p : Fin 165) : Fin 80 := (findThreeStepColor p).getD 0

private theorem threeStepCutCode_in_class (p : Fin 165) :
    (colorClass threeStepColors (threeStepCutCode p)).testBit p.val = true := by
  cases found : findThreeStepColor p with
  | none =>
    obtain ⟨c,yes⟩ := threeStepPalette_covers p
    have impossible := List.find?_eq_none.mp (show (List.finRange 80).find? _ = none from found) c (mem_finRange c)
    exact False.elim (impossible yes)
  | some c =>
    have hit := List.find?_some (p := fun c : Fin 80 => (colorClass threeStepColors c).testBit p.val) found
    simpa only [threeStepCutCode, found, Option.getD_some] using hit

theorem threeStepCut_joins (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (left right : List (Fin 128)) :
    SharedPort (threeStepCutLeft rule) (threeStepCutRight rule) left right ↔ QuietPlanarRight rule 2 (right ++ left) := by
  have joins := (endpointContexts_exact (threeStepTable rule)
    (quietLeftBoundary ∘ threeStepIndex.portAt) (quietRightBoundary ∘ threeStepIndex.portAt) right left).symm
  rcases supported with rfl | rfl
  · exact joins.trans (lifeThreeStepMachine_exact _)
  · exact joins.trans (highLifeThreeStepMachine_exact _)

theorem threeStepCutCode_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ExactCutCode (threeStepCutLeft rule) (threeStepCutRight rule) threeStepCutCode := by
  apply exactCutCode_of_colorLanguage (threeStepTable rule) threeStepColors threeStepCutCode
    threeStepCutCode_in_class threeStepPalette_bounded
  intro word
  dsimp only
  intro fits
  rcases supported with rfl | rfl
  · exact (lifeThreeStepMachine_exact word).mpr ((life_three_step_colors_exact word).mp fits)
  · exact (highLifeThreeStepMachine_exact word).mpr ((highLife_three_step_colors_exact word).mp fits)

theorem threeStepCutCode_lower (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (encode : Fin 165 → Fin classes)
    (exactCode : ExactCutCode (threeStepCutLeft rule) (threeStepCutRight rule) encode) : 80 ≤ classes := by
  rcases supported with rfl | rfl
  · exact ThreeStepCutLife.lower encode exactCode
  · exact ThreeStepCutHighLife.lower encode exactCode

/-- Exact codes on the retained interface exist precisely from size 80 onward. -/
theorem threeStepCutCode_exists_iff (rule : Rule) (supported : rule = life ∨ rule = highLife) (classes : Nat) :
    (∃ encode : Fin 165 → Fin classes,
      ∀ l r, SharedCode (threeStepCutLeft rule) (threeStepCutRight rule) encode l r ↔
        QuietPlanarRight rule 2 (r ++ l)) ↔ 80 ≤ classes := by
  constructor
  · rintro ⟨encode,preserves⟩
    exact threeStepCutCode_lower rule supported encode
      (fun l r => (preserves l r).trans (threeStepCut_joins rule supported l r).symm)
  · intro enough
    let encode (p : Fin 165) : Fin classes := ⟨(threeStepCutCode p).val, Nat.lt_of_lt_of_le (threeStepCutCode p).isLt enough⟩
    have enlarged : ExactCutCode (threeStepCutLeft rule) (threeStepCutRight rule) encode := by
      apply (exactCutCode_iff_conflicts _ _ encode).mpr
      intro a b conflict same
      have lower := (exactCutCode_iff_conflicts _ _ threeStepCutCode).mp (threeStepCutCode_exact rule supported)
      have equal := congrArg (fun c : Fin classes => c.val) same
      exact lower a b conflict (Fin.ext equal)
    exact ⟨encode,fun l r => (enlarged l r).trans (threeStepCut_joins rule supported l r)⟩

end CVLab
