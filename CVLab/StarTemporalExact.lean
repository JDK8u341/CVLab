import CVLab.StarBranchOptimal
import CVLab.StarFeedbackCode

namespace CVLab

def StarArmAllEquivalent (rule : Rule) (arm : Fin 3) (a b : StarArmState arm) : Prop :=
  ∀ depth, StarArmEquivalent rule depth arm a b

theorem starFeedbackCode_preserves (rule : Rule) (supported : rule = life ∨ rule = highLife) (arm : Fin 3)
    (a b : StarArmState arm) (same : starArmFeedbackCode arm a = starArmFeedbackCode arm b) :
    StarArmAllEquivalent rule arm a b := by
  intro depth central arms
  rw [starRead_summary rule supported, starRead_summary rule supported]
  have starts :
      (starSummaryEncoding rule supported).encode (starInitial central (setStarArm arms arm a)) =
      (starSummaryEncoding rule supported).encode (starInitial central (setStarArm arms arm b)) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change starArmFeedbackCode j (setStarArm arms arm a j) = starArmFeedbackCode j (setStarArm arms arm b j)
      by_cases picked : j = arm
      · subst j
        simpa using same
      · simp [setStarArm_else _ _ _ _ picked]
  rw [starts]

private def starThirdProbe (rule : Rule) (arm : Fin 3) (code : Fin (starArmClasses arm)) : Nat :=
  if arm = 0 then 0 else (starRead rule 3 (if arm = 1 then 15 else 13)
    (setStarArm starZeroArms arm (starArmFeedbackRepresentative arm code))).val

private def starThirdData : Array (Array Nat) :=
  #[#[0,0,0,0], #[9,8,10,10,14], #[13,6,9,9,0,0]]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 45000000 in
private theorem starThird_checked (arm : Fin 3) (code : Fin (starArmClasses arm)) :
    starThirdProbe life arm code = starThirdData[arm.val]![code.val]! ∧
      starThirdProbe highLife arm code = starThirdData[arm.val]![code.val]! :=
  (by decide +kernel : ∀ (i : Fin 3) (value : Fin (starArmClasses i)),
    starThirdProbe life i value = starThirdData[i.val]![value.val]! ∧
      starThirdProbe highLife i value = starThirdData[i.val]![value.val]!) arm code

private def starFourthStart : StarArms := setStarArm starZeroArms 0 (starHistoryRepresentative 2 0 2)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 60000000 in
private theorem starFourth_checked :
    (starRead life 4 7 (setStarArm starFourthStart 2 (starArmFeedbackRepresentative 2 (4 : Fin 6))) = 3 ∧
      starRead life 4 7 (setStarArm starFourthStart 2 (starArmFeedbackRepresentative 2 (5 : Fin 6))) = 0) ∧
    (starRead highLife 4 7 (setStarArm starFourthStart 2 (starArmFeedbackRepresentative 2 (4 : Fin 6))) = 3 ∧
      starRead highLife 4 7 (setStarArm starFourthStart 2 (starArmFeedbackRepresentative 2 (5 : Fin 6))) = 0) := by decide +kernel

private theorem starCanonical_detect (rule : Rule) (supported : rule = life ∨ rule = highLife) (arm : Fin 3)
    (a b : Fin (starArmClasses arm))
    (same : StarArmAllEquivalent rule arm (starArmFeedbackRepresentative arm a) (starArmFeedbackRepresentative arm b)) :
    a = b := by
  have early := (starArm_equiv_iff rule supported 2 (.inr rfl) arm _ _).mp (same 2)
  have third : starThirdProbe rule arm a = starThirdProbe rule arm b := by
    unfold starThirdProbe
    split
    · rfl
    · exact congrArg Fin.val (same 3 _ starZeroArms)
  have data : starThirdData[arm.val]![a.val]! = starThirdData[arm.val]![b.val]! := by
    rcases supported with rfl | rfl
    · simpa only [(starThird_checked arm a).1, (starThird_checked arm b).1] using third
    · simpa only [(starThird_checked arm a).2, (starThird_checked arm b).2] using third
  have remaining : ∀ (i : Fin 3) (x y : Fin (starArmClasses i)),
      starHistoryCode 2 i (starArmFeedbackRepresentative i x) = starHistoryCode 2 i (starArmFeedbackRepresentative i y) →
      starThirdData[i.val]![x.val]! = starThirdData[i.val]![y.val]! →
      x = y ∨ (i = 2 ∧ ((x.val = 4 ∧ y.val = 5) ∨ (x.val = 5 ∧ y.val = 4))) := by decide +kernel
  rcases remaining arm a b early data with identical | ⟨rfl,late⟩
  · exact identical
  · have separates :
        starRead rule 4 7 (setStarArm starFourthStart 2 (starArmFeedbackRepresentative 2 (4 : Fin 6))) ≠
        starRead rule 4 7 (setStarArm starFourthStart 2 (starArmFeedbackRepresentative 2 (5 : Fin 6))) := by
      rcases supported with rfl | rfl
      · rw [starFourth_checked.1.1, starFourth_checked.1.2]
        decide
      · rw [starFourth_checked.2.1, starFourth_checked.2.2]
        decide
    have equality := same 4 7 starFourthStart
    rcases late with ⟨left,right⟩ | ⟨left,right⟩
    · have ea : a = (4 : Fin 6) := Fin.ext left
      have eb : b = (5 : Fin 6) := Fin.ext right
      rw [ea, eb] at equality
      exact (separates equality).elim
    · have ea : a = (5 : Fin 6) := Fin.ext left
      have eb : b = (4 : Fin 6) := Fin.ext right
      rw [ea, eb] at equality
      exact (separates equality.symm).elim

/-- The open arm quotient is also minimal for preserving the center in every closed context. -/
theorem starArmAll_equiv_iff (rule : Rule) (supported : rule = life ∨ rule = highLife) (arm : Fin 3)
    (a b : StarArmState arm) :
    StarArmAllEquivalent rule arm a b ↔ starArmFeedbackCode arm a = starArmFeedbackCode arm b := by
  refine ⟨?_,starFeedbackCode_preserves rule supported arm a b⟩
  intro same
  let ca := starArmFeedbackCode arm a
  let cb := starArmFeedbackCode arm b
  let lhs := starArmFeedbackRepresentative arm ca
  let rhs := starArmFeedbackRepresentative arm cb
  have left : StarArmAllEquivalent rule arm lhs a := starFeedbackCode_preserves rule supported arm _ _
    ((starArmFeedbackBehavior rule supported arm).covers ca)
  have right : StarArmAllEquivalent rule arm b rhs := starFeedbackCode_preserves rule supported arm _ _
    ((starArmFeedbackBehavior rule supported arm).covers cb).symm
  exact starCanonical_detect rule supported arm ca cb
    (fun d core rest => (left d core rest).trans ((same d core rest).trans (right d core rest)))

theorem starArmAll_code_lower (rule : Rule) (supported : rule = life ∨ rule = highLife) (arm : Fin 3)
    (encode : StarArmState arm → Fin classes)
    (preserves : ∀ a b, encode a = encode b → StarArmAllEquivalent rule arm a b) : starArmClasses arm ≤ classes := by
  let code := (starArmFeedbackBehavior rule supported arm)
  let indexed := (List.finRange (starArmClasses arm)).map (encode ∘ code.choose)
  have distinct : indexed.Nodup := by
    apply List.pairwise_map.mpr
    refine (finRange_distinct _).imp (fun apart same => apart ?_)
    have result := (starArmAll_equiv_iff rule supported arm _ _).mp (preserves _ _ same)
    change code.code (code.choose _) = code.code (code.choose _) at result
    rw [code.covers, code.covers] at result
    exact result
  have bound := nodup_length_of_subset indexed (List.finRange classes) distinct (fun c _ => mem_finRange c)
  simpa only [indexed, List.length_map, List.length_finRange] using bound

end CVLab
