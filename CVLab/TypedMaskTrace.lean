import Std

namespace CVLab

/-- Compare acceptance of all label words up to a given depth between two
    pools. Equal pools need no further expansion. -/
def boundedMaskAgreement {Label : Type} (alphabet : List Label) (advance : Nat → Label → Nat) :
    Nat → Nat → Nat → Bool
  | depth, left, right =>
    if left == right then true else
      let agrees := (left == 0) == (right == 0)
      match depth with
      | 0 => agrees
      | depth+1 =>
        agrees && alphabet.all fun l => boundedMaskAgreement alphabet advance depth (advance left l) (advance right l)

private theorem maskAgreement_empty (left right : Nat) :
    ((left == 0) == (right == 0)) = true ↔ (left ≠ 0 ↔ right ≠ 0) := by
  rw [beq_iff_eq, Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact ⟨not_congr,fun h => by simpa only [Classical.not_not] using not_congr h⟩

theorem boundedMaskAgreement_iff {Label : Type} (alphabet : List Label) (advance : Nat → Label → Nat)
    (complete : ∀ l, l ∈ alphabet) (depth left right : Nat) :
    boundedMaskAgreement alphabet advance depth left right = true ↔
      ∀ word : List Label, word.length ≤ depth →
        (word.foldl advance left ≠ 0 ↔ word.foldl advance right ≠ 0) := by
  induction depth generalizing left right with
  | zero =>
    by_cases same : left = right
    · simp [boundedMaskAgreement,same]
    · have unequal : ¬ (left == right) = true := same ∘ beq_iff_eq.mp
      rw [boundedMaskAgreement,if_neg unequal,maskAgreement_empty]
      constructor
      · intro h word short
        rwa [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero short)]
      · intro h
        exact h [] (Nat.le_refl _)
  | succ depth ih =>
    by_cases same : left = right
    · simp [boundedMaskAgreement,same]
    · have unequal : ¬ (left == right) = true := same ∘ beq_iff_eq.mp
      rw [boundedMaskAgreement,if_neg unequal]
      simp only [Bool.and_eq_true_iff,maskAgreement_empty,List.all_eq_true,complete,true_implies,ih]
      constructor
      · rintro ⟨base,step⟩ word short
        cases word with
        | nil => exact base
        | cons l rest =>
          exact step l rest (Nat.le_of_succ_le_succ short)
      · intro all
        exact ⟨all [] (Nat.zero_le _),fun l rest fits => all (l::rest) (Nat.succ_le_succ fits)⟩

end CVLab
