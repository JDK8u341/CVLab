import CVLab.FiniteBoard
import CVLab.RepeatedMiddleFeedback

namespace CVLab

private def linearFeatureCode {states : Nat} (features : List Nat) (state : Fin states) :
    Fin (2^features.length) :=
  ⟨packBits (fun i => (features[i]?.getD 0).testBit state.val) 0 features.length, packBits_bound _ _⟩

private theorem linearFeatures_preserve {states : Nat} (features : List Nat) (a b : Fin states)
    (same : linearFeatureCode features a = linearFeatureCode features b)
    {observe : Observation (Fin states)} (read : rowSpan states features observe) : observe a = observe b := by
  induction read with
  | zero => rfl
  | generator picked =>
    obtain ⟨row, present, rfl⟩ := picked
    obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp present
    have inside : index < features.length := (List.getElem?_eq_some_iff.mp atIndex).choose
    have bits := congrArg (fun c : Fin (2^features.length) => c.val.testBit index) same
    simp only [linearFeatureCode, testBit_packBits, Nat.zero_le, Nat.zero_add, true_and, if_pos inside,
      atIndex, Option.getD_some] at bits
    exact bits
  | add _ _ ihFirst ihSecond =>
    simp only [addObservation, ihFirst, ihSecond]

def repeatedMiddleFeatures (rule : Rule) (copies : Nat) : List Nat :=
  (List.finRange copies).map fun i => tabulate (fun state : MiddleRowState copies => repeatedMiddleRead rule state i.val)

/-- The 2^copies distinct reachable continuations require exactly copies GF(2) features
    for the selected second-generation sites. -/
theorem repeatedMiddle_linear_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (copies : Nat) :
    (∃ features : List Nat, features.length = copies ∧ ∀ i : Fin copies,
      rowSpan (2^copies) features (fun state => repeatedMiddleRead rule state i.val)) ∧
    ∀ (features : List Nat),
      (∀ i : Fin copies, rowSpan (2^copies) features (fun state => repeatedMiddleRead rule state i.val)) →
        copies ≤ features.length := by
  constructor
  · refine ⟨repeatedMiddleFeatures rule copies, by simp [repeatedMiddleFeatures], ?_⟩
    intro i
    refine .generator ⟨tabulate (fun state : MiddleRowState copies => repeatedMiddleRead rule state i.val), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨i,mem_finRange i,rfl⟩
    · exact (tabulate_observation _).symm
  · intro features read
    have count := repeatedMiddle_code_minimum rule supported (linearFeatureCode features)
      (fun a b equal i present => linearFeatures_preserve features a b equal (read ⟨i,present⟩))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp count

end CVLab
