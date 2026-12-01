import CVLab.OneColumnTwoStepCode

namespace CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep

open WeightedChoiceCode

private def openWeight (state : State) (tag : Label) : Nat :=
  if machine.final (machine.next state tag) then 1 else 0

private theorem two_choices (state : State) :
    machine.final state = true → 2 ≤ total 22 (openWeight state) := by
  revert state
  decide +kernel

private theorem start_choices : total 22 (openWeight start) = 22 := by
  decide +kernel

private theorem count_open_lower (height : Nat) (state : State) (openState : machine.final state = true) :
    2^height ≤ machine.count height state := by
  induction height generalizing state with
  | zero => simp only [Nat.pow_zero,machine.count_zero,openState,if_true,Nat.le_refl]
  | succ height prior =>
    have bound := total_mono 22 (fun tag => openWeight state tag * 2^height)
      (fun tag => machine.count height (machine.next state tag)) (by
        intro tag
        unfold openWeight
        cases test : machine.final (machine.next state tag)
        · simp only [test,Bool.false_eq_true,if_false,Nat.zero_mul,Nat.zero_le]
        · simpa only [test,if_true,Nat.one_mul] using prior (machine.next state tag) test)
    rw [total_mul_right,← machine.count_succ] at bound
    rw [Nat.pow_succ']
    exact Nat.le_trans (Nat.mul_le_mul_right _ (two_choices state openState)) bound

theorem size_lower (height : Nat) : 22 * 2^height ≤ size (height+1) := by
  have bound := total_mono 22 (fun tag => openWeight start tag * 2^height)
    (fun tag => machine.count height (machine.next start tag)) (by
      intro tag
      unfold openWeight
      cases test : machine.final (machine.next start tag)
      · simp only [test,Bool.false_eq_true,if_false,Nat.zero_mul,Nat.zero_le]
      · simpa only [test,if_true,Nat.one_mul] using count_open_lower height (machine.next start tag) test)
  rw [total_mul_right,start_choices,← machine.count_succ] at bound
  exact bound

theorem size_upper (height : Nat) : size height ≤ 2^(height+4) := by
  apply (exact_code_size false height _).mp
  refine ⟨fun port => (pack port).toFin,(exact_iff false _).mpr ?_⟩
  intro a b same
  have packed : pack a = pack b := BitVec.eq_of_toNat_eq (congrArg Fin.val same)
  rw [← bits_pack a,← bits_pack b,packed]

/-- Exact fixed bit budget for every nonempty observation strip. -/
theorem minimum_bits (high : Bool) (height bits : Nat) (positive : 0 < height) :
    (∃ code : Port height → Fin (2^bits), ExactCutCode (acceptsRequest high) (acceptsRequest high) code) ↔
      height+4 ≤ bits := by
  rw [exact_code_size]
  constructor
  · intro enough
    cases height with
    | zero => omega
    | succ height =>
      apply Nat.le_of_not_gt
      intro short
      have power := Nat.pow_le_pow_right (show 0 < 2 by decide) (show bits ≤ height+4 by omega)
      have lower := Nat.le_trans (size_lower height) (Nat.le_trans enough power)
      rw [Nat.pow_add,show 2^4 = 16 by decide,Nat.mul_comm (2^height) 16] at lower
      have pos := Nat.pow_pos (show 0 < 2 by decide) (n := height)
      omega
  · intro enough
    exact Nat.le_trans (size_upper height) (Nat.pow_le_pow_right (by decide) enough)

end CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep
