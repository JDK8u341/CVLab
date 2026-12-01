import CVLab.OneColumnTwoStepBudget

namespace CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep

open WeightedChoiceCode

private def leading (state : State) : Nat :=
  6 * total 16 (fun i => if (stateMask state).getLsbD i.val then 1 else 0)

private def correction (state : State) : Nat :=
  if state == start then 2 else if state == 5 || state == 12 then 1 else 0

private theorem leading_double (state : State) :
    total 22 (fun tag => leading (machine.next state tag)) = 2 * leading state := by
  revert state
  decide +kernel

private theorem correction_fixed (state : State) :
    total 22 (fun tag => correction (machine.next state tag)) = correction state := by
  revert state
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 0 in
private theorem count_base (state : State) :
    machine.count 5 state + correction state = machine.count 2 state * 2 + leading state * 4 := by
  revert state
  decide +kernel

private theorem count_step_three (height : Nat) (state : State) :
    machine.count (height+5) state + correction state =
      machine.count (height+2) state * 2 + leading state * 2^(height+2) := by
  induction height generalizing state with
  | zero => exact count_base state
  | succ height prior =>
    have aggregate := congrArg (total 22) (funext (fun tag => prior (machine.next state tag)))
    rw [total_add,total_add,total_mul_right,total_mul_right,correction_fixed,leading_double,
      ← machine.count_succ,← machine.count_succ] at aggregate
    rw [Nat.pow_succ]
    simpa only [Nat.mul_comm 2 (leading state),Nat.mul_assoc,Nat.mul_left_comm 2,
      Nat.mul_comm 2 (2^(height+2))] using aggregate

def deficit (height : Nat) : Nat := 2^(height+4) - size height

/-- The number of identifications obeys a scalar recurrence from height two. -/
theorem deficit_step (height : Nat) : deficit (height+5) = 2 * deficit (height+2) + 2 := by
  have recurrence := count_step_three height start
  change size (height+5) + 2 = size (height+2) * 2 + 96 * 2^(height+2) at recurrence
  have upperOld := size_upper (height+2)
  have upperNew := size_upper (height+5)
  have oldPower : 2^(height+2+4) = 16 * 2^(height+2) := by
    rw [Nat.pow_add,Nat.mul_comm]
  have newPower : 2^(height+5+4) = 128 * 2^(height+2) := by
    change 2^((height+2)+7) = _
    rw [Nat.pow_add,Nat.mul_comm]
  unfold deficit
  rw [newPower,oldPower]
  rw [newPower] at upperNew
  rw [oldPower] at upperOld
  omega

end CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep
