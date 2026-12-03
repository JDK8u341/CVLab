import CVLab.CellQueryPlan
import CVLab.MonotoneSearch

namespace CVLab.MonotoneSearch

/-- Expose the bisection loop as a composable finite query plan. -/
def plan (start stop : Nat) : CellQueryPlan.Plan Nat Nat :=
  if start < stop then
    let mid := (start+stop)/2
    .ask mid (fun value => if value then plan start mid else plan (mid+1) stop)
  else .done start
termination_by stop-start
decreasing_by all_goals omega

theorem plan_run (sample : Nat → Bool) (start stop count : Nat) :
    CellQueryPlan.run sample (plan start stop) = (searchFrom sample start stop count).index := by
  by_cases range : start < stop
  · rw [plan,searchFrom,if_pos range,if_pos range]
    let mid := (start+stop)/2
    change CellQueryPlan.run sample (if sample mid then plan start mid else plan (mid+1) stop) = _
    by_cases yes : sample mid = true
    · rw [if_pos yes,if_pos yes]
      exact plan_run sample start mid (count+1)
    · rw [if_neg yes,if_neg yes]
      exact plan_run sample (mid+1) stop (count+1)
  · simp [plan,searchFrom,range,CellQueryPlan.run]
termination_by stop-start
decreasing_by all_goals (try dsimp [mid]); omega

theorem plan_congr (a b : Nat → Bool) (start stop : Nat)
    (agrees : ∀ i, start ≤ i → i < stop → a i = b i) :
    CellQueryPlan.run a (plan start stop) = CellQueryPlan.run b (plan start stop) := by
  by_cases range : start < stop
  · rw [plan,if_pos range]
    let mid := (start+stop)/2
    have low : start ≤ mid := by dsimp [mid]; omega
    have high : mid < stop := by dsimp [mid]; omega
    change CellQueryPlan.run a (if a mid then plan start mid else plan (mid+1) stop) =
      CellQueryPlan.run b (if b mid then plan start mid else plan (mid+1) stop)
    rw [agrees mid low high]
    by_cases yes : b mid = true
    · rw [if_pos yes]
      exact plan_congr a b start mid (fun i iLow iHigh => agrees i iLow (Nat.lt_trans iHigh high))
    · rw [if_neg yes]
      exact plan_congr a b (mid+1) stop (fun i iLow => agrees i (by omega))
  · simp [plan,range,CellQueryPlan.run]
termination_by stop-start
decreasing_by all_goals (try dsimp [mid]); omega

theorem plan_budget (budget start stop : Nat) (fits : stop-start < 2^budget) :
    (plan start stop).depth ≤ budget := by
  induction budget generalizing start stop with
  | zero =>
    have absent : ¬ start < stop := by simp only [Nat.pow_zero] at fits; omega
    simp [plan,absent,CellQueryPlan.depth]
  | succ budget ih =>
    by_cases range : start < stop
    · rw [plan,if_pos range]
      rw [Nat.pow_succ] at fits
      have yes := ih start ((start+stop)/2) (by omega)
      have no := ih ((start+stop)/2+1) stop (by omega)
      exact Nat.add_le_add_right ((Nat.max_le).mpr ⟨no,yes⟩) 1
    · simp [plan,range,CellQueryPlan.depth]

end CVLab.MonotoneSearch
