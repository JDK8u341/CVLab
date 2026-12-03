import CVLab.DelayedBlockPromisedCapacity
import CVLab.DelayedBlockPromisedFixed
import CVLab.DelayedBlockPromisedUpper

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ProbeComplexity

open AdaptiveCellQueries

/-- Width zero has no promised inputs. For widths one and two the number
    of possible nonempty planes already forces the full two-probe budget. -/
def promisedBudget : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | k+3 => 2*k+5

def PromisedState : Nat → Type
  | 0 | 1 | 2 => List Point × List Bool
  | _+3 => CellQueryPlan.Plan Config

def promisedPolicy (high : Bool) : (n : Nat) → Policy (PromisedState n) Config
  | 0 => identifyPolicy high 0
  | 1 => identifyPolicy high 1
  | 2 => identifyPolicy high 2
  | k+3 => CellQueryPlan.policy (PromisedUpper.plan high k)

theorem promisedPolicy_exact {high : Bool} (atlas : Atlas high) (n : Nat) :
    IdentifiesNonempty atlas n (promisedBudget n) (promisedPolicy high n) := by
  intro a t active
  match n with
  | 0 => obtain ⟨i,_⟩ := active; exact Fin.elim0 i
  | 1 => exact congrArg Prod.snd (identify_trace atlas a t)
  | 2 => exact congrArg Prod.snd (identify_trace atlas a t)
  | k+3 =>
    have result := CellQueryPlan.policy_trace (PromisedUpper.plan high k) (renderRule atlas a t)
      (2*k+5) (PromisedUpper.plan_depth high k)
    rw [PromisedUpper.plan_exact atlas a t active] at result
    exact result

/-- The optimal worst-case query budget on the nonempty promise, for
    policies receiving no advice about the payload or its clock. -/
theorem promised_budget_iff {high : Bool} (atlas : Atlas high) (n budget : Nat) :
    (∃ (State : Type) (p : Policy State Config), IdentifiesNonempty atlas n budget p) ↔
      promisedBudget n ≤ budget := by
  constructor
  · rintro ⟨State,p,correct⟩
    match n with
    | 0 => exact Nat.zero_le _
    | 1 => exact promised_one_lower atlas budget p correct
    | 2 => exact promised_two_lower atlas budget p correct
    | k+3 =>
      have low := promised_lower atlas (k+3) budget p correct
      change 2*k+5 ≤ budget
      omega
  · intro enough
    refine ⟨_,promisedPolicy high n,?_⟩
    intro a t active
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le enough
    exact finished_add _ _ _ _ extra _ (promisedPolicy_exact atlas n a t active)

theorem adaptivity_saves_one (k : Nat) : promisedBudget (k+3)+1 = 2*(k+3) := by
  simp [promisedBudget,Nat.mul_add]

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ProbeComplexity
