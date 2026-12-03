import CVLab.AdaptiveCellQueries
import CVLab.DelayedBlockRectangleProbeLower

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ProbeComplexity

open AdaptiveCellQueries

/-- State and update functions may depend on the known width and rule. The
    initial state is fixed before the unknown plane or its clock is supplied. -/
def Identifies {high : Bool} (atlas : Atlas high) (n budget : Nat) (policy : Policy State Config) : Prop :=
  ∀ (a : Slice n) (t : Nat), (AdaptiveCellQueries.trace policy (renderRule atlas a t) policy.start budget).2 =
    some (renderRule atlas a t)

/-- Even the particular execution on the dark plane must make at least 2n
    actual queries. All internal computation and all state are unrestricted. -/
theorem dark_trace_lower {high : Bool} (atlas : Atlas high) (n budget : Nat) (policy : Policy State Config)
    (correct : Identifies atlas n budget policy) :
    2*n ≤ (AdaptiveCellQueries.trace policy (fun _ => false) policy.start budget).1.length := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨a,t,dark,different⟩ := short_dark_twin atlas n _ short
  have same := trace_congr policy (fun _ => false) (renderRule atlas a t) policy.start budget
      (fun q hq => (dark q hq).symm)
  have empty := correct (⟨[]⟩ : Slice n) 0
  rw [render_empty] at empty
  have equalAnswers := congrArg Prod.snd same
  rw [empty,correct a t] at equalAnswers
  exact different (Option.some.inj equalAnswers).symm

theorem adaptive_budget_lower {high : Bool} (atlas : Atlas high) (n budget : Nat)
    (policy : Policy State Config) (correct : Identifies atlas n budget policy) : 2*n ≤ budget :=
  Nat.le_trans (dark_trace_lower atlas n budget policy correct) (trace_length ..)

/-- Finish the physical measurements by computing the reusable finite label. -/
@[noinline] def labelPolicy (high : Bool) (n : Nat) :
    Policy (List Point × List Bool) (Fin (RuleCapacity.clockClasses n)) :=
  fixed (probeSites high n) (answersLabel n)

/-- Install the plane decoder after the label has been computed. -/
def identifyPolicy (high : Bool) (n : Nat) : Policy (List Point × List Bool) Config :=
  (labelPolicy high n).mapAnswer (RuleCapacity.readClock high)

theorem identify_trace {high : Bool} (atlas : Atlas high) (a : Slice n) (t : Nat) :
    AdaptiveCellQueries.trace (identifyPolicy high n) (renderRule atlas a t) (identifyPolicy high n).start (2*n) =
      (probeSites high n,some (renderRule atlas a t)) := by
  rw [← probeSites_length high n,identifyPolicy,trace_mapAnswer]
  simp only [labelPolicy,Policy.mapAnswer,trace_fixed,answersLabel_exact]
  change (_,some (RuleCapacity.readClock high _)) = _
  rw [RuleCapacity.readClock_exact]

/-- Exact worst-case query complexity over deterministic adaptive protocols.
    The point responses are the policy's only access to the unknown input.
    Returning a total coordinate decoder represents the full infinite plane. -/
theorem adaptive_budget_iff {high : Bool} (atlas : Atlas high) (n budget : Nat) :
    (∃ (State : Type) (policy : Policy State Config), Identifies atlas n budget policy) ↔ 2*n ≤ budget := by
  constructor
  · rintro ⟨State,policy,correct⟩
    exact adaptive_budget_lower atlas n budget policy correct
  · intro enough
    refine ⟨_,identifyPolicy high n,?_⟩
    intro a t
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le enough
    exact finished_add _ _ _ _ extra _ (congrArg Prod.snd (identify_trace atlas a t))

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ProbeComplexity
