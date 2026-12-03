import CVLab.CellQueryPlan
import CVLab.SlotInteraction

namespace CVLab.CellQueryPlan

/-- Execute only the selected branches and count actual Boolean reads. -/
def runCounted (sample : Q → Bool) : Plan α Q → α × Nat
  | .done a => (a,0)
  | .ask q next =>
    let result := runCounted sample (next (sample q))
    (result.1,result.2+1)

@[simp] theorem runCounted_value (sample : Q → Bool) (plan : Plan α Q) :
    (runCounted sample plan).1 = run sample plan := by
  induction plan with
  | done => rfl
  | ask q next ih => exact ih (sample q)

theorem counted_le_depth (sample : Q → Bool) (plan : Plan α Q) :
    (runCounted sample plan).2 ≤ plan.depth := by
  induction plan with
  | done => exact Nat.le_refl _
  | ask q next ih =>
    change (runCounted sample (next (sample q))).2+1 ≤ max (next false).depth (next true).depth+1
    cases sample q
    · exact Nat.add_le_add_right (Nat.le_trans (ih false) (Nat.le_max_left ..)) 1
    · exact Nat.add_le_add_right (Nat.le_trans (ih true) (Nat.le_max_right ..)) 1

theorem filter_partition (domain : List α) (test : α → Bool) (sign : Bool) :
    (domain.filter (fun x => test x == sign)).length +
      (domain.filter (fun x => test x == !sign)).length = domain.length := by
  induction domain with
  | nil => rfl
  | cons x rest ih => cases sign <;> cases passed : test x <;> simp_all <;> omega

/-- Count distinct decoded inputs using a budget on their actual runs. -/
theorem output_count_bound [DecidableEq α] (plan : Plan α Q) (view : α → Q → Bool)
    (domain : List α) (distinct : domain.Nodup) (budget : Nat)
    (solves : ∀ x ∈ domain, run (view x) plan = x)
    (fits : ∀ x ∈ domain, (runCounted (view x) plan).2 ≤ budget) : domain.length ≤ 2^budget := by
  induction budget generalizing plan domain with
  | zero =>
    cases plan with
    | done a =>
      have one := nodup_length_of_subset domain [a] distinct (fun x used => by simpa [run] using (solves x used).symm)
      simpa using one
    | ask q next =>
      cases domain with
      | nil => simp
      | cons x xs => have no := fits x (by simp); simp [runCounted] at no
  | succ budget ih =>
    cases plan with
    | done a =>
      have one := nodup_length_of_subset domain [a] distinct (fun x used => by simpa [run] using (solves x used).symm)
      exact Nat.le_trans one (Nat.pow_pos (by decide))
    | ask q next =>
      let part := fun reply => domain.filter (fun x => view x q == reply)
      have bound (reply : Bool) : (part reply).length ≤ 2^budget := by
        apply ih (next reply) _ (distinct.filter _)
        · intro x member
          obtain ⟨used,answer⟩ : x ∈ domain ∧ view x q = reply := by simpa [part] using member
          simpa [run,answer] using solves x used
        · intro x member
          obtain ⟨used,answer⟩ : x ∈ domain ∧ view x q = reply := by simpa [part] using member
          simpa [runCounted,answer] using fits x used
      have size : (part true).length+(part false).length = domain.length := filter_partition _ _ true
      rw [Nat.pow_succ]
      have h1 := bound true
      have h2 := bound false
      omega

theorem output_bound [DecidableEq α] (plan : Plan α Q) (view : α → Q → Bool)
    (domain : List α) (distinct : domain.Nodup) (solves : ∀ x ∈ domain, run (view x) plan = x) :
    domain.length ≤ 2^plan.depth :=
  output_count_bound plan view domain distinct plan.depth solves (fun x _ => counted_le_depth (view x) plan)

end CVLab.CellQueryPlan
