import CVLab.FrontSixthManyMeasure
import CVLab.AffineCore

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many

open AffineCore
open FrontStream (span)

variable {n : Nat}

def Request.equation (r : Request n) : Equation n :=
  let p := r.plan
  ⟨(p.constant : Int) - r.target,fun i => (p.coeff i : Int)⟩

private theorem int_sum (f : Fin n → Nat) (is : List (Fin n)) :
    (is.map (fun i => (f i : Int))).sum = ((is.map f).sum : Nat) := by
  induction is with
  | nil => simp
  | cons i is ih => simp only [List.map_cons,List.sum_cons,ih,Int.ofNat_add]

theorem Request.equation_iff (r : Request n) (x : Fin n → Nat) :
    r.equation.eval (fun i => (x i : Int)) = 0 ↔ r.plan.eval x = r.target := by
  simp only [equation,Equation.eval,Plan.eval,← Int.ofNat_mul]
  rw [int_sum (fun i => r.plan.coeff i * x i)]
  omega

def core (rs : List (Request n)) := extract Request.equation rs

theorem core_subset (rs : List (Request n)) : core rs ⊆ rs := (extract_spec _ _).1

theorem core_length (rs : List (Request n)) : (core rs).length ≤ n+1 := (extract_spec _ _).2.1

theorem core_widths (rs : List (Request n)) (x : Fin n → Nat) :
    (∀ r ∈ core rs, r.plan.eval x = r.target) ↔ ∀ r ∈ rs, r.plan.eval x = r.target := by
  simpa only [Satisfies,Request.equation_iff,core] using
    (extract_spec Request.equation rs).2.2 (fun i => (x i : Int))

theorem core_inputs (rs : List (Request n)) (x : Fin n → Input) :
    (∀ r ∈ core rs, r.holds x) ↔ ∀ r ∈ rs, r.holds x := by
  simp only [Request.holds_iff]
  exact core_widths _ _

def Joint (rs : List (Request n)) (z : Fin n → Nat) (x : Fin n → Input) : Prop :=
  (∀ i, Universal.compile (x i) = z i) ∧ ∀ r ∈ rs, r.holds x

def Feasible (rs : List (Request n)) (z : Fin n → Nat) : Prop := ∃ x, Joint rs z x

theorem core_joint (rs : List (Request n)) (z : Fin n → Nat) (x : Fin n → Input) :
    Joint (core rs) z x ↔ Joint rs z x := by
  rw [Joint,Joint,core_inputs]

theorem core_exact (rs : List (Request n)) (z : Fin n → Nat) :
    Feasible (core rs) z ↔ Feasible rs z := by
  simp only [Feasible,core_joint]

/-- The ambient set of allowed assignments can include any further
    correlations, even those that are not affine. -/
theorem local_restricted (rs : List (Request n)) (allowed : (Fin n → Input) → Prop) :
    (∃ x, allowed x ∧ ∀ r ∈ rs, r.holds x) ↔
      ∀ sub : List (Request n), sub ⊆ rs → sub.length ≤ n+1 →
        ∃ x, allowed x ∧ ∀ r ∈ sub, r.holds x := by
  constructor
  · rintro ⟨x,ok,hit⟩ sub incl _
    exact ⟨x,ok,fun r mem => hit r (incl mem)⟩
  · intro small
    obtain ⟨x,ok,hit⟩ := small _ (core_subset rs) (core_length rs)
    exact ⟨x,ok,(core_inputs rs x).mp hit⟩

theorem local_iff (rs : List (Request n)) (z : Fin n → Nat) :
    Feasible rs z ↔ ∀ sub : List (Request n), sub ⊆ rs → sub.length ≤ n+1 → Feasible sub z :=
  local_restricted rs (fun x => ∀ i, Universal.compile (x i) = z i)

/-- All omitted output placements can still be restored at their true cuts. -/
theorem restore_all {rs : List (Request n)} {z : Fin n → Nat} {x : Fin n → Input}
    (ok : Joint (core rs) z x) {r : Request n} (member : r ∈ rs) :
    Universal.lift? (r.relative z) r.target = some (Dense.Layout.compile (r.expand x)) := by
  have full := (core_joint _ _ _).mp ok
  exact r.lift_output full.1 (full.2 r member)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many
