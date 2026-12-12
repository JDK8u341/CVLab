import CVLab.FrontSixthManyExactOne

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many

open AffineCore
open FrontStream (span)

variable {n : Nat}

/-- Selecting n+1 rows already certifies a contradiction, without
    checking the chosen actions or trying any assignment. -/
theorem length_of_feasible {rs : List (Request n)} {z : Fin n → Nat} (ok : Feasible rs z) :
    (core rs).length ≤ n := by
  obtain ⟨x,_,all⟩ := ok
  apply consistent_length Request.equation rs (fun i => (span (x i) : Int))
  intro r mem
  exact (r.equation_iff (fun i => span (x i))).mpr ((r.holds_iff x).mp (all r mem))

namespace ExactOne

/-- Multiply every target by three. The constant point 25 now solves
    every scaled equation, even if the Boolean formula is unsatisfiable. -/
private def scaled (c : Clause n) : Request n := {c.request with target := 75}

private theorem scaled_eval (c : Clause n) (x : Fin n → Nat) :
    (scaled c).plan.eval x = x c.i + x c.j + x c.k := by
  change (((Plan.unit c.i).add (Plan.unit c.j)).add (Plan.unit c.k)).eval x = _
  rw [Plan.eval_add,Plan.eval_add,Plan.eval_unit,Plan.eval_unit,Plan.eval_unit]

private def system (c : Clause n) := (scaled c).equation

def compress (cs : List (Clause n)) := AffineCore.extract system cs

theorem compress_subset (cs : List (Clause n)) : compress cs ⊆ cs := (extract_spec _ _).1

theorem compress_length (cs : List (Clause n)) : (compress cs).length ≤ n := by
  apply consistent_length system cs (fun _ => 25)
  intro c _
  exact ((scaled c).equation_iff (fun _ => 25)).mpr (by rw [scaled_eval]; rfl)

/-- Preserving the scaled equations also preserves each used variable.
    The constant solution can be perturbed at any one coordinate. -/
theorem compress_scaled (cs : List (Clause n)) (x : Fin n → Nat) :
    (∀ c ∈ compress cs, x c.i + x c.j + x c.k = 75) ↔
      ∀ c ∈ cs, x c.i + x c.j + x c.k = 75 := by
  have eq (c : Clause n) :
      (system c).eval (fun i => (x i : Int)) = 0 ↔ x c.i + x c.j + x c.k = 75 := by
    rw [system,Request.equation_iff,scaled_eval]
    rfl
  simpa only [AffineCore.Satisfies,compress,eq] using
    (extract_spec system cs).2.2 (fun i => (x i : Int))

private theorem scaled_iff (c : Clause n) (x : Fin n → Input) :
    (system c).eval (fun i => ((3 * span (x i) : Nat) : Int)) = 0 ↔ c.request.holds x := by
  rw [system,Request.equation_iff,scaled_eval,holds]
  change 3 * span (x c.i) + 3 * span (x c.j) + 3 * span (x c.k) = 75 ↔ _
  omega

theorem compress_inputs (cs : List (Clause n)) (x : Fin n → Input) :
    (∀ c ∈ compress cs, c.request.holds x) ↔ ∀ c ∈ cs, c.request.holds x := by
  simpa only [AffineCore.Satisfies,compress,scaled_iff] using
    (extract_spec system cs).2.2 (fun i => ((3 * span (x i) : Nat) : Int))

theorem compress_joint (cs : List (Clause n)) (z : Fin n → Nat) (x : Fin n → Input) :
    Joint ((compress cs).map Clause.request) z x ↔ Joint (cs.map Clause.request) z x := by
  simp only [Joint,List.forall_mem_map,compress_inputs]

theorem compress_bits (cs : List (Clause n)) (b : Fin n → Bool) :
    Satisfies (compress cs) b ↔ Satisfies cs b := by
  obtain ⟨z,zero,len⟩ := Universal.rightZero_eight
  rw [← verify_exact zero len,← verify_exact zero len,verify_iff,verify_iff,compress_joint]

end ExactOne
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many
