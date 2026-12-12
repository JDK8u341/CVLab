import Std

namespace CVLab.AffineCore

/-- Signed residual of one affine equation. Only the coefficients used
    during elimination need change sign. -/
structure Equation (n : Nat) where
  constant : Int
  coeff : Fin n → Int

namespace Equation

def eval (r : Equation n) (x : Fin n → Int) : Int :=
  r.constant + ((List.finRange n).map (fun i => r.coeff i * x i)).sum

def tail (r : Equation (n+1)) : Equation n :=
  ⟨r.constant, fun i => r.coeff i.succ⟩

def head (r : Equation (n+1)) := r.coeff 0

theorem split (r : Equation (n+1)) (x : Fin (n+1) → Int) :
    r.eval x = r.head*x 0 + r.tail.eval (fun i => x i.succ) := by
  simp only [eval,List.finRange_succ,List.map_cons,List.map_map,Function.comp_def,
    List.sum_cons,head,tail]
  omega

theorem no_variables (r : Equation 0) (x : Fin 0 → Int) : r.eval x = r.constant := by
  simp [eval]

def eliminate (p r : Equation (n+1)) : Equation n :=
  ⟨p.head * r.constant - r.head * p.constant,
    fun i => p.head*r.coeff i.succ - r.head*p.coeff i.succ⟩

private theorem combination (a b : Int) (f g x : Fin n → Int) (is : List (Fin n)) :
    (is.map fun i => (a*f i-b*g i)*x i).sum =
      a*(is.map fun i => f i*x i).sum - b*(is.map fun i => g i*x i).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    simp only [Int.sub_mul,Int.mul_assoc,Int.mul_add]
    omega

theorem eliminate_eval (p r : Equation (n+1)) (x : Fin n → Int) :
    (p.eliminate r).eval x = p.head * r.tail.eval x - r.head * p.tail.eval x := by
  unfold eliminate eval
  rw [combination p.head r.head (fun i => r.coeff i.succ) (fun i => p.coeff i.succ) x]
  simp only [tail,Int.mul_add]
  omega

theorem eliminate_iff (p r : Equation (n+1)) (x : Fin (n+1) → Int) (nz : p.head ≠ 0)
    (ok : p.eval x = 0) :
    (p.eliminate r).eval (fun i => x i.succ) = 0 ↔ r.eval x = 0 := by
  have identity : (p.eliminate r).eval (fun i => x i.succ) = p.head*r.eval x - r.head*p.eval x := by
    rw [eliminate_eval,p.split x,r.split x,Int.mul_add,Int.mul_add,← Int.mul_assoc,
      ← Int.mul_assoc,Int.mul_comm p.head r.head]
    omega
  rw [identity,ok,Int.mul_zero,Int.sub_zero,Int.mul_eq_zero,or_iff_right nz]

end Equation
end CVLab.AffineCore
