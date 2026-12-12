import CVLab.PairMoments

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

def Row.Flat (r : Row) : Prop := r.p.left = 0 ∧ r.p.right = 0

def Row.Parallel (r s : Row) : Prop :=
  r.p.left * s.p.right = s.p.left * r.p.right

instance (r : Row) : Decidable r.Flat := by unfold Row.Flat; infer_instance
instance (r s : Row) : Decidable (r.Parallel s) := by unfold Row.Parallel; infer_instance

variable {r s : Row} {u v x y : Nat}

private theorem dot_eq (hx : r.Holds u v) (hy : r.Holds x y) :
    r.p.left*u + r.p.right*v = r.p.left*x + r.p.right*y := by
  simp only [Row.Holds,Plan.atWidth] at hx hy
  omega

/-- Multiply the two directions into a common scale, cancelling only
    the positive multiplier on the conclusion. -/
private theorem agree_scaled {a b : Nat} (pos : 0 < a)
    (left : a*s.p.left = b*r.p.left) (right : a*s.p.right = b*r.p.right)
    (hx : r.Holds u v) (hy : r.Holds x y) (sy : s.Holds x y) : s.Holds u v := by
  have eq : s.p.left*u + s.p.right*v = s.p.left*x + s.p.right*y := by
    apply Nat.eq_of_mul_eq_mul_left pos
    simp only [Nat.mul_add,← Nat.mul_assoc,left,right]
    simpa only [Nat.mul_add,← Nat.mul_assoc] using congrArg (b * ·) (dot_eq hx hy)
  simp only [Row.Holds,Plan.atWidth,Nat.add_assoc] at sy ⊢
  rw [eq,sy]

/-- A shared witness fixes the offset between parallel equations.
    The second equation is allowed to have two zero coefficients. -/
theorem Row.agree (nonflat : ¬ r.Flat) (parallel : r.Parallel s)
    (hx : r.Holds u v) (hy : r.Holds x y) (sy : s.Holds x y) : s.Holds u v := by
  by_cases pos : 0 < r.p.left
  · exact agree_scaled pos (Nat.mul_comm _ _) parallel hx hy sy
  · have other : 0 < r.p.right := by unfold Flat at nonflat; omega
    apply agree_scaled (b := s.p.right) other _ (Nat.mul_comm _ _) hx hy sy
    rw [Nat.mul_comm r.p.right,Nat.mul_comm s.p.right]
    exact parallel.symm

private theorem cancel_cross {a b : Nat} (diff : a ≠ b)
    (eq : a*u + b*x = a*x + b*u) : u = x := by
  rcases Nat.lt_or_gt_of_ne diff with lt | gt
  · rw [← Nat.sub_add_cancel (Nat.le_of_lt lt),Nat.add_mul,Nat.add_mul] at eq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < b-a) (by omega)
  · rw [← Nat.sub_add_cancel (Nat.le_of_lt gt),Nat.add_mul,Nat.add_mul] at eq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a-b) (by omega)

/-- Eliminate the second coordinate without division or signed subtraction. -/
private theorem eliminate {a b c d : Nat} (diff : a*d ≠ c*b)
    (first : a*u+b*v = a*x+b*y) (second : c*u+d*v = c*x+d*y) : u = x := by
  have p := congrArg (d * ·) first
  have q := congrArg (b * ·) second
  simp only [Nat.mul_add,← Nat.mul_assoc] at p q
  rw [Nat.mul_comm d a,Nat.mul_comm d b] at p
  rw [Nat.mul_comm b c] at q
  exact cancel_cross diff (by omega)

/-- Two nonparallel constraints can share at most one pair of widths. -/
theorem Row.unique (diff : ¬ r.Parallel s) (hx : r.Holds u v) (sx : s.Holds u v)
    (hy : r.Holds x y) (sy : s.Holds x y) : u = x ∧ v = y := by
  have p := dot_eq hx hy
  have q := dot_eq sx sy
  unfold Parallel at diff
  refine ⟨eliminate diff p q,?_⟩
  rw [Nat.add_comm (r.p.left*u),Nat.add_comm (r.p.left*x)] at p
  rw [Nat.add_comm (s.p.left*u),Nat.add_comm (s.p.left*x)] at q
  rw [Nat.mul_comm r.p.left,Nat.mul_comm s.p.left] at diff
  exact eliminate diff q p

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure
