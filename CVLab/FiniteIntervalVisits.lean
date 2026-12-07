import Std

namespace CVLab.FiniteIntervalVisits

/-- The number of requested endpoints strictly inside their enclosing interval. -/
def fringes (length offset count : Nat) : Nat :=
  (if offset = 0 then 0 else 1) + (if offset+count = length then 0 else 1)

theorem positive_fringe (proper : ¬ (offset = 0 ∧ count = length)) :
    0 < fringes length offset count := by
  unfold fringes
  by_cases first : offset = 0 <;> by_cases last : offset+count = length <;> simp_all

theorem fringes_left {l r offset count : Nat} (inside : offset+count ≤ l) :
    fringes l offset count ≤ fringes (l+r) offset count := by
  unfold fringes
  apply Nat.add_le_add_left
  by_cases ends : offset+count = l
  · simp [ends]
  · have openRight : offset+count ≠ l+r := by omega
    simp [ends,openRight]

theorem fringes_right {l r offset count : Nat} (inside : l ≤ offset) :
    fringes r (offset-l) count ≤ fringes (l+r) offset count := by
  have ends : offset-l+count = r ↔ offset+count = l+r := by omega
  unfold fringes
  simp only [ends]
  apply Nat.add_le_add_right
  by_cases first : offset = 0
  · have lo : l = 0 := by omega
    simp [first,lo]
  · simp only [first,if_false]
    split <;> decide

theorem fringes_cross {l r offset count : Nat} (starts : offset < l) (crosses : l < offset+count) :
    fringes l offset (l-offset) + fringes r 0 (count-(l-offset)) = fringes (l+r) offset count := by
  have leftEnd : offset+(l-offset) = l := by omega
  have rightEnd : count-(l-offset) = r ↔ offset+count = l+r := by omega
  simp [fringes,leftEnd,rightEnd]

theorem visits_one_child {steps h f H F : Nat} (sub : h ≤ H) (fringe : f ≤ F) (positive : 0 < F)
    (calls : steps ≤ 1+2*h*f) : steps+1 ≤ 1+2*(H+1)*F := by
  have bound : 2*h*f ≤ 2*H*F := Nat.mul_le_mul (Nat.mul_le_mul_left _ sub) fringe
  have expansion : 2*(H+1)*F = 2*H*F+2*F := by rw [Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

theorem visits_two_children {u v hl hr f g : Nat}
    (left : u ≤ 1+2*hl*f) (right : v ≤ 1+2*hr*g) (positive : 0 < f+g) :
    u+v+1 ≤ 1+2*(max hl hr+1)*(f+g) := by
  let H := max hl hr
  have lBound : 2*hl*f ≤ 2*H*f := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
  have rBound : 2*hr*g ≤ 2*H*g := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  have union : 2*H*(f+g) = 2*H*f+2*H*g := Nat.mul_add _ _ _
  have expansion : 2*(H+1)*(f+g) = 2*H*(f+g)+2*(f+g) := by
    have factor : 2*(H+1) = 2*H+2 := by omega
    rw [factor,Nat.add_mul]
  change u+v+1 ≤ 1+2*(H+1)*(f+g)
  omega

theorem fringes_le_two (length offset count : Nat) : fringes length offset count ≤ 2 := by
  unfold fringes
  split <;> split <;> decide

/-- If both window endpoints move right, the same clipping of two nested
scopes must already be one whole scope. Two proper clippings cannot coincide. -/
theorem shifted_nested_clippings {a b c d lo hi lo' hi' : Nat}
    (starts : a < c) (ends : b < d)
    (nested : (lo ≤ lo' ∧ hi' ≤ hi) ∨ (lo' ≤ lo ∧ hi ≤ hi'))
    (sameStart : max a lo = max c lo') (sameEnd : min b hi = min d hi') :
    (max a lo = lo ∧ min b hi = hi) ∨ (max c lo' = lo' ∧ min d hi' = hi') := by
  omega

end CVLab.FiniteIntervalVisits
