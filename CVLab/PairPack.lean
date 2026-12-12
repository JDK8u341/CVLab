import CVLab.PairMoments
import CVLab.FrontSixthPairSolve

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure

/-- Exact conjunction using two consecutive multipliers. No width bound
    is needed for x and y. An oversized sum already exceeds the target. -/
theorem consecutive (x y s t k : Nat) (large : s+t < k) :
    k*x+(k+1)*y = k*s+(k+1)*t ↔ x = s ∧ y = t := by
  refine ⟨fun h => ?_,fun ⟨hx,hy⟩ => by rw [hx,hy]⟩
  rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc,← Nat.mul_add,← Nat.mul_add] at h
  have le : x+y ≤ s+t := by
    apply Nat.le_of_not_gt
    intro tooBig
    have prod : k*(s+t+1) ≤ k*(x+y) := Nat.mul_le_mul_left _ tooBig
    rw [Nat.mul_succ] at prod
    omega
  have same := congrArg (· % k) h
  dsimp only at same
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : y < k),
    Nat.mod_eq_of_lt (by omega : t < k)] at same
  have eq : x+y = s+t := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by omega)
  exact ⟨by omega,same⟩

def Row.both (r s : Row) : Row :=
  let k := r.target + s.target + 1
  (r.scale k).add (s.scale (k+1))

private theorem scaled (r : Row) (k u v : Nat) :
    (r.scale k).p.atWidth u v = k * r.p.atWidth u v := by
  simp only [Row.scale,Plan.atWidth,Nat.mul_add,Nat.mul_assoc]

private theorem added (r s : Row) (u v : Nat) :
    (r.add s).p.atWidth u v = r.p.atWidth u v + s.p.atWidth u v := by
  simp only [Row.add,Plan.atWidth,Nat.add_mul]
  omega

theorem Row.both_iff (r s : Row) (u v : Nat) :
    (r.both s).Holds u v ↔ r.Holds u v ∧ s.Holds u v := by
  rw [Holds,both]
  rw [added,scaled,scaled]
  exact consecutive _ _ r.target s.target _ (Nat.lt_succ_self _)

/-- Two levels of the conjunction suffice independently of the number
    of simultaneous observations. -/
def Moments.packed (m : Moments) : Row :=
  (m.constant.both m.left).both (m.right.both m.target)

theorem Moments.packed_iff (m : Moments) (u v : Nat) :
    m.packed.Holds u v ↔ ∀ r ∈ m.rows, r.Holds u v := by
  simp [packed,Row.both_iff,rows,and_assoc]

def Moments.solve? (m : Moments) (a b : Nat) : Option (Nat × Nat) :=
  let r := m.packed
  r.p.solve? a b r.target

theorem Moments.exact (m : Moments) (a b : Nat) :
    (m.solve? a b).isSome ↔ ∃ x y, Universal.forget x = a ∧ Universal.forget y = b ∧
      ∀ r ∈ m.rows, r.Holds (Universal.distance x) (Universal.distance y) := by
  simp only [← packed_iff]
  simp only [solve?,Plan.exact,Plan.Feasible,Row.Holds]

theorem Moments.sound (m : Moments) (hit : m.solve? a b = some (x,y)) :
    Universal.forget x = a ∧ Universal.forget y = b ∧
      ∀ r ∈ m.rows, r.Holds (Universal.distance x) (Universal.distance y) := by
  rw [← packed_iff]
  exact m.packed.p.sound hit

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.PairMeasure
