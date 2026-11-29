import CVLab.FinitePatterns

namespace CVLab

abbrev within (radius : Nat) (p q : Point) : Prop :=
  p.1 - radius ≤ q.1 ∧ q.1 ≤ p.1 + radius ∧
  p.2 - radius ≤ q.2 ∧ q.2 ≤ p.2 + radius

def agreeWithin (radius : Nat) (p : Point) (x y : Config) : Prop :=
  ∀ q, within radius p q → x q = y q

theorem step_local (r : Rule) {p : Point} {x y : Config} (h : agreeWithin 1 p x y) :
    step r x p = step r y p := by
  unfold step neighborCount
  have center := h p (by omega)
  have neighbors : (moore.filter fun d => x (add p d)) = (moore.filter fun d => y (add p d)) := by
    apply List.filter_congr
    intro d hd
    apply h
    have bounds := moore_bounds hd
    simp only [add]
    omega
  rw [center, neighbors]

theorem evolve_local (r : Rule) (time : Nat) {p : Point} {x y : Config}
    (h : agreeWithin time p x y) : evolve r time x p = evolve r time y p := by
  induction time generalizing p with
  | zero => exact h p (by omega)
  | succ time ih =>
    apply step_local r
    intro q near
    apply ih
    intro z nearest
    apply h
    omega

end CVLab
