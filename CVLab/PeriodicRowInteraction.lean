import CVLab.InteractionExamples

namespace CVLab

def evenRows (row : Int → Bool) : Config :=
  fun p => (p.2 % 2 == 0) && row p.1

theorem life_evenRows_step (row : Int → Bool) : step life (evenRows row) = evenRows (rowErode row) := by
  funext p
  obtain ⟨x, y⟩ := p
  have previous : x + (-1) = x - 1 := by omega
  have parity : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases parity with even | odd
  · have here : (y % 2 == 0) = true := by simp [even]
    have below : ((y + -1) % 2 == 0) = false := by
      rw [show (y + -1) % 2 = 1 by omega]
      decide
    have above : ((y + 1) % 2 == 0) = false := by
      rw [show (y + 1) % 2 = 1 by omega]
      decide
    simp only [step, neighborCount, moore, add, evenRows, previous, Int.add_zero, here, below, above,
      Bool.true_and, Bool.false_and, List.filter_cons, List.filter_nil, Bool.false_eq_true, if_false, rowErode]
    cases row (x - 1) <;> cases row x <;> cases row (x + 1) <;> rfl
  · have here : (y % 2 == 0) = false := by simp [odd]
    have below : ((y + -1) % 2 == 0) = true := by
      rw [show (y + -1) % 2 = 0 by omega]
      decide
    have above : ((y + 1) % 2 == 0) = true := by
      rw [show (y + 1) % 2 = 0 by omega]
      decide
    simp only [step, neighborCount, moore, add, evenRows, previous, Int.add_zero, here, below, above,
      Bool.true_and, Bool.false_and, List.filter_cons, List.filter_nil, Bool.false_eq_true, if_false]
    cases row (x - 1) <;> cases row x <;> cases row (x + 1) <;> rfl

theorem life_evenRows_evolve (row : Int → Bool) (time : Nat) :
    evolve life time (evenRows row) = evenRows (iterate rowErode time row) := by
  induction time with
  | zero => rfl
  | succ time ih => rw [evolve, ih, life_evenRows_step, iterate]

theorem highLife_evenRows_birth :
    step highLife (evenRows (fun _ => true)) (0, 1) = true := by decide +kernel

theorem life_periodic_columns_sharp (time : Nat) :
    SlotDegree (2 * time + 1) (finiteColumnsOutput (n := 2 * time + 1) life time (time, 0)) ∧
      ∀ degree, degree < 2 * time + 1 →
        ¬ SlotDegree degree (finiteColumnsOutput (n := 2 * time + 1) life time (time, 0)) := by
  constructor
  · simpa only [List.length_finRange] using
      slotDegree_of_complete_support (List.finRange (2 * time + 1)) mem_finRange
        (finiteColumnsOutput life time (time, 0))
  · intro degree small assumed
    let n := 2 * time + 1
    let restrict : Fin n → Bool → Int → Bool := fun _ active y =>
      decide (-(time : Int) ≤ y ∧ y ≤ (time : Int)) && ((y % 2 == 0) && active)
    have bounded := slotDegree_pullback restrict assumed
    have same : (fun states : Fin n → Bool =>
        finiteColumnsOutput life time (time, 0) (fun i => restrict i (states i))) = rowCenter life time := by
      funext states
      have init : agreeWithin time ((time : Int),0)
          (fun q : Point => finiteRow n (fun i => restrict i (states i) q.2) q.1)
          (evenRows (finiteRow n states)) := by
        intro q near
        have vertical : -(time : Int) ≤ q.2 ∧ q.2 ≤ (time : Int) := by omega
        have insideBand : decide (-(time : Int) ≤ q.2 ∧ q.2 ≤ (time : Int)) = true :=
          decide_eq_true vertical
        by_cases inside : 0 ≤ q.1 ∧ q.1 < (n : Int)
        · simp only [finiteRow, dif_pos inside, evenRows, restrict, insideBand, Bool.true_and]
        · simp only [finiteRow, dif_neg inside, evenRows, Bool.and_false]
      unfold finiteColumnsOutput
      rw [evolve_local life time init, life_evenRows_evolve, rowCenter_agrees_erosion life (Or.inl rfl)]
      rfl
    rw [same] at bounded
    exact (rowCenter_exact_slot_degree life (Or.inl rfl) time).2 degree small bounded

end CVLab
