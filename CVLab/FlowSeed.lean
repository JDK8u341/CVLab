import CVLab.FiniteCapacityBound

namespace CVLab.FiniteCapacityFlow

/-- Start a residual search with an existing flow on the original capacity network. -/
def Network.seed (net : Network) (sent : Nat → Nat → Nat) : Network :=
  Network.ofFn net.size (fun i j => net.capacity i j-sent i j+sent j i)

theorem Network.seed_square (net : Network) (sent : Nat → Nat → Nat) : (net.seed sent).Square :=
  @Network.square_ofFn net.size (fun i j => net.capacity i j-sent i j+sent j i)

@[simp] theorem Network.seed_size (net : Network) (sent : Nat → Nat → Nat) : (net.seed sent).size = net.size :=
  Network.size_ofFn ..

theorem Network.seed_ofFn (size : Nat) (capacity sent : Nat → Nat → Nat) :
    (Network.ofFn size capacity).seed sent =
      Network.ofFn size (fun i j => capacity i j-sent i j+sent j i) := by
  unfold Network.seed
  rw [Network.size_ofFn]
  unfold Network.ofFn
  congr 1
  apply Array.ext
  · simp
  · intro i left right
    simp only [Array.getElem_ofFn]
    apply Array.ext
    · simp
    · intro j lower upper
      simp only [Array.getElem_ofFn]
      have hi : i < size := by simpa using left
      have hj : j < size := by simpa using lower
      have eq := Network.capacity_ofFn size capacity hi hj
      exact congrArg (fun x => x-sent i j+sent j i) eq

theorem Network.seed_capacity (net : Network) (square : net.Square) (sent : Nat → Nat → Nat)
    (fits : ∀ i j, sent i j ≤ net.capacity i j) (i j : Nat) :
    (net.seed sent).capacity i j = net.capacity i j-sent i j+sent j i := by
  by_cases inside : i < net.size ∧ j < net.size
  · exact Network.capacity_ofFn _ _ inside.1 inside.2
  · have absent (a b : Nat) (room : ¬ (a < net.size ∧ b < net.size)) : net.capacity a b = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (fun pos => room (net.capacity_bounds square pos)))
    have zero := absent i j inside
    have reverse := absent j i (fun h => inside ⟨h.2,h.1⟩)
    have none : (net.seed sent).capacity i j = 0 := by
      apply Nat.eq_zero_of_le_zero (Nat.le_of_not_lt ?_)
      intro pos
      have found := (net.seed sent).capacity_bounds (net.seed_square sent) pos
      exact inside (by simpa only [Network.seed_size] using found)
    have sentI := fits i j
    have sentJ := fits j i
    omega

private theorem sum_maps_add (xs : List Nat) (f g : Nat → Nat) :
    (xs.map (fun i => f i+g i)).sum = (xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simp [ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem Network.seed_conserved (net : Network) (square : net.Square) (sent : Nat → Nat → Nat)
    (fits : ∀ i j, sent i j ≤ net.capacity i j) (source sink : Nat)
    (balanced : ∀ i, i ≠ source → i ≠ sink →
      ((List.range net.size).map (sent i)).sum = ((List.range net.size).map (fun j => sent j i)).sum) :
    Conserved net (net.seed sent) source sink := by
  refine ⟨net.seed_size sent,?_,?_⟩
  · intro i j
    rw [net.seed_capacity square sent fits i j,net.seed_capacity square sent fits j i]
    have := fits i j
    have := fits j i
    omega
  · intro i noStart noEnd
    unfold Network.rowTotal
    rw [net.seed_size]
    rw [show (net.seed sent).capacity i = (fun j => net.capacity i j-sent i j+sent j i) from
      funext (net.seed_capacity square sent fits i),sum_maps_add]
    rw [← balanced i noStart noEnd,← sum_maps_add]
    exact congrArg List.sum (List.map_congr_left (fun j _ => Nat.sub_add_cancel (fits i j)))

end CVLab.FiniteCapacityFlow
