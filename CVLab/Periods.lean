import CVLab.Stack

namespace CVLab

private theorem rightmost (cells : List Point) (nonempty : cells ≠ []) :
    ∃ p ∈ cells, ∀ q ∈ cells, q.1 ≤ p.1 := by
  induction cells with
  | nil => contradiction
  | cons head tail ih =>
    by_cases empty : tail = []
    · subst tail
      refine ⟨head, by simp, ?_⟩
      intro q mem
      have only : q = head := by simpa using mem
      subst q
      exact Int.le_refl _
    · obtain ⟨last, member, maximal⟩ := ih empty
      by_cases later : head.1 ≤ last.1
      · refine ⟨last, List.mem_cons_of_mem head member, ?_⟩
        intro q found
        rcases List.mem_cons.mp found with rfl | inTail
        · exact later
        · exact maximal q inTail
      · refine ⟨head, by simp, ?_⟩
        intro q found
        rcases List.mem_cons.mp found with rfl | inTail
        · exact Int.le_refl _
        · have bound := maximal q inTail
          omega

theorem finite_shift_same_x (cells : List Point) (nonempty : cells ≠ []) (a b : Point)
    (same : shift a (finitePattern cells) = shift b (finitePattern cells)) : a.1 = b.1 := by
  obtain ⟨p, member, maximal⟩ := rightmost cells nonempty
  have compare (first second : Point) (samePicture : shift first (finitePattern cells) = shift second (finitePattern cells)) :
      first.1 ≤ second.1 := by
    have coordinate : sub (add p first) first = p := by
      apply Prod.ext <;> simp [sub, add, Int.add_sub_cancel]
    have lit : shift first (finitePattern cells) (add p first) = true := by
      simp [shift, coordinate, finitePattern, List.contains_iff_mem, member]
    rw [samePicture] at lit
    have pulled := List.contains_iff_mem.mp (show cells.contains (sub (add p first) second) = true from lit)
    have limit := maximal _ pulled
    simp only [add, sub] at limit
    omega
  exact Int.le_antisymm (compare a b same) (compare b a same.symm)

theorem return_twice {r : Rule} {p : Nat} {d : Point} {x : Config} (one : returns r p d x) :
    returns r (p + p) (add d d) x := by
  have reached := repeat_return r one p
  change evolve r p x = shift d x at one
  rw [one, ← shift_add] at reached
  exact reached

theorem return_three_times {r : Rule} {p : Nat} {d : Point} {x : Config} (one : returns r p d x) :
    returns r (p + (p + p)) (add d (add d d)) x := by
  have reached := repeat_return r one (p + p)
  have two := return_twice one
  change evolve r (p + p) x = shift (add d d) x at two
  rw [two, ← shift_add] at reached
  exact reached

theorem no_shorter_unit_period_three {r : Rule} {cells : List Point} (nonempty : cells ≠ [])
    (three : returns r 3 (-1, 0) (finitePattern cells)) {p : Nat} (positive : 0 < p) (small : p < 3) :
    ¬ ∃ d, returns r p d (finitePattern cells) := by
  rintro ⟨d, short⟩
  have cases : p = 1 ∨ p = 2 := by omega
  rcases cases with rfl | rfl
  · have flat := return_three_times short
    change evolve r 3 (finitePattern cells) = shift (add d (add d d)) (finitePattern cells) at flat
    change evolve r 3 (finitePattern cells) = shift (-1, 0) (finitePattern cells) at three
    have incompatible := finite_shift_same_x cells nonempty _ _ (flat.symm.trans three)
    simp only [add] at incompatible
    omega
  · have flat := return_three_times short
    have repeated := return_twice three
    change evolve r 6 (finitePattern cells) = shift (add d (add d d)) (finitePattern cells) at flat
    change evolve r 6 (finitePattern cells) = shift (add (-1, 0) (-1, 0)) (finitePattern cells) at repeated
    have incompatible := finite_shift_same_x cells nonempty _ _ (flat.symm.trans repeated)
    simp only [add] at incompatible
    omega

end CVLab
