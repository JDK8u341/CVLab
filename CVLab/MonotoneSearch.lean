import Std

namespace CVLab.MonotoneSearch

structure Result where
  index : Nat
  comparisons : Nat
  deriving Repr

/-- Search the half-open interval with one predicate call per iteration.
    The accumulator records the calls made by the same executable loop. -/
def searchFrom (pred : Nat → Bool) (start stop count : Nat) : Result :=
  if start < stop then
    let mid := (start+stop)/2
    if pred mid then searchFrom pred start mid (count+1)
    else searchFrom pred (mid+1) stop (count+1)
  else ⟨start,count⟩
termination_by stop-start
decreasing_by all_goals omega

def search (pred : Nat → Bool) (start stop : Nat) : Result :=
  searchFrom pred start stop 0

private theorem searchFrom_spec (pred : Nat → Bool)
    (mono : ∀ i j, i ≤ j → pred i = true → pred j = true)
    (start stop count : Nat) (order : start ≤ stop) :
    let index := (searchFrom pred start stop count).index
    start ≤ index ∧ index ≤ stop ∧
    (∀ i, start ≤ i → i < index → pred i = false) ∧
    (∀ i, index ≤ i → i < stop → pred i = true) := by
  by_cases range : start < stop
  · rw [searchFrom,if_pos range]
    let mid := (start+stop)/2
    change let index := (if pred mid then searchFrom pred start mid (count+1)
      else searchFrom pred (mid+1) stop (count+1)).index; _
    by_cases yes : pred mid = true
    · rw [if_pos yes]
      have spec := searchFrom_spec pred mono start mid (count+1) (by dsimp [mid]; omega)
      dsimp only at spec ⊢
      refine ⟨spec.1,by dsimp [mid] at *; omega,spec.2.2.1,?_⟩
      intro i low high
      by_cases earlier : i < mid
      · exact spec.2.2.2 i low earlier
      · exact mono mid i (by omega) yes
    · rw [if_neg yes]
      have spec := searchFrom_spec pred mono (mid+1) stop (count+1) (by dsimp [mid]; omega)
      dsimp only at spec ⊢
      refine ⟨by dsimp [mid] at *; omega,spec.2.1,?_,spec.2.2.2⟩
      intro i low high
      by_cases later : mid < i
      · exact spec.2.2.1 i (by omega) high
      · exact Bool.eq_false_iff.mpr (fun present => yes (mono i mid (by omega) present))
  · rw [searchFrom,if_neg range]
    dsimp only
    exact ⟨Nat.le_refl _,order,by omega,by omega⟩
termination_by stop-start
decreasing_by all_goals (try dsimp [mid]); omega

theorem search_spec (pred : Nat → Bool)
    (mono : ∀ i j, i ≤ j → pred i = true → pred j = true)
    (start stop : Nat) (order : start ≤ stop) :
    let index := (search pred start stop).index
    start ≤ index ∧ index ≤ stop ∧
    (∀ i, start ≤ i → i < index → pred i = false) ∧
    (∀ i, index ≤ i → i < stop → pred i = true) :=
  searchFrom_spec pred mono start stop 0 order

private theorem searchFrom_comparisons (pred : Nat → Bool) (budget start stop count : Nat)
    (small : stop-start < 2^budget) : (searchFrom pred start stop count).comparisons ≤ count+budget := by
  induction budget generalizing start stop count with
  | zero =>
    have outside : ¬ start < stop := by simp only [Nat.pow_zero] at small; omega
    rw [searchFrom,if_neg outside]
    exact Nat.le_refl _
  | succ budget prior =>
    by_cases width : start < stop
    · rw [searchFrom,if_pos width]
      rw [Nat.pow_succ] at small
      dsimp only
      split
      · have h := prior start ((start+stop)/2) (count+1) (by omega)
        omega
      · have h := prior ((start+stop)/2+1) stop (count+1) (by omega)
        omega
    · rw [searchFrom,if_neg width]
      exact Nat.le_add_right ..

theorem comparison_bound (pred : Nat → Bool) (budget start stop : Nat)
    (small : stop-start < 2^budget) : (search pred start stop).comparisons ≤ budget := by
  simpa [search] using searchFrom_comparisons pred budget start stop 0 small

end CVLab.MonotoneSearch
