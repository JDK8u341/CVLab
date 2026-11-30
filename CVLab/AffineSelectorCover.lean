import CVLab.AffineDependency

namespace CVLab

abbrev SelectorPair (size : Nat) := AffinePort size × AffinePort size

structure SelectorCoverResult (size : Nat) where
  basis : Option (List (AffinePort size))
  visited : Nat

namespace AffineSeamTable

variable {size : Nat}

def CoversSelectors (table : AffineSeamTable size) (basis : List (AffinePort size))
    (pairs : List (SelectorPair size)) : Prop :=
  ∀ edge ∈ pairs, table.Determines basis edge.1 ∨ table.Determines basis edge.2

private def uncovered (table : AffineSeamTable size) (basis : List (AffinePort size))
    (edge : SelectorPair size) : Bool :=
  !(table.determines basis edge.1 || table.determines basis edge.2)

private theorem uncovered_iff (table : AffineSeamTable size) (basis : List (AffinePort size))
    (edge : SelectorPair size) :
    table.uncovered basis edge = true ↔ ¬ (table.Determines basis edge.1 ∨ table.Determines basis edge.2) := by
  simp [uncovered,← determines_iff]

private theorem findUncovered_none (table : AffineSeamTable size) (basis : List (AffinePort size))
    (pairs : List (SelectorPair size)) :
    pairs.find? (table.uncovered basis) = none ↔ table.CoversSelectors basis pairs := by
  classical
  rw [List.find?_eq_none]
  constructor
  · intro none edge member
    exact Classical.byContradiction (fun no => none edge member ((table.uncovered_iff basis edge).mpr no))
  · intro cover edge member yes
    exact ((table.uncovered_iff basis edge).mp yes) (cover edge member)

private theorem findUncovered_some (table : AffineSeamTable size) (basis : List (AffinePort size))
    (pairs : List (SelectorPair size)) (edge : SelectorPair size)
    (found : pairs.find? (table.uncovered basis) = some edge) :
    edge ∈ pairs ∧ ¬ table.Determines basis edge.1 ∧ ¬ table.Determines basis edge.2 := by
  have ⟨hit, before, after, same, _⟩ := List.find?_eq_some_iff_append.mp found
  have novel := (table.uncovered_iff basis edge).mp hit
  exact ⟨same ▸ List.mem_append_right before List.mem_cons_self,
    fun fixed => novel (Or.inl fixed), fun fixed => novel (Or.inr fixed)⟩

private theorem independentCons (table : AffineSeamTable size) (basis : List (AffinePort size))
    (free : table.IndependentlyAssignable basis) (unique : basis.Nodup)
    (row : AffinePort size) (novel : ¬ table.Determines basis row) :
    table.IndependentlyAssignable (row :: basis) ∧ (row :: basis).Nodup :=
  ⟨table.independentlyAssignable_add basis row novel free,
    List.nodup_cons.mpr ⟨fun member => novel (determines_of_mem member),unique⟩⟩

/-- Only branch on a pair outside the determined readouts. Each branch
    adds one new independent readout. The counter includes the root call. -/
@[nospecialize] def searchSelectorCover (table : AffineSeamTable size)
    (pairs : List (SelectorPair size)) (remaining : Nat) (selected : List (AffinePort size)) :
    SelectorCoverResult size :=
  match pairs.find? (table.uncovered selected) with
  | none => ⟨some selected,1⟩
  | some (left,right) =>
    match remaining with
    | 0 => ⟨none,1⟩
    | allowance + 1 =>
      let one := table.searchSelectorCover pairs allowance (left :: selected)
      if one.basis.isSome then ⟨one.basis,1 + one.visited⟩ else
        let two := table.searchSelectorCover pairs allowance (right :: selected)
        ⟨two.basis,1 + one.visited + two.visited⟩

private theorem soundExtension (table : AffineSeamTable size) (pairs : List (SelectorPair size))
    (remaining : Nat) (selected basis : List (AffinePort size))
    (free : table.IndependentlyAssignable selected) (unique : selected.Nodup)
    (found : (table.searchSelectorCover pairs remaining selected).basis = some basis) :
    basis.length ≤ selected.length + remaining ∧ table.CoversSelectors basis pairs ∧
      table.IndependentlyAssignable basis ∧ basis.Nodup := by
  induction remaining generalizing selected with
  | zero =>
    cases probe : pairs.find? (table.uncovered selected) with
    | none =>
      simp [searchSelectorCover,probe] at found
      subst basis
      exact ⟨Nat.le_refl _,(table.findUncovered_none selected pairs).mp probe,free,unique⟩
    | some edge => simp [searchSelectorCover,probe] at found
  | succ allowance ih =>
    cases probe : pairs.find? (table.uncovered selected) with
    | none =>
      simp [searchSelectorCover,probe] at found
      subst basis
      exact ⟨Nat.le_add_right _ _,(table.findUncovered_none selected pairs).mp probe,free,unique⟩
    | some edge =>
      have ⟨_,novelL,novelR⟩ := table.findUncovered_some selected pairs edge probe
      let one := table.searchSelectorCover pairs allowance (edge.1 :: selected)
      let two := table.searchSelectorCover pairs allowance (edge.2 :: selected)
      have next (row : AffinePort size) (novel : ¬ table.Determines selected row)
          (result : (table.searchSelectorCover pairs allowance (row :: selected)).basis = some basis) :
          basis.length ≤ selected.length + (allowance+1) ∧ table.CoversSelectors basis pairs ∧
            table.IndependentlyAssignable basis ∧ basis.Nodup := by
        have ⟨independent,distinct⟩ := table.independentCons selected free unique row novel
        have ⟨width,covers,independent,distinct⟩ := ih (row :: selected) independent distinct result
        simp only [List.length_cons] at width
        exact ⟨by omega,covers,independent,distinct⟩
      rw [searchSelectorCover,probe] at found
      change (if one.basis.isSome then ⟨one.basis,1 + one.visited⟩ else
        (⟨two.basis,1 + one.visited + two.visited⟩ : SelectorCoverResult size)).basis = some basis at found
      cases has : one.basis.isSome
      · exact next edge.2 novelR (by simpa [has,two] using found)
      · exact next edge.1 novelL (by simpa [has,one] using found)

private theorem searchSelectorCover_complete (table : AffineSeamTable size) (pairs : List (SelectorPair size))
    (remaining : Nat) (selected witness : List (AffinePort size))
    (free : table.IndependentlyAssignable selected) (unique : selected.Nodup)
    (small : witness.length ≤ selected.length + remaining)
    (contains : ∀ row ∈ selected, table.Determines witness row)
    (covers : table.CoversSelectors witness pairs) :
    (table.searchSelectorCover pairs remaining selected).basis.isSome = true := by
  have extend (basis : List (AffinePort size)) (independent : table.IndependentlyAssignable basis)
      (distinct : basis.Nodup) (prior : ∀ row ∈ basis, table.Determines witness row)
      (row : AffinePort size) (novel : ¬ table.Determines basis row)
      (available : table.Determines witness row) :
      table.IndependentlyAssignable (row :: basis) ∧ (row :: basis).Nodup ∧
        ∀ x ∈ row :: basis, table.Determines witness x := by
    obtain ⟨free,unique⟩ := table.independentCons basis independent distinct row novel
    exact ⟨free,unique,
      fun x member => (List.mem_cons.mp member).elim (fun e => e ▸ available) (prior x)⟩
  induction remaining generalizing selected with
  | zero =>
    cases probe : pairs.find? (table.uncovered selected) with
    | none => simp [searchSelectorCover,probe]
    | some edge =>
      have ⟨seen,unknownL,unknownR⟩ := table.findUncovered_some selected pairs edge probe
      have impossible (row : AffinePort size) (novel : ¬ table.Determines selected row)
          (available : table.Determines witness row) : False := by
        obtain ⟨independent,distinct,spans⟩ := extend selected free unique contains row novel available
        have wide := table.independent_length_le_generators (row :: selected) witness distinct independent spans
        simp only [List.length_cons] at wide
        omega
      exact (covers edge seen).elim (fun left => False.elim (impossible edge.1 unknownL left))
        (fun right => False.elim (impossible edge.2 unknownR right))
  | succ allowance ih =>
    cases probe : pairs.find? (table.uncovered selected) with
    | none => simp [searchSelectorCover,probe]
    | some edge =>
      have ⟨seen,unknownL,unknownR⟩ := table.findUncovered_some selected pairs edge probe
      let one := table.searchSelectorCover pairs allowance (edge.1 :: selected)
      let two := table.searchSelectorCover pairs allowance (edge.2 :: selected)
      have next (row : AffinePort size) (novel : ¬ table.Determines selected row)
          (available : table.Determines witness row) :
          (table.searchSelectorCover pairs allowance (row :: selected)).basis.isSome = true := by
        obtain ⟨independent,distinct,spans⟩ := extend selected free unique contains row novel available
        exact ih (row :: selected) independent distinct (by simp only [List.length_cons]; omega) spans
      rw [searchSelectorCover,probe]
      change (if one.basis.isSome then ⟨one.basis,1 + one.visited⟩ else
        (⟨two.basis,1 + one.visited + two.visited⟩ : SelectorCoverResult size)).basis.isSome = true
      rcases covers edge seen with left | right
      · have passed : one.basis.isSome = true := next edge.1 unknownL left
        simp [passed]
      · have passed : two.basis.isSome = true := next edge.2 unknownR right
        cases first : one.basis.isSome <;> simp [first,passed]

theorem searchSelectorCover_solution (table : AffineSeamTable size) (pairs : List (SelectorPair size))
    (budget : Nat) (basis : List (AffinePort size))
    (found : (table.searchSelectorCover pairs budget []).basis = some basis) :
    basis.length ≤ budget ∧ table.CoversSelectors basis pairs ∧
      table.IndependentlyAssignable basis ∧ basis.Nodup := by
  simpa only [List.length_nil,Nat.zero_add] using table.soundExtension pairs budget [] basis
    table.independentlyAssignable_nil List.nodup_nil found

theorem searchSelectorCover_iff (table : AffineSeamTable size) (pairs : List (SelectorPair size)) (budget : Nat) :
    (table.searchSelectorCover pairs budget []).basis.isSome = true ↔
      ∃ basis, basis.length ≤ budget ∧ table.CoversSelectors basis pairs := by
  constructor
  · intro found
    obtain ⟨basis,result⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨width,covers,_,_⟩ := table.searchSelectorCover_solution pairs budget basis result
    exact ⟨basis,width,covers⟩
  · rintro ⟨basis,width,covers⟩
    exact table.searchSelectorCover_complete pairs budget [] basis table.independentlyAssignable_nil List.nodup_nil
      (by simpa using width) (fun _ member => nomatch member) covers

theorem searchSelectorCover_visited (table : AffineSeamTable size) (pairs : List (SelectorPair size))
    (budget : Nat) (selected : List (AffinePort size)) :
    (table.searchSelectorCover pairs budget selected).visited + 1 ≤ 2^(budget+1) := by
  induction budget generalizing selected with
  | zero =>
    cases probe : pairs.find? (table.uncovered selected) <;> simp [searchSelectorCover,probe]
  | succ allowance ih =>
    cases probe : pairs.find? (table.uncovered selected) with
    | none =>
      rw [searchSelectorCover,probe]
      change 2^1 ≤ 2^(allowance+1+1)
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    | some edge =>
      let one := table.searchSelectorCover pairs allowance (edge.1 :: selected)
      let two := table.searchSelectorCover pairs allowance (edge.2 :: selected)
      have boundL : one.visited + 1 ≤ 2^(allowance+1) := ih _
      have boundR : two.visited + 1 ≤ 2^(allowance+1) := ih _
      rw [searchSelectorCover,probe]
      change (if one.basis.isSome then ⟨one.basis,1 + one.visited⟩ else
        (⟨two.basis,1 + one.visited + two.visited⟩ : SelectorCoverResult size)).visited + 1 ≤ _
      rw [Nat.pow_succ]
      cases passes : one.basis.isSome <;> simp only [passes,Bool.false_eq_true,if_false,if_true] <;> omega

/-- Search increasing budgets and retain the first covering basis. Count
    only calls to the budgeted search, including unsuccessful budgets. -/
@[nospecialize] def searchMinimumUpTo (table : AffineSeamTable size) (pairs : List (SelectorPair size)) :
    Nat → SelectorCoverResult size
  | 0 => table.searchSelectorCover pairs 0 []
  | budget + 1 =>
    let prior := table.searchMinimumUpTo pairs budget
    if prior.basis.isSome then prior else
      let next := table.searchSelectorCover pairs (budget+1) []
      ⟨next.basis,prior.visited+next.visited⟩

private theorem searchMinimumUpTo_spec (table : AffineSeamTable size) (pairs : List (SelectorPair size)) (budget : Nat) :
    let result := table.searchMinimumUpTo pairs budget
    match result.basis with
    | none => (∀ basis, table.CoversSelectors basis pairs → budget < basis.length) ∧
        result.visited + 2 ≤ 2^(budget+2)
    | some basis => basis.length ≤ budget ∧ table.CoversSelectors basis pairs ∧
        (∀ other, table.CoversSelectors other pairs → basis.length ≤ other.length) ∧
        result.visited + 2 ≤ 2^(basis.length+2) := by
  have rejects (k : Nat) (empty : (table.searchSelectorCover pairs k []).basis = none)
      (basis : List (AffinePort size)) (covered : table.CoversSelectors basis pairs) : k < basis.length := by
    apply Nat.lt_of_not_ge
    intro fits
    have succeeded := (table.searchSelectorCover_iff pairs k).mpr ⟨basis,fits,covered⟩
    simp [empty] at succeeded
  induction budget with
  | zero =>
    dsimp only
    rw [searchMinimumUpTo]
    have count := table.searchSelectorCover_visited pairs 0 []
    cases run : (table.searchSelectorCover pairs 0 []).basis with
    | none => exact ⟨rejects 0 run,by omega⟩
    | some basis =>
      obtain ⟨width,covered,_,_⟩ := table.searchSelectorCover_solution pairs 0 basis run
      have zero : basis.length = 0 := by omega
      exact ⟨width,covered,fun other _ => by omega,by rw [zero]; omega⟩
  | succ budget ih =>
    let prior := table.searchMinimumUpTo pairs budget
    let next := table.searchSelectorCover pairs (budget+1) []
    change (match prior.basis with
      | none => (∀ basis, table.CoversSelectors basis pairs → budget < basis.length) ∧
          prior.visited + 2 ≤ 2^(budget+2)
      | some basis => basis.length ≤ budget ∧ table.CoversSelectors basis pairs ∧
          (∀ other, table.CoversSelectors other pairs → basis.length ≤ other.length) ∧
          prior.visited + 2 ≤ 2^(basis.length+2)) at ih
    rw [searchMinimumUpTo]
    change let result := if prior.basis.isSome then prior else
      (⟨next.basis,prior.visited+next.visited⟩ : SelectorCoverResult size)
      match result.basis with
      | none => (∀ basis, table.CoversSelectors basis pairs → budget+1 < basis.length) ∧
          result.visited + 2 ≤ 2^(budget+1+2)
      | some basis => basis.length ≤ budget+1 ∧ table.CoversSelectors basis pairs ∧
          (∀ other, table.CoversSelectors other pairs → basis.length ≤ other.length) ∧
          result.visited + 2 ≤ 2^(basis.length+2)
    cases completed : prior.basis with
    | some basis =>
      simp only [completed,Option.isSome_some,if_true] at ih ⊢
      exact ⟨by omega,ih.2⟩
    | none =>
      simp only [completed,Option.isSome_none,Bool.false_eq_true,if_false] at ih ⊢
      have newCount : next.visited + 1 ≤ 2^(budget+2) := table.searchSelectorCover_visited pairs (budget+1) []
      have count : prior.visited + next.visited + 2 ≤ 2^(budget+1+2) := by
        rw [show budget+1+2 = (budget+2)+1 by omega,Nat.pow_succ]
        omega
      cases run : next.basis with
      | none => exact ⟨rejects (budget+1) run,count⟩
      | some basis =>
        obtain ⟨width,covered,_,_⟩ := table.searchSelectorCover_solution pairs (budget+1) basis run
        have exactRank : basis.length = budget+1 := by have lower := ih.1 basis covered; omega
        exact ⟨width,covered,fun other enough => by have above := ih.1 other enough; omega,
          by simpa only [exactRank] using count⟩

def minimumSelectorCover (table : AffineSeamTable size) (pairs : List (SelectorPair size)) :
    SelectorCoverResult size :=
  table.searchMinimumUpTo pairs pairs.length

/-- A list of all left operands always covers the pairs, so iterative
    deepening returns a minimum and an output-sensitive visit bound. -/
theorem minimumSelectorCover_exact (table : AffineSeamTable size) (pairs : List (SelectorPair size)) :
    ∃ basis, (table.minimumSelectorCover pairs).basis = some basis ∧ table.CoversSelectors basis pairs ∧
      (∀ other, table.CoversSelectors other pairs → basis.length ≤ other.length) ∧
      (table.minimumSelectorCover pairs).visited + 2 ≤ 2^(basis.length+2) := by
  have info := table.searchMinimumUpTo_spec pairs pairs.length
  change (match (table.minimumSelectorCover pairs).basis with
    | none => _
    | some basis => _) at info
  cases found : (table.minimumSelectorCover pairs).basis with
  | some basis =>
    simp only [found] at info
    exact ⟨basis,rfl,info.2⟩
  | none =>
    simp only [found] at info
    let left := pairs.map Prod.fst
    have covered : table.CoversSelectors left pairs := fun edge listed =>
      Or.inl (determines_of_mem (List.mem_map.mpr ⟨edge,listed,rfl⟩))
    have impossible := info.1 left covered
    simp [left] at impossible

end AffineSeamTable

end CVLab
