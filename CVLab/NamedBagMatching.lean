import CVLab.NamedSeparatorGlue

namespace CVLab.NamedSeparatorGlue

private def allPositions (test : Fin k → Bool) : Bool := (List.finRange k).all test

private theorem allPositions_exact (test : Fin k → Bool) :
    allPositions test = true ↔ ∀ i, test i = true := by
  simp [allPositions,List.all_eq_true,List.finRange,List.mem_ofFn]

def findName (bag : Vector (Fin n) k) (name : Fin n) : Option (Fin k) :=
  (List.finRange k).find? (fun i => bag.get i == name)

theorem findName_correct (bag : Vector (Fin n) k) (name : Fin n) (i : Fin k)
    (located : findName bag name = some i) : bag.get i = name := by
  have h := List.find?_some (p := fun j : Fin k => bag.get j == name) located
  exact beq_iff_eq.mp h

theorem findName_has (bag : Vector (Fin n) k) (name : Fin n) :
    (findName bag name).isSome = true ↔ ∃ i, bag.get i = name := by
  simp [findName,List.find?_isSome,List.finRange,List.mem_ofFn,beq_iff_eq]

def distinct (bag : Vector (Fin n) k) : Bool :=
  allPositions fun i => allPositions fun j => !(bag.get i == bag.get j) || i == j

theorem distinct_exact (bag : Vector (Fin n) k) :
    distinct bag = true ↔ ∀ i j, bag.get i = bag.get j → i = j := by
  simp only [distinct,allPositions_exact,Bool.or_eq_true,Bool.not_eq_true,beq_iff_eq]
  constructor
  · intro h i j eq
    rcases h i j with different|same
    · have bad : (bag.get i == bag.get j) = true := beq_iff_eq.mpr eq
      rw [bad] at different
      contradiction
    · exact same
  · intro h i j
    by_cases eq : bag.get i = bag.get j
    · exact Or.inr (h i j eq)
    · have absent : (bag.get i == bag.get j) = false := beq_eq_false_iff_ne.mpr eq
      exact Or.inl (by simp [absent])

structure BoundaryMatch (old : Vector (Fin n) k) (bag : Vector (Fin n) l) where
  positions : Vector (Fin l) k
  agrees : ∀ i, bag.get (positions.get i) = old.get i
  unique : ∀ i j, bag.get i = bag.get j → i = j

theorem BoundaryMatch.positions_exact {old : Vector (Fin n) k} {bag : Vector (Fin n) l} (result : BoundaryMatch old bag) (i : Fin k) (j : Fin l)
    (names : bag.get j = old.get i) : result.positions.get i = j :=
  result.unique _ _ ((result.agrees i).trans names.symm)

/-- Resolve occurrences in a named interface against a bag with distinct names. -/
def matchBoundary (old : Vector (Fin n) k) (bag : Vector (Fin n) l) : Option (BoundaryMatch old bag) :=
  let lookup := Vector.ofFn fun i => findName bag (old.get i)
  if h : distinct bag && allPositions (fun i => (lookup.get i).isSome) then
    let available := (allPositions_exact _).mp (Bool.and_eq_true_iff.mp h).2
    let positions := Vector.ofFn fun i => (lookup.get i).get (available i)
    some ⟨positions,fun i => by
      have exactValue : lookup.get i = findName bag (old.get i) := Vector.getElem_ofFn i.isLt
      have index : positions.get i = (lookup.get i).get (available i) := Vector.getElem_ofFn i.isLt
      apply findName_correct _ _ _
      rw [index,← exactValue]
      exact (Option.some_get (h := available i)).symm,
      (distinct_exact _).mp (Bool.and_eq_true_iff.mp h).1⟩
  else none

theorem matchBoundary_has (old : Vector (Fin n) k) (bag : Vector (Fin n) l) :
    (matchBoundary old bag).isSome = true ↔
      (∀ i j, bag.get i = bag.get j → i = j) ∧ ∀ i, ∃ j, bag.get j = old.get i := by
  unfold matchBoundary
  dsimp only
  split
  · rename_i h
    constructor
    · intro _
      refine ⟨(distinct_exact _).mp (Bool.and_eq_true_iff.mp h).1,fun i => ?_⟩
      have found := (allPositions_exact _).mp (Bool.and_eq_true_iff.mp h).2 i
      have exactValue : (Vector.ofFn fun j => findName bag (old.get j)).get i = findName bag (old.get i) :=
        Vector.getElem_ofFn i.isLt
      exact (findName_has _ _).mp (exactValue ▸ found)
    · intro _
      rfl
  · rename_i h
    constructor
    · intro contradiction
      cases contradiction
    · intro ⟨unique,names⟩
      apply False.elim
      apply h
      refine Bool.and_eq_true_iff.mpr ⟨(distinct_exact _).mpr unique,(allPositions_exact _).mpr ?_⟩
      intro i
      have eq : (Vector.ofFn fun j => findName bag (old.get j)).get i = findName bag (old.get i) :=
        Vector.getElem_ofFn i.isLt
      have found := (findName_has _ _).mpr (names i)
      exact eq.symm ▸ found

end CVLab.NamedSeparatorGlue
