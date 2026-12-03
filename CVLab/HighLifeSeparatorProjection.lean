import CVLab.HighLifeRowObservations

namespace CVLab.HighLifeRowBlocks.Clause

inductive Between (clauses : List (Clause Name)) (first : Name) : Name → Prop where
  | refl : Between clauses first first
  | step : Between clauses first mid → .arrow mid last ∈ clauses → Between clauses first last

theorem forced_iff_between (clauses : List (Clause Name)) (last : Name) :
    Forced clauses last ↔ ∃ start, .pin start true ∈ clauses ∧ Between clauses start last := by
  constructor
  · intro proof
    induction proof with
    | pinned pin => exact ⟨_,pin,.refl⟩
    | step arrow _ ih =>
      obtain ⟨start,pin,path⟩ := ih
      exact ⟨start,pin,path.step arrow⟩
  · rintro ⟨start,pin,path⟩
    induction path with
    | refl => exact .pinned pin
    | step _ arrow ih => exact .step arrow ih

theorem between_cons_pin (clauses : List (Clause Name)) (site : Name) (bit : Bool) (a b : Name) :
    Between (.pin site bit::clauses) a b ↔ Between clauses a b := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | step _ edge ih =>
      have belongs := List.mem_cons.mp edge
      exact .step ih (belongs.resolve_left (by intro impossible; contradiction))
  · intro path
    induction path with
    | refl => exact .refl
    | step _ edge ih => exact .step ih (List.mem_cons_of_mem _ edge)

theorem separated_conflict (clauses : List (Clause (Fin n))) :
    solve clauses = none ↔
      .reject ∈ clauses ∨ ∃ a b, .pin a true ∈ clauses ∧ .pin b false ∈ clauses ∧ Between clauses a b := by
  rw [solve_none_iff_conflict]
  constructor
  · intro failure
    rcases failure with fail | ⟨b,off,forced⟩
    · exact Or.inl fail
    · obtain ⟨a,on,path⟩ := (forced_iff_between clauses b).mp forced
      exact Or.inr ⟨a,b,on,off,path⟩
  · intro failure
    rcases failure with fail | ⟨a,b,on,off,path⟩
    · exact Or.inl fail
    · exact Or.inr ⟨b,off,(forced_iff_between clauses b).mpr ⟨a,on,path⟩⟩

theorem Between.preserves {clauses : List (Clause Name)} {a b : Name} (path : Between clauses a b)
    (value : Name → Bool) (valid : clauses.all (eval value) = true) (first : value a = true) :
    value b = true := by
  induction path with
  | refl => exact first
  | step _ edge prior =>
    simpa [eval,prior] using List.all_eq_true.mp valid _ edge

theorem pin_value (clauses : List (Clause Name)) (value : Name → Bool)
    (check : clauses.all (eval value) = true) {name : Name} {bit : Bool}
    (present : .pin name bit ∈ clauses) : value name = bit :=
  beq_iff_eq.mp (List.all_eq_true.mp check _ present)

/-- A boundary carries two predicates on individual names and a
    reachability relation on boundary pairs. The map may itself alias slots. -/
structure BoundaryCondition (clauses : List (Clause Name)) (expose : Slot → Name) (value : Slot → Bool) : Prop where
  noReject : .reject ∉ clauses
  noInternalConflict : ∀ a b, .pin a true ∈ clauses → .pin b false ∈ clauses → ¬ Between clauses a b
  positive : ∀ i a, .pin a true ∈ clauses → Between clauses a (expose i) → value i = true
  negative : ∀ i b, .pin b false ∈ clauses → Between clauses (expose i) b → value i = false
  implication : ∀ i j, Between clauses (expose i) (expose j) → value i = true → value j = true

theorem boundaryCondition_exact (clauses : List (Clause Name)) (expose : Slot → Name) (value : Slot → Bool) :
    BoundaryCondition clauses expose value ↔
      ∃ full : Name → Bool, clauses.all (eval full) = true ∧ ∀ i, full (expose i) = value i := by
  constructor
  · intro condition
    classical
    let reached : Name → Prop := fun b => ∃ a,
      (.pin a true ∈ clauses ∨ ∃ i, value i = true ∧ expose i = a) ∧ Between clauses a b
    let full : Name → Bool := fun b => decide (reached b)
    have falsePins (b : Name) (off : .pin b false ∈ clauses) : ¬ reached b := by
      rintro ⟨a,on,path⟩
      rcases on with on | ⟨i,on,rfl⟩
      · exact condition.noInternalConflict a b on off path
      · exact Bool.noConfusion (on.symm.trans (condition.negative i b off path))
    refine ⟨full,?_,?_⟩
    · apply List.all_eq_true.mpr
      intro c present
      cases c with
      | reject => exact (condition.noReject present).elim
      | pin key bit =>
        cases bit with
        | true =>
          have seed : reached key := ⟨key,Or.inl present,.refl⟩
          simp [eval,full,seed]
        | false => simp [eval,full,falsePins key present]
      | arrow src dst =>
        by_cases forwards : reached src
        · obtain ⟨a,on,path⟩ := forwards
          have seen : reached dst := ⟨a,on,path.step present⟩
          simp [eval,full,seen]
        · simp [eval,full,forwards]
    · intro i
      cases h : value i with
      | true =>
        have seed : reached (expose i) := ⟨expose i,Or.inr ⟨i,h,rfl⟩,.refl⟩
        simp [full,seed]
      | false =>
        have no : ¬ reached (expose i) := by
          rintro ⟨a,known,path⟩
          rcases known with on | ⟨j,on,rfl⟩
          · exact Bool.noConfusion (h.symm.trans (condition.positive i a on path))
          · exact Bool.noConfusion (h.symm.trans (condition.implication j i path on))
        simp [full,no]
  · rintro ⟨full,valid,read⟩
    constructor
    · intro rejected
      exact Bool.noConfusion (List.all_eq_true.mp valid .reject rejected)
    · intro a b on off path
      exact Bool.noConfusion ((pin_value clauses full valid off).symm.trans
        (path.preserves full valid (pin_value clauses full valid on)))
    · intro i a on path
      exact (read i).symm.trans (path.preserves full valid (pin_value clauses full valid on))
    · intro i b off path
      cases h : value i with
      | false => rfl
      | true =>
        have start := (read i).trans h
        exact Bool.noConfusion ((pin_value clauses full valid off).symm.trans (path.preserves full valid start))
    · intro i j path on
      exact (read j).symm.trans (path.preserves full valid ((read i).trans on))

private def boundaryPins (expose : Fin k → Name) (value : Fin k → Bool) : List (Clause Name) :=
  (List.finRange k).map fun i => .pin (expose i) (value i)

/-- The existing finite solver extends a prescribed interface assignment.
    Equal names in distinct slots are checked as a single underlying bit. -/
def extend (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) (value : Fin k → Bool) :
    Option (Fin n → Bool) := solve (clauses++boundaryPins expose value)

private theorem boundaryPins_exact (expose : Fin k → Name) (value : Fin k → Bool) (full : Name → Bool) :
    (boundaryPins expose value).all (eval full) = true ↔ ∀ i, full (expose i) = value i := by
  simp only [boundaryPins,List.all_map,List.all_eq_true,mem_finRange,forall_const,Function.comp_apply,eval,beq_iff_eq]

theorem extend_valid_inputs (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n)
    (value : Fin k → Bool) (full : Fin n → Bool) (model : clauses.all (eval full) = true)
    (boundary : ∀ i, full (expose i) = value i) :
    (clauses++boundaryPins expose value).all (eval full) = true := by
  rw [List.all_append,Bool.and_eq_true_iff]
  exact ⟨model,(boundaryPins_exact expose value full).mpr boundary⟩

theorem extend_some (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) (value : Fin k → Bool)
    (full : Fin n → Bool) (found : extend clauses expose value = some full) :
    clauses.all (eval full) = true ∧ ∀ i, full (expose i) = value i := by
  have checked := (solve_some _ _ found).1
  simpa only [List.all_append,Bool.and_eq_true_iff,boundaryPins_exact] using checked

theorem extend_isSome (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) (value : Fin k → Bool) :
    (extend clauses expose value).isSome = true ↔ BoundaryCondition clauses expose value := by
  rw [boundaryCondition_exact,Option.isSome_iff_exists]
  constructor
  · rintro ⟨full,found⟩
    exact ⟨full,extend_some clauses expose value full found⟩
  · rintro ⟨full,valid,atBoundary⟩
    cases result : extend clauses expose value with
    | some built => exact ⟨built,rfl⟩
    | none =>
      have impossible := (solve_none (clauses++boundaryPins expose value)).mp result
      apply (impossible ⟨full,?_⟩).elim
      simp only [List.all_append,Bool.and_eq_true_iff,boundaryPins_exact]
      exact ⟨valid,atBoundary⟩

end CVLab.HighLifeRowBlocks.Clause
