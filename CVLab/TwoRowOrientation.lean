import CVLab.TwoRowDynamics

namespace CVLab

def recoverColumn (population : Nat) (initial : DoubleColumn) : DoubleColumn :=
  if population = 2 then (true, true) else if population = 1 then initial else (false, false)

private theorem population_cases (column : DoubleColumn) :
    columnPopulation column = 0 ∨ columnPopulation column = 1 ∨ columnPopulation column = 2 := by
  obtain ⟨top, bottom⟩ := column
  cases top <;> cases bottom <;> decide

private theorem column_of_population_zero (column : DoubleColumn) (empty : columnPopulation column = 0) :
    column = (false, false) := by
  obtain ⟨top, bottom⟩ := column
  cases top <;> cases bottom <;> simp [columnPopulation, bit] at *

private theorem column_of_population_two (column : DoubleColumn) (full : columnPopulation column = 2) :
    column = (true, true) := by
  obtain ⟨top, bottom⟩ := column
  cases top <;> cases bottom <;> simp [columnPopulation, bit] at *

theorem twoRowColumn_recover (width time : Nat) (state : DoubleRowState width) (i : Fin width) :
    iterate (twoRowStep width) time state i =
      recoverColumn (iterate (twoRowPopulationStep width) time (columnProjection state) i) (state i) := by
  induction time with
  | zero =>
    change state i = recoverColumn (columnPopulation (state i)) (state i)
    rcases population_cases (state i) with empty | singleton | full
    · simpa only [recoverColumn, empty, show ¬ (0 : Nat) = 2 by decide, show ¬ (0 : Nat) = 1 by decide,
        if_false] using column_of_population_zero _ empty
    · simp [recoverColumn, singleton]
    · simpa only [recoverColumn, full, if_pos rfl] using column_of_population_two _ full
  | succ time ih =>
    let prior := iterate (twoRowStep width) time state
    let total := columnTotal (extendColumns width prior) i.val
    let next := stepDoubleColumn total (prior i)
    have population := congrFun (twoRowPopulation_iterate width (time + 1) state) i
    change columnPopulation next = _ at population
    change next = recoverColumn _ (state i)
    rw [← population]
    rcases population_cases next with empty | singleton | full
    · simpa only [recoverColumn, empty, show ¬ (0 : Nat) = 2 by decide, show ¬ (0 : Nat) = 1 by decide,
        if_false] using column_of_population_zero _ empty
    · have persists := (singleton_persistence total (prior i)).mp singleton
      have priorPopulation := congrFun (twoRowPopulation_iterate width time state) i
      change columnPopulation (prior i) = _ at priorPopulation
      rw [persists.2] at priorPopulation
      change prior i = _ at ih
      rw [← priorPopulation] at ih
      have same : next = prior i := by simp [next, stepDoubleColumn, persists.1]
      rw [singleton, same]
      simpa [recoverColumn] using ih
    · simpa only [recoverColumn, full, if_pos rfl] using column_of_population_two _ full

def reflectColumn (column : DoubleColumn) : DoubleColumn := (column.2, column.1)

def reflectOneColumn {width : Nat} (state : DoubleRowState width) (i : Fin width) : DoubleRowState width :=
  setSlot i (reflectColumn (state i)) state

private theorem reflectOne_population {width : Nat} (state : DoubleRowState width) (i : Fin width) :
    columnProjection (reflectOneColumn state i) = columnProjection state := by
  funext j
  by_cases same : j = i
  · subst j
    simp [reflectOneColumn, columnProjection, columnPopulation, reflectColumn, Nat.add_comm]
  · simp only [reflectOneColumn, columnProjection, setSlot_other _ _ _ _ same]

def futureTop (width time : Nat) (i : Fin width) : Observation (DoubleRowState width) :=
  fun state => (iterate (twoRowStep width) time state i).1

def futureSingleton (width time : Nat) (i : Fin width) : Observation (DoubleRowState width) :=
  fun state => decide (iterate (twoRowPopulationStep width) time (columnProjection state) i = 1)

theorem futureSingleton_earlier (width time : Nat) (i : Fin width) (state : DoubleRowState width)
    (alive : futureSingleton width (time + 1) i state = true) :
    futureSingleton width time i state = true := by
  have actual := congrFun (twoRowPopulation_iterate width (time + 1) state) i
  change columnPopulation (stepDoubleColumn
    (columnTotal (extendColumns width (iterate (twoRowStep width) time state)) i.val)
    (iterate (twoRowStep width) time state i)) = _ at actual
  have singleton : iterate (twoRowPopulationStep width) (time + 1) (columnProjection state) i = 1 :=
    of_decide_eq_true alive
  rw [singleton] at actual
  have prior := ((singleton_persistence _ _).mp actual).2
  have weight := congrFun (twoRowPopulation_iterate width time state) i
  change columnPopulation (iterate (twoRowStep width) time state i) = _ at weight
  exact decide_eq_true (weight.symm.trans prior)

theorem futureSingleton_antitone (width earlier later : Nat) (i : Fin width) (state : DoubleRowState width)
    (ordered : earlier ≤ later) (alive : futureSingleton width later i state = true) :
    futureSingleton width earlier i state = true := by
  induction later with
  | zero =>
    have start : earlier = 0 := by omega
    rwa [start]
  | succ later ih =>
    by_cases now : earlier = later + 1
    · rwa [now]
    · exact ih (by omega) (futureSingleton_earlier width later i state alive)

theorem twoRow_top_xor_bottom (width time : Nat) (i : Fin width) (state : DoubleRowState width) :
    Bool.xor (futureTop width time i state) (iterate (twoRowStep width) time state i).2 =
      futureSingleton width time i state := by
  have weight := congrFun (twoRowPopulation_iterate width time state) i
  change columnPopulation (iterate (twoRowStep width) time state i) = _ at weight
  unfold futureSingleton
  rw [← weight]
  unfold futureTop
  obtain ⟨top, bottom⟩ := iterate (twoRowStep width) time state i
  cases top <;> cases bottom <;> decide

/-- Swapping the two cells in one initial column detects the future singleton
indicator of that column and leaves all other columns' observations unchanged. -/
theorem twoRow_top_reflection_difference (width time : Nat) (i j : Fin width) (state : DoubleRowState width) :
    Bool.xor (futureTop width time j state) (futureTop width time j (reflectOneColumn state i)) =
      if i = j then futureSingleton width time j state else false := by
  simp only [futureTop, futureSingleton, twoRowColumn_recover, reflectOne_population]
  by_cases same : i = j
  · subst j
    simp only [if_pos rfl, reflectOneColumn, setSlot_self]
    let pop := iterate (twoRowPopulationStep width) time (columnProjection state) i
    change Bool.xor (recoverColumn pop (state i)).1 (recoverColumn pop (reflectColumn (state i))).1 =
      decide (pop = 1)
    have casePop : pop = 0 ∨ pop = 1 ∨ pop = 2 := by
      rw [show pop = columnPopulation (iterate (twoRowStep width) time state i) from
        (congrFun (twoRowPopulation_iterate width time state) i).symm]
      exact population_cases _
    rcases casePop with empty | singleton | full
    · simp [recoverColumn, empty]
    · have low : columnPopulation (state i) = 1 := by
        exact of_decide_eq_true (futureSingleton_antitone width 0 time i state (Nat.zero_le _)
          (decide_eq_true singleton))
      simp only [singleton, recoverColumn, show ¬ (1 : Nat) = 2 by decide, if_false, if_pos rfl, reflectColumn,
        decide_true]
      cases cell : state i with
      | mk top bottom =>
        rw [cell] at low
        change bit top + bit bottom = 1 at low
        cases top <;> cases bottom <;> simp [bit] at low ⊢
    · simp [recoverColumn, full]
  · simp only [if_neg same, reflectOneColumn, setSlot_other _ _ _ _ (Ne.symm same), Bool.xor_self]

theorem twoRow_bottom_reflection_difference (width time : Nat) (i j : Fin width) (state : DoubleRowState width) :
    Bool.xor (iterate (twoRowStep width) time state j).2
      (iterate (twoRowStep width) time (reflectOneColumn state i) j).2 =
      if i = j then futureSingleton width time j state else false := by
  have compatible : futureSingleton width time j (reflectOneColumn state i) = futureSingleton width time j state := by
    simp only [futureSingleton, reflectOne_population]
  have original := twoRow_top_xor_bottom width time j state
  have reflected := twoRow_top_xor_bottom width time j (reflectOneColumn state i)
  have both := (original.trans (compatible.symm.trans reflected.symm))
  rw [← twoRow_top_reflection_difference width time i j state]
  exact (by decide : ∀ a b c d : Bool, Bool.xor a b = Bool.xor c d →
    Bool.xor b d = Bool.xor a c) _ _ _ _ both

def canonicalColumn (population : Nat) : DoubleColumn :=
  if population = 2 then (true, true) else if population = 1 then (false, true) else (false, false)

private theorem canonical_has_population (column : DoubleColumn) :
    columnPopulation (canonicalColumn (columnPopulation column)) = columnPopulation column := by
  obtain ⟨top, bottom⟩ := column
  cases top <;> cases bottom <;> decide

private theorem canonical_is_reflection (column : DoubleColumn) :
    canonicalColumn (columnPopulation column) = column ∨
      canonicalColumn (columnPopulation column) = reflectColumn column := by
  obtain ⟨top, bottom⟩ := column
  cases top <;> cases bottom <;> decide

private def normalizeColumns {width : Nat} (slots : List (Fin width)) (state : DoubleRowState width) :
    DoubleRowState width := fun i =>
  if i ∈ slots then canonicalColumn (columnPopulation (state i)) else state i

private theorem normalizeColumns_population {width : Nat} (slots : List (Fin width)) (state : DoubleRowState width) :
    columnProjection (normalizeColumns slots state) = columnProjection state := by
  funext i
  change columnPopulation (if i ∈ slots then canonicalColumn (columnPopulation (state i)) else state i) = _
  split
  · exact canonical_has_population _
  · rfl

/-- Invariance under independently reflecting one column at a time is exactly
    dependence on the column populations. -/
theorem reflection_invariant_iff_population_factor (width : Nat) (f : Observation (DoubleRowState width)) :
    (∀ state i, f (reflectOneColumn state i) = f state) ↔
      ∃ g : Observation (Fin width → Nat), ∀ state, f state = g (columnProjection state) := by
  constructor
  · intro invariant
    have normalized (slots : List (Fin width)) (state : DoubleRowState width) :
        f (normalizeColumns slots state) = f state := by
      induction slots with
      | nil =>
        have same : normalizeColumns [] state = state := by funext i; simp [normalizeColumns]
        rw [same]
      | cons i rest ih =>
        let tail := normalizeColumns rest state
        have weights := congrFun (normalizeColumns_population rest state) i
        change columnPopulation (tail i) = columnPopulation (state i) at weights
        have same : normalizeColumns (i :: rest) state =
            setSlot i (canonicalColumn (columnPopulation (tail i))) tail := by
          funext j
          by_cases head : j = i
          · subst j
            simp [normalizeColumns, weights]
          · simp [normalizeColumns, List.mem_cons, head, setSlot_other _ _ _ _ head, tail]
        rw [same, ← ih]
        rcases canonical_is_reflection (tail i) with keep | flip
        · rw [keep]
          exact congrArg f (insertSlot_restrict i tail)
        · rw [flip]
          exact invariant tail i
    refine ⟨fun counts => f (fun i => canonicalColumn (counts i)), ?_⟩
    intro state
    have same : normalizeColumns (List.finRange width) state =
        fun i => canonicalColumn (columnProjection state i) := by
      funext i
      simp [normalizeColumns, mem_finRange, columnProjection]
    exact (normalized (List.finRange width) state).symm.trans (congrArg f same)
  · rintro ⟨g, factors⟩ state i
    rw [factors, factors, reflectOne_population]

end CVLab
