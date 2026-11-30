import CVLab.IndependentHistory

namespace CVLab

variable {Index Symbol Visible LocalView Port : Type}

def independentLanguage (languages : Index → List Symbol → Prop) (word : List (Index → Symbol)) : Prop :=
  ∀ i, languages i (word.map (· i))

inductive IndependentView (Index LocalView Port : Type) where
  | within (copy : Index) (view : LocalView)
  | between (left : Index) (leftPort : Port) (right : Index) (rightPort : Port) (apart : left ≠ right)

namespace IndependentView

def read (localRead : LocalView → Symbol → Visible) (portRead : Port → Symbol → Visible)
    (combine : Visible → Visible → Visible) : IndependentView Index LocalView Port → (Index → Symbol) → Visible
  | .within i view, symbol => localRead view (symbol i)
  | .between i p j q _, symbol => combine (portRead p (symbol i)) (portRead q (symbol j))

def localChoices [DecidableEq Index] (i : Index) (selected : List (IndependentView Index LocalView Port)) :
    List LocalView :=
  selected.filterMap fun choice => match choice with
    | .within j view => if j = i then some view else none
    | .between .. => none

theorem mem_localChoices [DecidableEq Index] (i : Index) (selected : List (IndependentView Index LocalView Port))
    (view : LocalView) : view ∈ localChoices i selected ↔ within i view ∈ selected := by
  rw [localChoices, List.mem_filterMap]
  constructor
  · rintro ⟨choice, present, found⟩
    cases choice with
    | within j code =>
      by_cases same : j = i
      · subst j
        simp at found
        subst code
        exact present
      · simp [same] at found
    | between => contradiction
  · intro present
    exact ⟨within i view, present, by simp⟩

end IndependentView

section Product

variable [DecidableEq Index]
variable (languages : Index → List Symbol → Prop) (background : Index → Symbol)
variable (localRead : LocalView → Symbol → Visible) (portRead : Port → Symbol → Visible)
variable (combine : Visible → Visible → Visible)
variable (selected : List (IndependentView Index LocalView Port)) (bound : Nat)

private def isolate (i : Index) (symbol : Symbol) (j : Index) : Symbol :=
  if j = i then symbol else background j

private theorem isolate_legal (constant : ∀ i length, languages i (List.replicate length (background i)))
    (i : Index) (word : List Symbol) (allowed : languages i word) :
    independentLanguage languages (word.map (isolate background i)) := by
  intro j
  by_cases same : j = i
  · subst j
    simpa [isolate, List.map_map, Function.comp_def] using allowed
  · simpa [isolate, same, List.map_map, Function.comp_def, List.map_const'] using constant j word.length

private theorem projected_local (constant : ∀ i length, languages i (List.replicate length (background i)))
    (i : Index) (view : Symbol → Visible) (word : List Visible) :
    ProjectsTo (independentLanguage languages) (fun symbol => view (symbol i)) word ↔
      ProjectsTo (languages i) view word := by
  constructor
  · rintro ⟨full, valid, agrees⟩
    exact ⟨full.map (· i), valid i, by simpa [List.map_map, Function.comp_def] using agrees⟩
  · rintro ⟨full, valid, agrees⟩
    refine ⟨full.map (isolate background i), isolate_legal languages background constant i full valid, ?_⟩
    simpa [List.map_map, isolate, Function.comp_def] using agrees

private theorem factor_of_mapped {X Y : Type} (read : X → Y) {word : List X} {factor : List Y}
    (inside : factor <:+: word.map read) : ∃ full : List X, full <:+: word ∧ full.map read = factor := by
  obtain ⟨before, after, split⟩ := inside
  rw [List.append_assoc] at split
  obtain ⟨left, remaining, joined, _, mappedRest⟩ := List.append_eq_map_iff.mp split
  obtain ⟨full, right, rfl, projects, _⟩ := List.map_eq_append_iff.mp mappedRest
  exact ⟨full, ⟨left, right, by simpa [List.append_assoc] using joined.symm⟩, projects⟩

private theorem isolated_projection (constant : ∀ i length, languages i (List.replicate length (background i)))
    (i : Index) (word : List Symbol) (read : (Index → Symbol) → Visible)
    (localView : Symbol → Visible) (convert : Visible → Visible)
    (through : ∀ x, read (isolate background i x) = convert (localView x))
    (visible : ProjectsTo (languages i) localView (word.map localView)) :
    ProjectsTo (independentLanguage languages) read ((word.map (isolate background i)).map read) := by
  obtain ⟨full, valid, agrees⟩ := visible
  refine ⟨full.map (isolate background i), isolate_legal languages background constant i full valid, ?_⟩
  simpa [List.map_map, Function.comp_def, through] using congrArg (List.map convert) agrees

private theorem constant_projection (constant : ∀ i length, languages i (List.replicate length (background i)))
    (i : Index) (word : List Symbol) (read : (Index → Symbol) → Visible)
    (ignores : ∀ x, read (isolate background i x) = read background) :
    ProjectsTo (independentLanguage languages) read ((word.map (isolate background i)).map read) := by
  refine ⟨List.replicate word.length background, ?_, ?_⟩
  · intro j
    simpa only [List.map_replicate] using constant j word.length
  · simp only [List.map_replicate, List.map_map, Function.comp_def, ignores, List.map_const']

/-- Checking all components by internal views is sufficient for the independent product. -/
theorem independent_windowComplete_of_local
    (factors : ∀ i {factor word}, factor <:+: word → languages i word → languages i factor)
    (constant : ∀ i length, languages i (List.replicate length (background i)))
    (localComplete : ∀ i,
      WindowComplete (languages i) ((IndependentView.localChoices i selected).map localRead) bound) :
    WindowComplete (independentLanguage languages)
      (selected.map (IndependentView.read localRead portRead combine)) bound := by
  intro word
  constructor
  · intro legal
    exact ⟨fun factor inside _ i => factors i (inside.map (· i)) (legal i), fun view _ => ⟨word, legal, rfl⟩⟩
  · rintro ⟨windows, projections⟩ i
    apply (localComplete i (word.map (· i))).mpr
    constructor
    · intro factor inside size
      obtain ⟨full, within, rfl⟩ := factor_of_mapped (fun value : Index → Symbol => value i) inside
      exact windows full within (by simpa using size) i
    · intro view present
      obtain ⟨code, member, rfl⟩ := List.mem_map.mp present
      have used := (IndependentView.mem_localChoices i selected code).mp member
      have projected := projections _ (List.mem_map_of_mem used)
      exact (projected_local languages background constant i (localRead code) _).mp
        (by simpa [IndependentView.read, List.map_map, Function.comp_def] using projected)

/-- Cross-component pairs can supply at most single-port information about an isolated local obstruction. -/
theorem local_windowComplete_of_independent
    (factors : ∀ i {factor word}, factor <:+: word → languages i word → languages i factor)
    (constant : ∀ i length, languages i (List.replicate length (background i)))
    (ports : List Port) (covers : ∀ port, port ∈ ports)
    (whole : WindowComplete (independentLanguage languages)
      (selected.map (IndependentView.read localRead portRead combine)) bound) (i : Index) :
    WindowComplete (languages i)
      (((IndependentView.localChoices i selected).map localRead) ++ ports.map portRead) bound := by
  intro word
  constructor
  · intro legal
    exact ⟨fun _ inside _ => factors i inside legal, fun _ _ => ⟨word, legal, rfl⟩⟩
  · rintro ⟨windows, projected⟩
    let combined := word.map (isolate background i)
    have valid : independentLanguage languages combined := by
      apply (whole combined).mpr
      constructor
      · intro factor inside size
        obtain ⟨part, within, rfl⟩ := factor_of_mapped (isolate background i) inside
        exact isolate_legal languages background constant i part (windows part within (by simpa using size))
      · intro view present
        obtain ⟨choice, used, rfl⟩ := List.mem_map.mp present
        have single (port : Port) : ProjectsTo (languages i) (portRead port) (word.map (portRead port)) :=
          projected _ (List.mem_append_right _ (List.mem_map_of_mem (covers port)))
        cases choice with
        | within j code =>
          by_cases same : j = i
          · subst j
            have member := (IndependentView.mem_localChoices i selected code).mpr used
            exact isolated_projection languages background constant i word _ (localRead code) id
              (by simp [IndependentView.read, isolate]) (projected _ (List.mem_append_left _ (List.mem_map_of_mem member)))
          · exact constant_projection languages background constant i word _ (by simp [IndependentView.read, isolate, same])
        | between j p k q apart =>
          by_cases left : j = i
          · subst j
            exact isolated_projection languages background constant i word _ (portRead p)
              (fun value => combine value (portRead q (background k)))
              (by simp [IndependentView.read, isolate, Ne.symm apart]) (single p)
          · by_cases right : k = i
            · subst k
              exact isolated_projection languages background constant i word _ (portRead q)
                (fun value => combine (portRead p (background j)) value)
                (by simp [IndependentView.read, isolate, left]) (single q)
            · exact constant_projection languages background constant i word _
                (by simp [IndependentView.read, isolate, left, right])
    simpa [combined, isolate, List.map_map, Function.comp_def] using valid i

end Product

end CVLab
