import CVLab.CausalBackwardSlice

namespace CVLab

open BooleanPolynomial

/-- The unknowns are external reads of update gates and unwritten sites read
    by the condition. A written site is supplied by a shared causal gate. -/
def causalSynthesisInputs (checks : List SpacetimeSite)
    (condition : BooleanPolynomial SpacetimeSite) : List SpacetimeSite :=
  ((checks.flatMap causalReads) ++ condition.variables).filter
    fun site => !causalWritten checks.contains site

theorem causalSynthesisInputs_iff (checks : List SpacetimeSite)
    (condition : BooleanPolynomial SpacetimeSite) (site : SpacetimeSite) :
    site ∈ causalSynthesisInputs checks condition ↔
      CausalInput checks.contains site ∨
        (site ∈ condition.variables ∧ causalWritten checks.contains site = false) := by
  simp only [causalSynthesisInputs,List.mem_filter,List.mem_append,List.mem_flatMap,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨check,listed,used⟩ | outside,unwritten⟩
    · exact Or.inl ⟨unwritten,check,List.contains_iff_mem.mpr listed,used⟩
    · exact Or.inr ⟨outside,unwritten⟩
  · rintro (⟨unwritten,check,selected,used⟩ | ⟨outside,unwritten⟩)
    · exact ⟨Or.inl ⟨check,List.contains_iff_mem.mp selected,used⟩,unwritten⟩
    · exact ⟨Or.inr outside,unwritten⟩

theorem causalSynthesisInputs_length (checks : List SpacetimeSite)
    (condition : BooleanPolynomial SpacetimeSite) :
    (causalSynthesisInputs checks condition).length ≤ 9*checks.length + condition.variables.length := by
  have reads : (checks.flatMap causalReads).length = 9*checks.length := by
    induction checks with
    | nil => rfl
    | cons head tail ih =>
      simp [List.flatMap_cons,causalReads,moore,ih]
      omega
  unfold causalSynthesisInputs
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [List.length_append,reads]
  exact Nat.le_refl _

abbrev CausalSynthesisBoundary (checks : List SpacetimeSite)
    (condition : BooleanPolynomial SpacetimeSite) :=
  {site : SpacetimeSite // site ∈ causalSynthesisInputs checks condition} → Bool

def extendCausalSynthesisBoundary {checks : List SpacetimeSite}
    {condition : BooleanPolynomial SpacetimeSite}
    (input : CausalSynthesisBoundary checks condition) : Trace :=
  fun site => if listed : site ∈ causalSynthesisInputs checks condition
    then input ⟨site,listed⟩ else false

/-- Eliminate all internal configuration variables by shared local
    computation. This equivalence applies to any finite geometry and any
    additional Boolean condition on finitely many cells. -/
theorem causalSynthesis_iff {rule : Rule} (encoding : LocalPolynomialRule rule)
    (checks : List SpacetimeSite) (condition : BooleanPolynomial SpacetimeSite) :
    (∃ trace, (SpacetimeSystem rule).ValidOn (fun check => check ∈ checks) trace ∧ condition.eval trace = true) ↔
      ∃ input : CausalSynthesisBoundary checks condition,
        condition.eval (sparseCausalTrace encoding checks (extendCausalSynthesisBoundary input)) = true := by
  constructor
  · rintro ⟨trace,valid,accepts⟩
    let input : CausalSynthesisBoundary checks condition := fun site => trace site.val
    let background := extendCausalSynthesisBoundary input
    refine ⟨input,?_⟩
    rw [sparseCausalTrace_sound]
    have traceIsSolution : trace = causalTrace encoding checks.contains trace :=
      (causalTrace_iff encoding _ _ _).mpr ⟨fun _ _ => rfl,
        fun check enabled => valid check (List.contains_iff_mem.mp enabled)⟩
    have agrees (site : SpacetimeSite) (listed : site ∈ causalSynthesisInputs checks condition) :
        background site = trace site := dif_pos listed
    have same : condition.eval (causalTrace encoding checks.contains background) = condition.eval trace := by
      apply eval_congr
      intro site listed
      cases written : causalWritten checks.contains site
      · rw [causalTrace_unwritten encoding checks.contains background site written]
        exact agrees site ((causalSynthesisInputs_iff _ _ _).mpr (Or.inr ⟨listed,written⟩))
      · have computed := causalTrace_congr_inputs encoding checks.contains (a := background) (b := trace)
          (fun inlet needed => agrees inlet ((causalSynthesisInputs_iff _ _ _).mpr (Or.inl needed))) site written
        exact computed.trans (congrFun traceIsSolution site).symm
    exact same.trans accepts
  · rintro ⟨input,accepts⟩
    refine ⟨sparseCausalTrace encoding checks (extendCausalSynthesisBoundary input),?_,accepts⟩
    rw [sparseCausalTrace_sound]
    intro check listed
    exact causalTrace_valid encoding checks.contains _ check (List.contains_iff_mem.mpr listed)

abbrev SlicedSynthesisBoundary (checks : List SpacetimeSite)
    (condition : BooleanPolynomial SpacetimeSite) :=
  {site : SpacetimeSite // site ∈ (sparseCausalSlice checks condition.variables).inputs} → Bool

def extendSlicedSynthesisBoundary {checks : List SpacetimeSite}
    {condition : BooleanPolynomial SpacetimeSite}
    (input : SlicedSynthesisBoundary checks condition) : Trace :=
  fun site => if listed : site ∈ (sparseCausalSlice checks condition.variables).inputs
    then input ⟨site,listed⟩ else false

theorem slicedSynthesisBoundary_size (checks : List SpacetimeSite)
    (condition : BooleanPolynomial SpacetimeSite) :
    (sparseCausalSlice checks condition.variables).inputs.size ≤
      condition.variables.length + 8*(sparseCausalSlice checks condition.variables).checks.length := by
  have size := sliceCausalSchedule_inputs_bound (sparseCausalSchedule checks) (Std.TreeSet.ofList condition.variables)
  have bounds := Std.TreeSet.size_ofList_le (cmp := compare) (l := condition.variables)
  change (sparseCausalSlice checks condition.variables).inputs.size ≤
    condition.variables.length + 8*(sparseCausalSlice checks condition.variables).checks.length
  exact Nat.le_trans size (Nat.add_le_add_right bounds _)

/-- A witness needs only the live boundary inputs for the requested
    condition. Values at omitted checks still extend to a valid trace. -/
theorem causalSynthesis_sliced_iff {rule : Rule} (encoding : LocalPolynomialRule rule)
    (checks : List SpacetimeSite) (condition : BooleanPolynomial SpacetimeSite) :
    (∃ trace, (SpacetimeSystem rule).ValidOn (fun check => check ∈ checks) trace ∧ condition.eval trace = true) ↔
      ∃ input : SlicedSynthesisBoundary checks condition,
        condition.eval (sparseCausalObserve encoding checks condition.variables
          (extendSlicedSynthesisBoundary input)) = true := by
  constructor
  · rintro ⟨trace,valid,accepts⟩
    let input : SlicedSynthesisBoundary checks condition := fun site => trace site.val
    let boundary := extendSlicedSynthesisBoundary input
    refine ⟨input,?_⟩
    have computed : sparseCausalTrace encoding checks trace = trace := by
      rw [sparseCausalTrace_sound]
      exact ((causalTrace_iff encoding _ _ _).mpr
        ⟨fun _ _ => rfl,fun check enabled => valid check (List.contains_iff_mem.mp enabled)⟩).symm
    have same : condition.eval trace = condition.eval (sparseCausalObserve encoding checks condition.variables boundary) := by
      apply eval_congr
      intro site listed
      have observed := sparseCausalObserve_congr encoding checks condition.variables trace boundary
        (fun inlet inside => by
          change trace inlet = extendSlicedSynthesisBoundary input inlet
          simp [extendSlicedSynthesisBoundary,inside,input]) site listed
      rwa [computed] at observed
    exact same.symm.trans accepts
  · rintro ⟨input,accepts⟩
    let boundary := extendSlicedSynthesisBoundary input
    refine ⟨sparseCausalTrace encoding checks boundary,?_,?_⟩
    · rw [sparseCausalTrace_sound]
      intro check listed
      exact causalTrace_valid encoding checks.contains _ check (List.contains_iff_mem.mpr listed)
    · have same : condition.eval (sparseCausalObserve encoding checks condition.variables boundary) =
          condition.eval (sparseCausalTrace encoding checks boundary) :=
        eval_congr condition (sparseCausalObserve_sound encoding checks condition.variables boundary)
      exact same.symm.trans accepts

/-- A finite list of connections can join any time slices, including the
    last slice to a translated initial slice. -/
def causalConnections (joins : List (SpacetimeSite × SpacetimeSite)) :
    BooleanPolynomial SpacetimeSite :=
  joins.foldr (fun (first,second) rest =>
    .mul (.add (.const true) (.add (.var first) (.var second))) rest) (.const true)

theorem causalConnections_iff (joins : List (SpacetimeSite × SpacetimeSite)) (trace : Trace) :
    (causalConnections joins).eval trace = true ↔
      ∀ first second, (first,second) ∈ joins → trace first = trace second := by
  induction joins with
  | nil => simp [causalConnections,eval]
  | cons head tail ih =>
    rcases head with ⟨first,second⟩
    have pair : ∀ a b : Bool, Bool.xor true (Bool.xor a b) = true ↔ a = b := by decide
    simp only [causalConnections,List.foldr_cons,eval,Bool.and_eq_true_iff,pair,List.mem_cons] at *
    constructor
    · rintro ⟨same,rest⟩ left right (equal | listed)
      · cases equal
        exact same
      · exact (ih.mp rest) left right listed
    · intro same
      exact ⟨same _ _ (Or.inl rfl),ih.mpr (fun l r listed => same l r (Or.inr listed))⟩

end CVLab
