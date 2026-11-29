import CVLab.AnchoredInteractions

namespace CVLab

universe u v w x

variable {Index : Type v} {State : Index → Type u} [DecidableEq Index]

private def differenceChoices : List Index → List (List (Index × Bool))
  | [] => [[]]
  | i :: rest => (differenceChoices rest).flatMap fun plan => [(i, false) :: plan, (i, true) :: plan]

private def chosenSlots (plan : List (Index × Bool)) : List Index :=
  plan.filterMap fun entry => if entry.2 then some entry.1 else none

private def omittedSlots (plan : List (Index × Bool)) : List Index :=
  plan.filterMap fun entry => if entry.2 then none else some entry.1

omit [DecidableEq Index] in
private theorem differenceChoices_mem (slots : List Index) {plan : List (Index × Bool)}
    (present : plan ∈ differenceChoices slots) : plan.map Prod.fst = slots := by
  induction slots generalizing plan with
  | nil =>
    have same : plan = [] := by simpa only [differenceChoices, List.mem_singleton] using present
    rw [same]
    rfl
  | cons i rest ih =>
    obtain ⟨tail, mem, shape⟩ := List.mem_flatMap.mp present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at shape
    rcases shape with rfl | rfl <;> simp only [List.map_cons, ih mem]

omit [DecidableEq Index] in
private theorem chosenSlots_sublist (plan : List (Index × Bool)) :
    (chosenSlots plan).Sublist (plan.map Prod.fst) := by
  induction plan with
  | nil => exact .slnil
  | cons entry rest ih =>
    obtain ⟨i, use⟩ := entry
    cases use
    · exact .cons i ih
    · exact .cons₂ i ih

@[nospecialize] private def differenceTerm (anchor : ∀ i, State i) :
    List (Index × Bool) → Observation (∀ i, State i) → Observation (∀ i, State i)
  | [], f => f
  | (i, use) :: rest, f =>
      if use then anchoredDifference anchor i (differenceTerm anchor rest f)
      else anchorSlot anchor i (differenceTerm anchor rest f)

@[nospecialize] private def applyAnchors (anchor : ∀ i, State i) (slots : List Index)
    (f : Observation (∀ i, State i)) : Observation (∀ i, State i) :=
  slots.foldr (anchorSlot anchor) f

private theorem applyAnchors_difference (anchor : ∀ i, State i) (slots : List Index) (i : Index)
    (f : Observation (∀ i, State i)) :
    anchoredDifference anchor i (applyAnchors anchor slots f) =
      applyAnchors anchor slots (anchoredDifference anchor i f) := by
  induction slots with
  | nil => rfl
  | cons j rest ih =>
    change anchoredDifference anchor i (anchorSlot anchor j (applyAnchors anchor rest f)) =
      anchorSlot anchor j (applyAnchors anchor rest (anchoredDifference anchor i f))
    rw [← anchorSlot_difference, ih]

private theorem differenceTerm_eq (anchor : ∀ i, State i) (plan : List (Index × Bool))
    (f : Observation (∀ i, State i)) :
    differenceTerm anchor plan f =
      applyAnchors anchor (omittedSlots plan) (anchoredDifferences anchor (chosenSlots plan) f) := by
  induction plan with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨i, use⟩ := entry
    cases use
    · change anchorSlot anchor i (differenceTerm anchor rest f) =
        anchorSlot anchor i (applyAnchors anchor (omittedSlots rest) (anchoredDifferences anchor (chosenSlots rest) f))
      rw [ih]
    · change anchoredDifference anchor i (differenceTerm anchor rest f) =
        applyAnchors anchor (omittedSlots rest) (anchoredDifference anchor i (anchoredDifferences anchor (chosenSlots rest) f))
      rw [ih, applyAnchors_difference]

private theorem differenceTerm_depends (anchor : ∀ i, State i) (plan : List (Index × Bool))
    (free : List Index) (f : Observation (∀ i, State i))
    (depends : DependsOnSlots (plan.map Prod.fst ++ free) f) :
    DependsOnSlots (chosenSlots plan ++ free) (differenceTerm anchor plan f) := by
  induction plan generalizing free with
  | nil => exact depends
  | cons entry rest ih =>
    obtain ⟨i, use⟩ := entry
    have tailDepends : DependsOnSlots (chosenSlots rest ++ i :: free) (differenceTerm anchor rest f) := by
      apply ih (i :: free)
      intro a b agrees
      apply depends
      intro j mem
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at mem ⊢
      rcases mem with rfl | inRest | inFree
      · exact agrees j (List.mem_append.mpr (Or.inr (by simp)))
      · exact agrees j (List.mem_append.mpr (Or.inl inRest))
      · exact agrees j (List.mem_append.mpr (Or.inr (by simp [inFree])))
    have member (j : Index) (mem : j ∈ chosenSlots rest ++ i :: free) :
        j = i ∨ j ∈ chosenSlots rest ++ free := by
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      exact mem.elim (Or.inr ∘ Or.inl) (fun tail => tail.elim Or.inl (Or.inr ∘ Or.inr))
    cases use with
    | false =>
      intro a b agree
      change differenceTerm anchor rest f (setSlot i (anchor i) a) =
        differenceTerm anchor rest f (setSlot i (anchor i) b)
      apply tailDepends
      intro j mem
      by_cases eq : j = i
      · subst j
        simp only [setSlot_self]
      · have inChosen := (member j mem).resolve_left eq
        rw [setSlot_other _ _ _ _ eq, setSlot_other _ _ _ _ eq, agree j inChosen]
    | true =>
      intro a b agree
      have equal : differenceTerm anchor rest f a = differenceTerm anchor rest f b := by
        apply tailDepends
        intro j mem
        exact agree j (by simpa [chosenSlots, List.filterMap_cons, List.mem_append, List.mem_cons, List.cons_append]
          using (member j mem))
      have anchored :
          anchorSlot anchor i (differenceTerm anchor rest f) a =
            anchorSlot anchor i (differenceTerm anchor rest f) b := by
        apply tailDepends
        intro j mem
        by_cases eq : j = i
        · subst j
          simp only [setSlot_self]
        · have inChosen := (member j mem).resolve_left eq
          rw [setSlot_other _ _ _ _ eq, setSlot_other _ _ _ _ eq]
          exact agree j (by simpa [chosenSlots, List.filterMap_cons, List.mem_append, List.mem_cons, List.cons_append]
            using (Or.inr (a := j = i) inChosen))
      change addObservation (anchorSlot anchor i (differenceTerm anchor rest f)) (differenceTerm anchor rest f) a =
        addObservation (anchorSlot anchor i (differenceTerm anchor rest f)) (differenceTerm anchor rest f) b
      simp only [addObservation, anchored, equal]

@[nospecialize] private def differenceSum (anchor : ∀ i, State i) (f : Observation (∀ i, State i))
    (plans : List (List (Index × Bool))) : Observation (∀ i, State i) :=
  plans.foldr (fun plan acc => addObservation (differenceTerm anchor plan f) acc) zeroObservation

private theorem differenceSum_split (anchor : ∀ i, State i) (i : Index) (f : Observation (∀ j, State j))
    (plans : List (List (Index × Bool))) :
    differenceSum anchor f (plans.flatMap fun plan => [(i, false) :: plan, (i, true) :: plan]) =
      differenceSum anchor f plans := by
  induction plans with
  | nil => rfl
  | cons plan rest ih =>
    let term := differenceTerm anchor plan f
    change addObservation (anchorSlot anchor i term)
        (addObservation (anchoredDifference anchor i term)
          (differenceSum anchor f (rest.flatMap fun p => [(i, false) :: p, (i, true) :: p]))) =
      addObservation term (differenceSum anchor f rest)
    rw [ih]
    funext state
    exact (by decide : ∀ a b c : Bool, (a ^^ ((a ^^ b) ^^ c)) = (b ^^ c)) _ _ _

private theorem differenceSum_complete (anchor : ∀ i, State i) (slots : List Index) (f : Observation (∀ i, State i)) :
    differenceSum anchor f (differenceChoices slots) = f := by
  induction slots with
  | nil => funext state; exact Bool.xor_false _
  | cons i rest ih =>
    change differenceSum anchor f ((differenceChoices rest).flatMap fun plan => [(i, false) :: plan, (i, true) :: plan]) = f
    rw [differenceSum_split, ih]

private theorem differenceSum_degree (anchor : ∀ i, State i) (f : Observation (∀ i, State i))
    (plans : List (List (Index × Bool))) (k : Nat)
    (each : ∀ plan ∈ plans, SlotDegree k (differenceTerm anchor plan f)) :
    SlotDegree k (differenceSum anchor f plans) := by
  induction plans with
  | nil => exact .zero
  | cons plan rest ih =>
    exact .add (each plan (by simp)) (ih (fun other present => each other (List.mem_cons_of_mem _ present)))

private theorem differences_append (anchor : ∀ i, State i) (first rest : List Index) (f : Observation (∀ i, State i)) :
    anchoredDifferences anchor (first ++ rest) f =
      anchoredDifferences anchor first (anchoredDifferences anchor rest f) := by
  simp only [anchoredDifferences, List.foldr_append]

theorem anchoredDifferences_const_zero (anchor : ∀ i, State i) (slots : List Index) :
    anchoredDifferences anchor slots zeroObservation = zeroObservation := by
  induction slots with
  | nil => rfl
  | cons i rest ih =>
    change anchoredDifference anchor i (anchoredDifferences anchor rest zeroObservation) = _
    rw [ih]
    rfl

private theorem applyAnchors_zero (anchor : ∀ i, State i) (slots : List Index) :
    applyAnchors anchor slots zeroObservation = zeroObservation := by
  induction slots with
  | nil => rfl
  | cons i rest ih =>
    change anchorSlot anchor i (applyAnchors anchor rest zeroObservation) = _
    rw [ih]
    rfl

/-- Differences across any `k+1` distinct slots characterize interaction order at most `k`.
    The remaining slots stay free while testing the difference. -/
theorem anchoredDifferences_degree_iff (anchor : ∀ i, State i) (slots : List Index)
    (covers : ∀ i, i ∈ slots) (distinct : slots.Nodup) (k : Nat) (f : Observation (∀ i, State i)) :
    SlotDegree k f ↔
      ∀ tested, tested.Nodup → tested.length = k + 1 → anchoredDifferences anchor tested f = zeroObservation := by
  constructor
  · intro low tested noDuplicates count
    funext state
    rw [anchoredDifferences_at anchor tested noDuplicates]
    have mapped : ((tested.map (fun i => (⟨i, anchor i, state i⟩ : SlotChange State))).map SlotChange.slot).Nodup := by
      simpa only [List.map_map, Function.comp_def, List.map_id'] using noDuplicates
    have enough : k < (tested.map (fun i => (⟨i, anchor i, state i⟩ : SlotChange State))).length := by
      rw [List.length_map, count]
      omega
    exact congrFun (slotDegree_annihilated low _ mapped enough) state
  · intro all
    rw [← differenceSum_complete anchor slots f]
    apply differenceSum_degree
    intro plan present
    have full := differenceChoices_mem slots present
    by_cases small : (chosenSlots plan).length ≤ k
    · apply BoolSpan.generator
      refine ⟨chosenSlots plan, small, ?_⟩
      have dependence : DependsOnSlots (plan.map Prod.fst ++ []) f := by
        intro a b agree
        have equal : a = b := funext fun i => agree i (by simpa only [List.append_nil, full] using covers i)
        rw [equal]
      simpa only [List.append_nil] using differenceTerm_depends anchor plan [] f dependence
    · let chosen := chosenSlots plan
      let take := chosen.length - (k + 1)
      let suffix := chosen.drop take
      have chosenDistinct : chosen.Nodup := (chosenSlots_sublist plan).nodup (full ▸ distinct)
      have suffixDistinct : suffix.Nodup := (List.drop_sublist take chosen).nodup chosenDistinct
      have lengthEq : suffix.length = k + 1 := by
        simp only [suffix, List.length_drop, take, chosen]
        omega
      have fact : chosen.take take ++ suffix = chosen := List.take_append_drop _ _
      have disappear : anchoredDifferences anchor suffix f = zeroObservation := all suffix suffixDistinct lengthEq
      rw [differenceTerm_eq, show chosenSlots plan = chosen from rfl, ← fact,
        differences_append, disappear, anchoredDifferences_const_zero, applyAnchors_zero]
      exact .zero

omit [DecidableEq Index] in
theorem slotDegree_zero_constant {f : Observation (∀ i, State i)} (low : SlotDegree 0 f)
    (a b : ∀ i, State i) : f a = f b := by
  induction low with
  | zero => rfl
  | generator seed =>
    obtain ⟨scope, length, depends⟩ := seed
    have empty : scope = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero length)
    exact depends a b (by simp [empty])
  | add _ _ left right => simp only [addObservation, left, right]

private theorem differenceTerm_zero_on_support (anchor : ∀ i, State i) (scope : List Index)
    (plan : List (Index × Bool)) (f : Observation (∀ i, State i))
    (zero : ∀ s, (∀ i, i ∉ scope → s i = anchor i) → f s = false)
    (s : ∀ i, State i) (supported : ∀ i, i ∉ scope → s i = anchor i) :
    differenceTerm anchor plan f s = false := by
  induction plan generalizing s with
  | nil => exact zero s supported
  | cons entry rest ih =>
    obtain ⟨i, use⟩ := entry
    have supportedAfter (j : Index) (outside : j ∉ scope) : setSlot i (anchor i) s j = anchor j := by
      by_cases same : j = i
      · subst j
        exact setSlot_self _ _ _
      · rw [setSlot_other _ _ _ _ same, supported j outside]
    cases use
    · exact ih _ supportedAfter
    · change Bool.xor (differenceTerm anchor rest f (setSlot i (anchor i) s))
        (differenceTerm anchor rest f s) = false
      rw [ih _ supportedAfter, ih _ supported]
      rfl

/-- A degree-`k` observation is determined by inputs that differ from the
    anchor on at most `k` slots. This uses sparse inputs, not a restricted orbit. -/
theorem slotDegree_detected_on_sparse_inputs (anchor : ∀ i, State i) (slots : List Index)
    (covers : ∀ i, i ∈ slots) (distinct : slots.Nodup) {k : Nat} {f : Observation (∀ i, State i)}
    (degree : SlotDegree k f)
    (zero : ∀ (scope : List Index) (s : ∀ i, State i), scope.length ≤ k →
      (∀ i, i ∉ scope → s i = anchor i) → f s = false) :
    f = zeroObservation := by
  rw [← differenceSum_complete anchor slots f]
  have termZero (plan : List (Index × Bool)) (present : plan ∈ differenceChoices slots) :
      differenceTerm anchor plan f = zeroObservation := by
    have full := differenceChoices_mem slots present
    let scope := chosenSlots plan
    by_cases small : scope.length ≤ k
    · have depends : DependsOnSlots (plan.map Prod.fst ++ []) f := by
        intro a b agree
        rw [show a = b from funext fun i => agree i (by simpa only [List.append_nil, full] using covers i)]
      have onScope : DependsOnSlots scope (differenceTerm anchor plan f) := by
        simpa only [List.append_nil] using differenceTerm_depends anchor plan [] f depends
      funext s
      let masked : ∀ i, State i := fun i => if i ∈ scope then s i else anchor i
      have same : differenceTerm anchor plan f s = differenceTerm anchor plan f masked :=
        onScope s masked (fun i inside => (if_pos inside).symm)
      rw [same]
      exact differenceTerm_zero_on_support anchor scope plan f (fun input => zero scope input small)
        masked (fun i outside => if_neg outside)
    · have scopeDistinct : scope.Nodup := (chosenSlots_sublist plan).nodup (full ▸ distinct)
      have vanish : anchoredDifferences anchor scope f = zeroObservation := by
        funext s
        rw [anchoredDifferences_at anchor scope scopeDistinct]
        have noDuplicates :
            ((scope.map (fun i => (⟨i, anchor i, s i⟩ : SlotChange State))).map SlotChange.slot).Nodup := by
          simpa only [List.map_map, Function.comp_def, List.map_id'] using scopeDistinct
        have large : k < (scope.map (fun i => (⟨i, anchor i, s i⟩ : SlotChange State))).length := by
          simp only [List.length_map]
          omega
        exact congrFun (slotDegree_annihilated degree _ noDuplicates large) s
      rw [differenceTerm_eq, show chosenSlots plan = scope from rfl, vanish, applyAnchors_zero]
  generalize same : differenceChoices slots = plans at termZero ⊢
  clear same
  induction plans with
  | nil => rfl
  | cons plan rest ih =>
    change addObservation (differenceTerm anchor plan f) (differenceSum anchor f rest) = _
    rw [termZero plan (by simp), ih (fun next member => termZero next (List.mem_cons_of_mem _ member))]
    rfl

omit [DecidableEq Index] in
/-- Pulling an order-`k` observation back through a substitution that uses at
    most `arity` inputs per output slot gives order at most `k * arity`. -/
theorem slotDegree_through_substitution {OutputIndex : Type x} {OutputState : OutputIndex → Type w}
    (substitute : (∀ i, State i) → (∀ j, OutputState j))
    (support : OutputIndex → List Index) (arity : Nat)
    (bound : ∀ j, (support j).length ≤ arity)
    (locality : ∀ j a b, (∀ i ∈ support j, a i = b i) → substitute a j = substitute b j)
    {k : Nat} {f : Observation (∀ j, OutputState j)} (degree : SlotDegree k f) :
    SlotDegree (k * arity) (fun input => f (substitute input)) := by
  have supportLength (slots : List OutputIndex) : (slots.flatMap support).length ≤ slots.length * arity := by
    induction slots with
    | nil => simp
    | cons j rest ih =>
      have one := bound j
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  induction degree with
  | zero => exact .zero
  | generator member =>
    obtain ⟨slots, size, depends⟩ := member
    refine .generator ⟨slots.flatMap support, Nat.le_trans (supportLength slots) (Nat.mul_le_mul_right arity size), ?_⟩
    intro a b agree
    apply depends
    intro j present
    apply locality
    intro i localMem
    exact agree i (List.mem_flatMap.mpr ⟨j, present, localMem⟩)
  | add _ _ left right => exact .add left right

end CVLab
