import CVLab.SlotInteraction

namespace CVLab

universe u v

variable {Index : Type v} {State : Index → Type u} [DecidableEq Index]

@[nospecialize] def anchorSlot (anchor : ∀ i, State i) (i : Index)
    (f : Observation (∀ i, State i)) : Observation (∀ i, State i) :=
  pullback (setSlot i (anchor i)) f

@[nospecialize] def anchoredDifference (anchor : ∀ i, State i) (i : Index)
    (f : Observation (∀ i, State i)) : Observation (∀ i, State i) :=
  addObservation (anchorSlot anchor i f) f

@[nospecialize] def anchoredDifferences (anchor : ∀ i, State i) (slots : List Index)
    (f : Observation (∀ i, State i)) : Observation (∀ i, State i) :=
  slots.foldr (anchoredDifference anchor) f

theorem anchoredDifferences_at (anchor : ∀ i, State i) (slots : List Index) (distinct : slots.Nodup)
    (f : Observation (∀ i, State i)) (state : ∀ i, State i) :
    anchoredDifferences anchor slots f state =
      slotDifferences (slots.map (fun i => ⟨i, anchor i, state i⟩)) f state := by
  induction slots generalizing state with
  | nil => rfl
  | cons i rest ih =>
    have disjoint := (List.nodup_cons.mp distinct).1
    have good := (List.nodup_cons.mp distinct).2
    have restore : setSlot i (state i) state = state := insertSlot_restrict _ _
    have unaffected :
        rest.map (fun j => (⟨j, anchor j, setSlot i (anchor i) state j⟩ : SlotChange State)) =
          rest.map (fun j => ⟨j, anchor j, state j⟩) := by
      apply List.map_congr_left
      intro j mem
      have different : j ≠ i := fun eq => disjoint (eq ▸ mem)
      rw [setSlot_other i (anchor i) state j different]
    change Bool.xor (anchoredDifferences anchor rest f (setSlot i (anchor i) state))
        (anchoredDifferences anchor rest f state) =
      Bool.xor (slotDifferences (rest.map (fun j => ⟨j, anchor j, state j⟩)) f (setSlot i (anchor i) state))
        (slotDifferences (rest.map (fun j => ⟨j, anchor j, state j⟩)) f (setSlot i (state i) state))
    rw [ih good, ih good, unaffected, restore]

theorem anchorSlot_degree (anchor : ∀ i, State i) (universeSlots : List Index)
    (covers : ∀ i, i ∈ universeSlots) (i : Index) (f : Observation (∀ i, State i)) :
    SlotDegree (universeSlots.length - 1) (anchorSlot anchor i f) := by
  apply BoolSpan.generator
  refine ⟨universeSlots.erase i, by simp only [List.length_erase_of_mem (covers i), Nat.le_refl], ?_⟩
  intro a b same
  change f (setSlot i (anchor i) a) = f (setSlot i (anchor i) b)
  congr 1
  funext j
  by_cases equal : j = i
  · subst j
    rw [setSlot_self, setSlot_self]
  · rw [setSlot_other _ _ _ _ equal, setSlot_other _ _ _ _ equal]
    exact same j ((List.mem_erase_of_ne equal).mpr (covers j))

/-- The discrepancy between the original function and any partial projection
    is a sum of functions omitting at least one slot. -/
theorem anchoredDifferences_remainder (anchor : ∀ i, State i) (universeSlots : List Index)
    (covers : ∀ i, i ∈ universeSlots) (slots : List Index) (f : Observation (∀ i, State i)) :
    SlotDegree (universeSlots.length - 1) (addObservation f (anchoredDifferences anchor slots f)) := by
  induction slots with
  | nil =>
    have cancel : addObservation f f = zeroObservation := by funext state; exact Bool.xor_self _
    change SlotDegree _ (addObservation f f)
    rw [cancel]
    exact .zero
  | cons i rest ih =>
    let tail := anchoredDifferences anchor rest f
    have sums : addObservation f (anchoredDifferences anchor (i :: rest) f) =
        addObservation (addObservation f tail) (anchorSlot anchor i tail) := by
      funext state
      change Bool.xor (f state) (Bool.xor ((anchorSlot anchor i tail) state) (tail state)) =
        Bool.xor (Bool.xor (f state) (tail state)) ((anchorSlot anchor i tail) state)
      rw [Bool.xor_comm ((anchorSlot anchor i tail) state), Bool.xor_assoc]
    rw [sums]
    exact .add ih (anchorSlot_degree anchor universeSlots covers i tail)

theorem anchoredDifferences_complete_kernel (anchor : ∀ i, State i) (slots : List Index)
    (covers : ∀ i, i ∈ slots) (distinct : slots.Nodup) (nonempty : 0 < slots.length)
    (f : Observation (∀ i, State i)) :
    anchoredDifferences anchor slots f = zeroObservation ↔ SlotDegree (slots.length - 1) f := by
  constructor
  · intro vanish
    have remainder := anchoredDifferences_remainder anchor slots covers slots f
    have cancel : addObservation f zeroObservation = f := by funext state; exact Bool.xor_false _
    rwa [vanish, cancel] at remainder
  · intro low
    funext state
    rw [anchoredDifferences_at anchor slots distinct]
    have noDuplicates : ((slots.map (fun i => (⟨i, anchor i, state i⟩ : SlotChange State))).map SlotChange.slot).Nodup := by
      simpa only [List.map_map, Function.comp_def, List.map_id'] using distinct
    have enough : slots.length - 1 < (slots.map (fun i => (⟨i, anchor i, state i⟩ : SlotChange State))).length := by
      simp only [List.length_map]
      omega
    exact congrFun (slotDegree_annihilated low _ noDuplicates enough) state

private theorem anchorSlot_commute (anchor : ∀ i, State i) (i j : Index)
    (f : Observation (∀ i, State i)) :
    anchorSlot anchor i (anchorSlot anchor j f) = anchorSlot anchor j (anchorSlot anchor i f) := by
  by_cases equal : i = j
  · subst j
    rfl
  · funext state
    change f (setSlot j (anchor j) (setSlot i (anchor i) state)) =
      f (setSlot i (anchor i) (setSlot j (anchor j) state))
    congr 1
    funext k
    by_cases first : k = i
    · subst k
      simp only [setSlot_other j _ _ i equal, setSlot_self]
    · by_cases second : k = j
      · subst k
        simp only [setSlot_other i _ _ j first, setSlot_self]
      · simp only [setSlot_other i _ _ k first, setSlot_other j _ _ k second]

private theorem anchorSlot_idempotent (anchor : ∀ i, State i) (i : Index)
    (f : Observation (∀ i, State i)) :
    anchorSlot anchor i (anchorSlot anchor i f) = anchorSlot anchor i f := by
  funext state
  change f (setSlot i (anchor i) (setSlot i (anchor i) state)) = f (setSlot i (anchor i) state)
  congr 1
  funext k
  by_cases same : k = i
  · subst k
    rw [setSlot_self, setSlot_self]
  · rw [setSlot_other _ _ _ _ same]

private theorem anchorSlot_add (anchor : ∀ i, State i) (i : Index)
    (f g : Observation (∀ i, State i)) :
    anchorSlot anchor i (addObservation f g) =
      addObservation (anchorSlot anchor i f) (anchorSlot anchor i g) := rfl

theorem anchorSlot_difference (anchor : ∀ i, State i) (i j : Index)
    (f : Observation (∀ i, State i)) :
    anchorSlot anchor i (anchoredDifference anchor j f) =
      anchoredDifference anchor j (anchorSlot anchor i f) := by
  simp only [anchoredDifference, anchorSlot_add, anchorSlot_commute anchor i j]

theorem anchoredDifferences_face_zero (anchor : ∀ i, State i) (slots : List Index)
    (i : Index) (member : i ∈ slots) (f : Observation (∀ i, State i)) :
    anchorSlot anchor i (anchoredDifferences anchor slots f) = zeroObservation := by
  induction slots with
  | nil => simp at member
  | cons head rest ih =>
    let tail := anchoredDifferences anchor rest f
    change anchorSlot anchor i (anchoredDifference anchor head tail) = _
    rcases List.mem_cons.mp member with rfl | after
    · rw [anchoredDifference, anchorSlot_add, anchorSlot_idempotent]
      funext state
      exact Bool.xor_self _
    · rw [anchorSlot_difference, show anchorSlot anchor i tail = zeroObservation from ih after]
      rfl

theorem anchoredDifferences_fixed (anchor : ∀ i, State i) (slots : List Index)
    (f : Observation (∀ i, State i)) :
    anchoredDifferences anchor slots f = f ↔ ∀ i ∈ slots, anchorSlot anchor i f = zeroObservation := by
  constructor
  · intro fixed i member
    rw [← congrArg (anchorSlot anchor i) fixed]
    exact anchoredDifferences_face_zero anchor slots i member f
  · intro all
    induction slots with
    | nil => rfl
    | cons head rest ih =>
      change anchoredDifference anchor head (anchoredDifferences anchor rest f) = _
      rw [ih (fun i member => all i (List.mem_cons_of_mem _ member)),
        anchoredDifference, all head (by simp)]
      funext state
      exact Bool.false_xor _

theorem anchoredDifferences_idempotent (anchor : ∀ i, State i) (slots : List Index)
    (f : Observation (∀ i, State i)) :
    anchoredDifferences anchor slots (anchoredDifferences anchor slots f) =
      anchoredDifferences anchor slots f :=
  (anchoredDifferences_fixed anchor slots _).mpr
    (fun i member => anchoredDifferences_face_zero anchor slots i member f)

theorem anchoredDifference_commute (anchor : ∀ i, State i) (i j : Index)
    (f : Observation (∀ i, State i)) :
    anchoredDifference anchor i (anchoredDifference anchor j f) =
      anchoredDifference anchor j (anchoredDifference anchor i f) := by
  simp only [anchoredDifference, anchorSlot_add, anchorSlot_commute anchor i j]
  funext state
  exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

theorem anchoredDifferences_perm (anchor : ∀ i, State i) {first second : List Index}
    (permutation : first.Perm second) (f : Observation (∀ i, State i)) :
    anchoredDifferences anchor first f = anchoredDifferences anchor second f :=
  permutation.foldr_eq' (fun i _ j _ g => anchoredDifference_commute anchor j i g) f

theorem anchoredDifferences_add (anchor : ∀ i, State i) (slots : List Index)
    (f g : Observation (∀ i, State i)) :
    anchoredDifferences anchor slots (addObservation f g) =
      addObservation (anchoredDifferences anchor slots f) (anchoredDifferences anchor slots g) := by
  induction slots with
  | nil => rfl
  | cons i rest ih =>
    change anchoredDifference anchor i (anchoredDifferences anchor rest (addObservation f g)) =
      addObservation (anchoredDifference anchor i (anchoredDifferences anchor rest f))
        (anchoredDifference anchor i (anchoredDifferences anchor rest g))
    rw [ih]
    simp only [anchoredDifference, anchorSlot_add]
    funext state
    exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

end CVLab
