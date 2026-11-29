import CVLab.SlotContext
import CVLab.Lifting

namespace CVLab

universe u v w

variable {Index : Type v} {State : Index → Type u}

def DependsOnSlots (slots : List Index) (f : Observation (∀ i, State i)) : Prop :=
  ∀ a b, (∀ i ∈ slots, a i = b i) → f a = f b

/-- Each summand can be an arbitrary function of at most `degree` whole slots. -/
def SlotDegree (degree : Nat) (f : Observation (∀ i, State i)) : Prop :=
  BoolSpan (fun component => ∃ slots : List Index, slots.length ≤ degree ∧ DependsOnSlots slots component) f

theorem slotDegree_of_support {slots : List Index} {f : Observation (∀ i, State i)}
    (depends : DependsOnSlots slots f) : SlotDegree slots.length f :=
  .generator ⟨slots, Nat.le_refl _, depends⟩

theorem slotDegree_of_complete_support (slots : List Index) (covers : ∀ i, i ∈ slots)
    (f : Observation (∀ i, State i)) : SlotDegree slots.length f := by
  apply slotDegree_of_support
  intro a b same
  rw [show a = b from funext fun i => same i (covers i)]

theorem slotDegree_pullback {Other : Index → Type w} (encode : ∀ i, Other i → State i)
    {degree : Nat} {f : Observation (∀ i, State i)} (member : SlotDegree degree f) :
    SlotDegree degree (fun states => f (fun i => encode i (states i))) := by
  induction member with
  | zero => exact .zero
  | generator seed =>
    obtain ⟨slots, bound, depends⟩ := seed
    exact .generator ⟨slots, bound, fun a b agrees =>
      depends _ _ (fun i present => congrArg (encode i) (agrees i present))⟩
  | add _ _ left right => exact .add left right

structure SlotChange (State : Index → Type u) where
  slot : Index
  low : State slot
  high : State slot

variable [DecidableEq Index]

@[nospecialize] def setSlot (slot : Index) (value : State slot) (states : ∀ i, State i) : ∀ i, State i :=
  insertSlot slot value (fun i => states i.val)

@[simp] theorem setSlot_self (slot : Index) (value : State slot) (states : ∀ i, State i) :
    setSlot slot value states slot = value := insertSlot_self _ _ _

theorem setSlot_other (slot : Index) (value : State slot) (states : ∀ i, State i)
    (i : Index) (different : i ≠ slot) : setSlot slot value states i = states i :=
  insertSlot_other _ _ _ ⟨i, different⟩

@[nospecialize] def slotDifference (change : SlotChange State) (f : Observation (∀ i, State i)) : Observation (∀ i, State i) :=
  fun states => Bool.xor (f (setSlot change.slot change.low states)) (f (setSlot change.slot change.high states))

@[nospecialize] def slotDifferences (changes : List (SlotChange State)) (f : Observation (∀ i, State i)) :
    Observation (∀ i, State i) :=
  changes.foldr slotDifference f

theorem slotDifference_depends {slots : List Index} {f : Observation (∀ i, State i)}
    (depends : DependsOnSlots slots f) (change : SlotChange State) :
    DependsOnSlots slots (slotDifference change f) := by
  intro a b agree
  have fixed (value : State change.slot) :
      f (setSlot change.slot value a) = f (setSlot change.slot value b) := by
    apply depends
    intro i inside
    by_cases same : i = change.slot
    · subst i
      simp
    · rw [setSlot_other _ _ _ _ same, setSlot_other _ _ _ _ same, agree i inside]
  simp only [slotDifference, fixed]

theorem slotDifferences_depend {slots : List Index} {f : Observation (∀ i, State i)}
    (depends : DependsOnSlots slots f) (changes : List (SlotChange State)) :
    DependsOnSlots slots (slotDifferences changes f) := by
  induction changes with
  | nil => exact depends
  | cons change rest ih => exact slotDifference_depends ih change

theorem slotDifference_zero_of_absent {slots : List Index} {f : Observation (∀ i, State i)}
    (depends : DependsOnSlots slots f) (change : SlotChange State) (outside : change.slot ∉ slots) :
    slotDifference change f = zeroObservation := by
  have fixed (states : ∀ i, State i) :
      f (setSlot change.slot change.low states) = f (setSlot change.slot change.high states) := by
    apply depends
    intro i inside
    have different : i ≠ change.slot := fun equal => outside (equal ▸ inside)
    rw [setSlot_other _ _ _ _ different, setSlot_other _ _ _ _ different]
  funext states
  simp [slotDifference, zeroObservation, fixed]

@[simp] theorem slotDifference_zero (change : SlotChange State) :
    slotDifference change zeroObservation = zeroObservation := rfl

theorem slotDifferences_zero_of_absent {slots : List Index} {f : Observation (∀ i, State i)}
    (depends : DependsOnSlots slots f) (changes : List (SlotChange State))
    (outside : ∃ change ∈ changes, change.slot ∉ slots) : slotDifferences changes f = zeroObservation := by
  induction changes with
  | nil => simp at outside
  | cons change rest ih =>
    change slotDifference change (slotDifferences rest f) = _
    by_cases inside : change.slot ∈ slots
    · rw [ih, slotDifference_zero]
      obtain ⟨other, present, absent⟩ := outside
      rcases List.mem_cons.mp present with rfl | member
      · exact (absent inside).elim
      · exact ⟨other, member, absent⟩
    · exact slotDifference_zero_of_absent (slotDifferences_depend depends rest) change inside

theorem nodup_length_of_subset (xs ys : List Index) (distinct : xs.Nodup)
    (sub : ∀ i ∈ xs, i ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons i xs ih =>
    have head := sub i (by simp)
    have tail : ∀ j ∈ xs, j ∈ ys.erase i := by
      intro j member
      have different : j ≠ i := fun equal => (List.nodup_cons.mp distinct).1 (equal ▸ member)
      exact (List.mem_erase_of_ne different).mpr (sub j (List.mem_cons_of_mem _ member))
    have shorter := ih (ys.erase i) (List.nodup_cons.mp distinct).2 tail
    rw [List.length_erase_of_mem head] at shorter
    have positive := List.length_pos_of_mem head
    simp only [List.length_cons]
    omega

private theorem slotDifference_add (change : SlotChange State) (f g : Observation (∀ i, State i)) :
    slotDifference change (addObservation f g) =
      addObservation (slotDifference change f) (slotDifference change g) := by
  funext states
  simp only [slotDifference, addObservation]
  cases f (setSlot change.slot change.low states) <;> cases f (setSlot change.slot change.high states) <;>
    cases g (setSlot change.slot change.low states) <;> cases g (setSlot change.slot change.high states) <;> decide

theorem slotDifferences_add (changes : List (SlotChange State)) (f g : Observation (∀ i, State i)) :
    slotDifferences changes (addObservation f g) =
      addObservation (slotDifferences changes f) (slotDifferences changes g) := by
  induction changes with
  | nil => rfl
  | cons change rest ih =>
    change slotDifference change (slotDifferences rest (addObservation f g)) =
      addObservation (slotDifference change (slotDifferences rest f)) (slotDifference change (slotDifferences rest g))
    rw [ih, slotDifference_add]

@[simp] theorem slotDifferences_zero (changes : List (SlotChange State)) :
    slotDifferences changes zeroObservation = zeroObservation := by
  induction changes with
  | nil => rfl
  | cons change rest ih =>
    change slotDifference change (slotDifferences rest zeroObservation) = _
    rw [ih, slotDifference_zero]

theorem slotDegree_annihilated {degree : Nat} {f : Observation (∀ i, State i)} (lowDegree : SlotDegree degree f)
    (changes : List (SlotChange State)) (distinct : (changes.map SlotChange.slot).Nodup)
    (large : degree < changes.length) : slotDifferences changes f = zeroObservation := by
  induction lowDegree with
  | zero => exact slotDifferences_zero changes
  | generator seed =>
    obtain ⟨slots, count, depends⟩ := seed
    apply slotDifferences_zero_of_absent depends
    apply Classical.byContradiction
    intro missing
    have sub : ∀ i ∈ changes.map SlotChange.slot, i ∈ slots := by
      intro i hi
      obtain ⟨change, present, rfl⟩ := List.mem_map.mp hi
      exact Classical.byContradiction fun absent => missing ⟨change, present, absent⟩
    have sizes := nodup_length_of_subset _ _ distinct sub
    simp only [List.length_map] at sizes
    omega
  | add _ _ left right => rw [slotDifferences_add, left, right]; rfl

theorem slotDifferences_append (first rest : List (SlotChange State)) (f : Observation (∀ i, State i)) :
    slotDifferences (first ++ rest) f = slotDifferences first (slotDifferences rest f) := by
  simp only [slotDifferences, List.foldr_append]

def booleanChange (slot : Index) : SlotChange (fun _ : Index => Bool) :=
  ⟨slot, false, true⟩

theorem slotDifference_all (slot : Index) (rest : List Index) (fresh : slot ∉ rest) :
    slotDifference (booleanChange slot) (fun states => (slot :: rest).all states) = fun states => rest.all states := by
  funext states
  have tail : rest.all (setSlot slot true states) = rest.all states := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro all i present
    · rw [← setSlot_other slot true states i (fun same => fresh (same ▸ present))]
      exact all i present
    · rw [setSlot_other slot true states i (fun same => fresh (same ▸ present))]
      exact all i present
  simp only [slotDifference, booleanChange, List.all_cons, setSlot_self, Bool.false_and, Bool.true_and,
    Bool.false_xor, tail]

theorem slotDifferences_all (slots : List Index) (distinct : slots.Nodup) :
    slotDifferences (slots.reverse.map booleanChange) (fun states => slots.all states) = fun _ => true := by
  induction slots with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, slotDifferences_append]
    change slotDifferences (rest.reverse.map booleanChange)
      (slotDifference (booleanChange slot) (fun states => (slot :: rest).all states)) = _
    rw [slotDifference_all slot rest (List.nodup_cons.mp distinct).1, ih (List.nodup_cons.mp distinct).2]

theorem slotDegree_all_lower (slots : List Index) (distinct : slots.Nodup) (degree : Nat)
    (lower : degree < slots.length) : ¬ SlotDegree degree (fun states : Index → Bool => slots.all states) := by
  intro lowDegree
  have reverseDistinct : slots.reverse.Nodup := by
    apply List.pairwise_reverse.mpr
    exact distinct.imp (fun different same => different same.symm)
  have nodup : ((slots.reverse.map booleanChange).map SlotChange.slot).Nodup := by
    simpa [List.map_map, Function.comp_def, booleanChange] using reverseDistinct
  have large : degree < (slots.reverse.map booleanChange).length := by simpa using lower
  have zero := slotDegree_annihilated lowDegree _ nodup large
  rw [slotDifferences_all slots distinct] at zero
  exact Bool.noConfusion (congrFun zero (fun _ => false))

end CVLab
