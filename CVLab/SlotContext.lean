import CVLab.ContextualBehavior

namespace CVLab

universe u v w x y

section

variable {Index : Type x} [DecidableEq Index]

abbrev OtherSlots (slot : Index) := {i : Index // i ≠ slot}

@[nospecialize] def insertSlot {Family : Index → Type u} (slot : Index) (value : Family slot)
    (others : ∀ i : OtherSlots slot, Family i.val) (i : Index) : Family i :=
  if same : i = slot then same.symm ▸ value else others ⟨i, same⟩

@[simp] theorem insertSlot_self {Family : Index → Type u} (slot : Index) (value : Family slot)
    (others : ∀ i : OtherSlots slot, Family i.val) : insertSlot slot value others slot = value := by
  simp [insertSlot]

@[simp] theorem insertSlot_other {Family : Index → Type u} (slot : Index) (value : Family slot)
    (others : ∀ i : OtherSlots slot, Family i.val) (i : OtherSlots slot) :
    insertSlot slot value others i.val = others i := by
  simp [insertSlot, i.property]

theorem insertSlot_restrict {Family : Index → Type u} (slot : Index) (values : ∀ i, Family i) :
    insertSlot slot (values slot) (fun i => values i.val) = values := by
  funext i
  by_cases same : i = slot
  · subst i
    exact insertSlot_self _ _ _
  · exact insertSlot_other _ _ _ ⟨i, same⟩

variable {Environment : Type y} {State : Index → Type u} {Input : Index → Type v} {Output : Index → Type w}
variable (machines : ∀ i, BoundaryMachine (State i) (Input i) (Output i))
variable (wiring : Environment → (∀ i, Output i) → (∀ i, Input i))

def slotContext (slot : Index) :
    BoundaryContext (∀ i : OtherSlots slot, State i.val) Environment (Input slot) (Output slot) where
  respond states command output :=
    let outputs := insertSlot slot output (fun i => (machines i.val).emit (states i))
    let inputs := wiring command outputs
    (inputs slot, fun i => (machines i.val).advance (inputs i.val) (states i))

def focusedFeedback (slot : Index) : BoundaryMachine (∀ i, State i) Environment (Output slot) where
  advance := (feedbackMachine machines wiring).advance
  emit states := (machines slot).emit (states slot)

omit [DecidableEq Index] in
theorem focusedFeedback_run (slot : Index) (states : ∀ i, State i) (commands : List Environment) :
    (focusedFeedback machines wiring slot).run states commands =
      (feedbackMachine machines wiring).run states commands := by
  induction commands generalizing states with
  | nil => rfl
  | cons command rest ih => exact ih ((feedbackMachine machines wiring).advance command states)

def slotContextEncoding (slot : Index) :
    (focusedFeedback machines wiring slot).Encoding ((slotContext machines wiring slot).plug (machines slot)) where
  encode states := (states slot, fun i => states i.val)
  emit_preserved _ := rfl
  advance_preserved command states := by
    simp only [BoundaryContext.plug, slotContext, focusedFeedback, feedbackMachine]
    rw [insertSlot_restrict slot (fun i => (machines i).emit (states i))]

theorem slotContext_run (slot : Index) (states : ∀ i, State i) (commands : List Environment) :
    ((slotContext machines wiring slot).plug (machines slot)).run (states slot, fun i => states i.val) commands =
      ((feedbackMachine machines wiring).run states commands slot,
        fun i : OtherSlots slot => (feedbackMachine machines wiring).run states commands i.val) := by
  simpa only [slotContextEncoding, focusedFeedback_run] using
    (slotContextEncoding machines wiring slot).run_preserved states commands

/-- With all other slots held fixed initially, checking the reference-induced input words is exact. -/
theorem feedback_replace_iff_replay (slot : Index) (a b : State slot)
    (others : ∀ i : OtherSlots slot, State i.val) :
    (feedbackMachine machines wiring).Equivalent (insertSlot slot a others) (insertSlot slot b others) ↔
      (slotContext machines wiring slot).PassesReplay (machines slot) (machines slot) a b others := by
  let context := slotContext machines wiring slot
  have runs (value : State slot) (commands : List Environment) :
      (context.plug (machines slot)).run (value, others) commands =
        ((feedbackMachine machines wiring).run (insertSlot slot value others) commands slot,
          fun i : OtherSlots slot =>
            (feedbackMachine machines wiring).run (insertSlot slot value others) commands i.val) := by
    simpa only [insertSlot_self, insertSlot_other] using
      slotContext_run machines wiring slot (insertSlot slot value others) commands
  apply Iff.trans ?_ (context.agrees_iff_replay (machines slot) (machines slot) a b others)
  constructor
  · intro same commands
    change (machines slot).emit ((context.plug (machines slot)).run (a, others) commands).1 =
      (machines slot).emit ((context.plug (machines slot)).run (b, others) commands).1
    rw [runs, runs]
    exact congrFun (same commands) slot
  · intro agrees commands
    have emits := agrees commands
    have envRun := context.environment_run_eq (machines slot) (machines slot) a b others agrees commands
    change (machines slot).emit ((context.plug (machines slot)).run (a, others) commands).1 =
      (machines slot).emit ((context.plug (machines slot)).run (b, others) commands).1 at emits
    rw [runs, runs] at emits envRun
    funext i
    by_cases same : i = slot
    · subst i
      exact emits
    · exact congrArg (machines i).emit (congrFun envRun ⟨i, same⟩)

end

end CVLab
