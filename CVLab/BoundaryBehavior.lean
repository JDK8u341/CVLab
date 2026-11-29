import Std

namespace CVLab

universe u v w x y

/-- A synchronous region that emits a signal from its current state and then reads external input. -/
structure BoundaryMachine (State : Type u) (Input : Type v) (Output : Type w) where
  advance : Input → State → State
  emit : State → Output

namespace BoundaryMachine

variable {State : Type u} {Input : Type v} {Output : Type w}
variable (machine : BoundaryMachine State Input Output)

def run (initial : State) : List Input → State
  | [] => initial
  | input :: rest => run (machine.advance input initial) rest

def Equivalent (a b : State) : Prop :=
  ∀ commands, machine.emit (machine.run a commands) = machine.emit (machine.run b commands)

theorem Equivalent.now {machine : BoundaryMachine State Input Output} {a b : State}
    (same : machine.Equivalent a b) : machine.emit a = machine.emit b := same []

theorem Equivalent.after {machine : BoundaryMachine State Input Output} {a b : State}
    (same : machine.Equivalent a b) (input : Input) :
    machine.Equivalent (machine.advance input a) (machine.advance input b) := fun rest => same (input :: rest)

def probe (commands : List Input) (state : State) : List Output :=
  machine.emit state :: commands.map fun input => machine.emit (machine.advance input state)

theorem Equivalent.probe_eq {machine : BoundaryMachine State Input Output} {a b : State}
    (same : machine.Equivalent a b) (commands : List Input) : machine.probe commands a = machine.probe commands b := by
  unfold probe
  rw [same.now]
  apply congrArg (machine.emit b :: ·)
  induction commands with
  | nil => rfl
  | cons input rest ih => simp only [List.map_cons, (same.after input).now, ih]

theorem equivalent_of_invariant (related : State → State → Prop)
    (emits : ∀ a b, related a b → machine.emit a = machine.emit b)
    (preserves : ∀ input a b, related a b → related (machine.advance input a) (machine.advance input b))
    {a b : State} (same : related a b) : machine.Equivalent a b := by
  intro commands
  induction commands generalizing a b with
  | nil => exact emits a b same
  | cons input rest ih => exact ih (preserves input a b same)

def behaviorSetoid : Setoid State where
  r := machine.Equivalent
  iseqv := ⟨fun _ _ => rfl, fun equal time => (equal time).symm,
    fun left right commands => (left commands).trans (right commands)⟩

def Behavior := Quotient machine.behaviorSetoid

def project (state : State) : machine.Behavior := Quotient.mk _ state

def quotientMachine : BoundaryMachine machine.Behavior Input Output where
  advance := fun input => Quotient.lift (fun state => machine.project (machine.advance input state))
    (fun _ _ same => Quotient.sound (Equivalent.after (machine := machine) same input))
  emit := Quotient.lift machine.emit (fun _ _ same => Equivalent.now (machine := machine) same)

theorem project_eq_iff (a b : State) : machine.project a = machine.project b ↔ machine.Equivalent a b :=
  ⟨@Quotient.exact _ machine.behaviorSetoid a b, @Quotient.sound _ machine.behaviorSetoid a b⟩

structure Encoding {Summary : Type x} (other : BoundaryMachine Summary Input Output) where
  encode : State → Summary
  emit_preserved : ∀ state, other.emit (encode state) = machine.emit state
  advance_preserved : ∀ input state, other.advance input (encode state) = encode (machine.advance input state)

/-- A deterministic exact encoding can equate only states in the same behavioral class. -/
theorem Encoding.equal_implies {machine : BoundaryMachine State Input Output}
    {Summary : Type x} {other : BoundaryMachine Summary Input Output} (encode : machine.Encoding other)
    {a b : State} (same : encode.encode a = encode.encode b) : machine.Equivalent a b := by
  apply machine.equivalent_of_invariant (fun a b => encode.encode a = encode.encode b) ?_ ?_ same
  · intro a b enc
    rw [← encode.emit_preserved a, ← encode.emit_preserved b, enc]
  · intro i a b enc
    rw [← encode.advance_preserved i a, ← encode.advance_preserved i b, enc]

def quotientEncoding : machine.Encoding machine.quotientMachine where
  encode := machine.project
  emit_preserved _ := rfl
  advance_preserved _ _ := rfl

def SameUpTo : Nat → State → State → Prop
  | 0, a, b => machine.emit a = machine.emit b
  | n + 1, a, b => machine.emit a = machine.emit b ∧
      ∀ input, SameUpTo n (machine.advance input a) (machine.advance input b)

theorem sameUpTo_iff_words (n : Nat) (a b : State) : machine.SameUpTo n a b ↔
    ∀ commands, commands.length ≤ n → machine.emit (machine.run a commands) = machine.emit (machine.run b commands) := by
  induction n generalizing a b with
  | zero =>
    constructor
    · intro eq commands length
      have empty : commands = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero length)
      simpa only [empty, run] using eq
    · intro checks
      exact checks [] (by simp)
  | succ n ih =>
    constructor
    · rintro ⟨current, later⟩ commands length
      cases commands with
      | nil => exact current
      | cons input rest =>
        have shorter : rest.length ≤ n := Nat.le_of_succ_le_succ length
        exact (ih _ _).mp (later input) rest shorter
    · intro checks
      refine ⟨checks [] (by simp), fun input => (ih _ _).mpr ?_⟩
      intro rest length
      exact checks (input :: rest) (Nat.succ_le_succ length)

theorem sameUpTo_stabilizes (n : Nat)
    (stable : ∀ a b, machine.SameUpTo n a b → machine.SameUpTo (n + 1) a b) (a b : State) :
    machine.SameUpTo n a b ↔ machine.Equivalent a b := by
  constructor
  · apply machine.equivalent_of_invariant (machine.SameUpTo n)
    · exact fun a b same => (stable a b same).1
    · exact fun input a b same => (stable a b same).2 input
  · intro equal
    exact (machine.sameUpTo_iff_words n a b).mpr (fun commands _ => equal commands)

end BoundaryMachine

section Feedback

variable {Index : Type x} {Environment : Type y}
variable {State : Index → Type u} {Input : Index → Type v} {Output : Index → Type w}

def feedbackMachine (machines : ∀ i, BoundaryMachine (State i) (Input i) (Output i))
    (wiring : Environment → (∀ i, Output i) → (∀ i, Input i)) :
    BoundaryMachine (∀ i, State i) Environment (∀ i, Output i) where
  emit states := fun i => (machines i).emit (states i)
  advance environment states :=
    let outputs := fun i => (machines i).emit (states i)
    fun i => (machines i).advance (wiring environment outputs i) (states i)

theorem feedback_preserves_behavior (machines : ∀ i, BoundaryMachine (State i) (Input i) (Output i))
    (wiring : Environment → (∀ i, Output i) → (∀ i, Input i)) {a b : ∀ i, State i}
    (same : ∀ i, (machines i).Equivalent (a i) (b i)) :
    (feedbackMachine machines wiring).Equivalent a b := by
  apply (feedbackMachine machines wiring).equivalent_of_invariant
    (fun a b => ∀ i, (machines i).Equivalent (a i) (b i)) ?_ ?_ same
  · intro a b same
    funext i
    exact (same i).now
  · intro environment a b same i
    have emits : (fun i => (machines i).emit (a i)) = (fun i => (machines i).emit (b i)) := by
      funext i
      exact (same i).now
    change (machines i).Equivalent
      ((machines i).advance (wiring environment (fun j => (machines j).emit (a j)) i) (a i))
      ((machines i).advance (wiring environment (fun j => (machines j).emit (b j)) i) (b i))
    rw [emits]
    exact (same i).after _

def feedbackQuotientEncoding (machines : ∀ i, BoundaryMachine (State i) (Input i) (Output i))
    (wiring : Environment → (∀ i, Output i) → (∀ i, Input i)) :
    (feedbackMachine machines wiring).Encoding (feedbackMachine (fun i => (machines i).quotientMachine) wiring) where
  encode states := fun i => (machines i).project (states i)
  emit_preserved _ := rfl
  advance_preserved _ _ := rfl

end Feedback

end CVLab
