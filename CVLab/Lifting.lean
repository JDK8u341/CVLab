import Std

namespace CVLab

universe u v w

abbrev Observation (State : Type u) := State → Bool

def zeroObservation {State : Type u} : Observation State := fun _ => false

def addObservation {State : Type u} (f g : Observation State) : Observation State :=
  fun x => Bool.xor (f x) (g x)

def pullback {State : Type u} (transition : State → State) (f : Observation State) :
    Observation State := fun x => f (transition x)

/-- Linear combinations over GF(2) are finite sums of the generators. -/
inductive BoolSpan {State : Type u} (seed : Observation State → Prop) : Observation State → Prop
  | zero : BoolSpan seed zeroObservation
  | generator {f} : seed f → BoolSpan seed f
  | add {f g} : BoolSpan seed f → BoolSpan seed g → BoolSpan seed (addObservation f g)

def coordAt {State : Type u} (transition : State → State) (f : Observation State) :
    Nat → Observation State
  | 0 => f
  | time + 1 => pullback transition (coordAt transition f time)

def OrbitSpan {State : Type u} {Index : Type v} (transition : State → State)
    (coordinate : Index → Observation State) : Observation State → Prop :=
  BoolSpan (fun observation => ∃ i time, observation = coordAt transition (coordinate i) time)

theorem orbitSpan_coord {State : Type u} {Index : Type v} (transition : State → State)
    (coordinate : Index → Observation State) (i : Index) :
    OrbitSpan transition coordinate (coordinate i) :=
  .generator ⟨i, 0, rfl⟩

theorem orbitSpan_closed {State : Type u} {Index : Type v} {transition : State → State}
    {coordinate : Index → Observation State} {observation : Observation State}
    (member : OrbitSpan transition coordinate observation) :
    OrbitSpan transition coordinate (pullback transition observation) := by
  induction member with
  | zero => exact .zero
  | generator seed =>
    obtain ⟨i, time, rfl⟩ := seed
    exact .generator ⟨i, time + 1, rfl⟩
  | add _ _ left right => exact .add left right

theorem orbitSpan_least {State : Type u} {Index : Type v} {transition : State → State}
    {coordinate : Index → Observation State} {observation : Observation State}
    (candidate : Observation State → Prop)
    (hasZero : candidate zeroObservation)
    (hasCoord : ∀ i, candidate (coordinate i))
    (hasAdd : ∀ {f g}, candidate f → candidate g → candidate (addObservation f g))
    (closed : ∀ {f}, candidate f → candidate (pullback transition f))
    (member : OrbitSpan transition coordinate observation) : candidate observation := by
  induction member with
  | zero => exact hasZero
  | generator seed =>
    obtain ⟨i, time, rfl⟩ := seed
    induction time with
    | zero => exact hasCoord i
    | succ _ ih => exact closed ih
  | add _ _ left right => exact hasAdd left right

def HorizonSpan {State : Type u} {Index : Type v} (transition : State → State)
    (coordinate : Index → Observation State) (horizon : Nat) : Observation State → Prop :=
  BoolSpan (fun observation =>
    ∃ i time, time ≤ horizon ∧ observation = coordAt transition (coordinate i) time)

theorem horizonSpan_pull {State : Type u} {Index : Type v} {transition : State → State}
    {coordinate : Index → Observation State} {observation : Observation State} {horizon : Nat}
    (member : HorizonSpan transition coordinate horizon observation) :
    HorizonSpan transition coordinate (horizon + 1) (pullback transition observation) := by
  induction member with
  | zero => exact .zero
  | generator seed =>
    obtain ⟨i, time, bound, rfl⟩ := seed
    exact .generator ⟨i, time + 1, Nat.succ_le_succ bound, rfl⟩
  | add _ _ left right => exact .add left right

theorem horizonSpan_eq_of_plateau {State : Type u} {Index : Type v} {transition : State → State}
    {coordinate : Index → Observation State} {horizon : Nat}
    (plateau : ∀ {f}, HorizonSpan transition coordinate (horizon + 1) f →
      HorizonSpan transition coordinate horizon f) (f : Observation State) :
    HorizonSpan transition coordinate horizon f ↔ OrbitSpan transition coordinate f := by
  constructor
  · intro member
    induction member with
    | zero => exact .zero
    | generator seed =>
      obtain ⟨i, time, _, rfl⟩ := seed
      exact .generator ⟨i, time, rfl⟩
    | add _ _ left right => exact .add left right
  · apply orbitSpan_least (HorizonSpan transition coordinate horizon)
    · exact .zero
    · intro i
      exact .generator ⟨i, 0, Nat.zero_le _, rfl⟩
    · exact BoolSpan.add
    · intro g member
      exact plateau (horizonSpan_pull member)

def iterate {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterate f n x)

theorem lifted_return_iff {State : Type u} {Lift : Type w}
    (transition translation : State → State) (update translate : Lift → Lift)
    (encode : State → Lift) (decode : Lift → State)
    (readout : ∀ x, decode (encode x) = x)
    (intertwinesStep : ∀ x, encode (transition x) = update (encode x))
    (intertwinesShift : ∀ x, encode (translation x) = translate (encode x))
    (time : Nat) (x : State) :
    iterate update time (encode x) = translate (encode x) ↔
      iterate transition time x = translation x := by
  have induced (n : Nat) : encode (iterate transition n x) = iterate update n (encode x) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [iterate, intertwinesStep, ih]
  rw [← induced, ← intertwinesShift]
  constructor
  · intro eq
    simpa [readout] using congrArg decode eq
  · intro eq
    rw [eq]

end CVLab
