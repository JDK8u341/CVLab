import CVLab.IndependentHistory
import CVLab.ControlledLifting

namespace CVLab

open BoundaryMachine

variable {Index : Type} {State Input Output Coordinate : Index → Type}
variable (machines : ∀ i, BoundaryMachine (State i) (Input i) (Output i))
variable (coordinate : ∀ i, Coordinate i → Output i → Bool)

def independentCoordinate (key : Sigma Coordinate) (output : ∀ i, Output i) : Bool :=
  coordinate key.1 key.2 (output key.1)

theorem independent_run_at (states : ∀ i, State i) (commands : List (∀ i, Input i)) (i : Index) :
    (independentMachine machines).run states commands i = (machines i).run (states i) (commands.map (· i)) := by
  induction commands generalizing states with
  | nil => rfl
  | cons command rest ih => exact ih ((independentMachine machines).advance command states)

private theorem independent_word_observation (key : Sigma Coordinate) (commands : List (∀ i, Input i)) :
    (independentMachine machines).wordObservation (independentCoordinate coordinate) key commands =
      ((machines key.1).wordObservation (coordinate key.1) key.2 (commands.map (· key.1))) ∘ (· key.1) := by
  funext states
  exact congrArg (fun s => coordinate key.1 key.2 ((machines key.1).emit s)) (independent_run_at machines states commands key.1)

variable [DecidableEq Index]

private def singleComponent {Component : Index → Type} (i : Index) (value : Component i)
    (background : ∀ j, Component j) (j : Index) : Component j :=
  if eq : j = i then eq.symm ▸ value else background j

private theorem embed_wordSpan (defaults : ∀ i, Input i) (i : Index) {observation : Observation (State i)}
    (member : (machines i).WordSpan (coordinate i) observation) :
    (independentMachine machines).WordSpan (independentCoordinate coordinate) (observation ∘ (· i)) := by
  induction member with
  | zero => exact .zero
  | generator seed =>
    obtain ⟨bit, commands, rfl⟩ := seed
    let tiled := commands.map fun value => singleComponent i value defaults
    have column : tiled.map (· i) = commands := by simp [tiled, singleComponent, List.map_map, Function.comp_def]
    exact .generator ⟨⟨i, bit⟩, tiled, by rw [independent_word_observation, column]⟩
  | add _ _ left right => exact .add left right

def componentSum (indices : List Index) (pieces : ∀ i, Observation (State i)) : Observation (∀ i, State i) :=
  fun states => indices.foldr (fun i total => Bool.xor (pieces i (states i)) total) false

omit [DecidableEq Index] in
private theorem componentSum_add (indices : List Index) (left right : ∀ i, Observation (State i)) :
    componentSum indices (fun i => addObservation (left i) (right i)) =
      addObservation (componentSum indices left) (componentSum indices right) := by
  have combine : ∀ a b x y : Bool, Bool.xor (Bool.xor a b) (Bool.xor x y) = Bool.xor (Bool.xor a x) (Bool.xor b y) := by decide
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    funext states
    change Bool.xor (Bool.xor (left i (states i)) (right i (states i)))
        (componentSum rest (fun j => addObservation (left j) (right j)) states) =
      Bool.xor (Bool.xor (left i (states i)) (componentSum rest left states))
        (Bool.xor (right i (states i)) (componentSum rest right states))
    rw [ih]
    exact combine _ _ _ _

omit [DecidableEq Index] in
private theorem componentSum_zero (indices : List Index) :
    componentSum indices (fun i => (zeroObservation : Observation (State i))) = zeroObservation := by
  funext states
  induction indices with
  | nil => rfl
  | cons i rest ih => simpa [componentSum, zeroObservation] using ih

private theorem fold_unique {values : Index → Bool} (indices : List Index) (distinct : indices.Nodup)
    (i : Index) (atMostOne : ∀ j ∈ indices, j ≠ i → values j = false) :
    indices.foldr (fun j total => Bool.xor (values j) total) false =
      if i ∈ indices then values i else false := by
  induction indices with
  | nil => simp
  | cons j rest ih =>
    have unique := List.nodup_cons.mp distinct
    have smaller := ih unique.2 (fun k present => atMostOne k (List.mem_cons_of_mem j present))
    by_cases equal : j = i
    · subst j
      simp [smaller, unique.1]
    · have zero := atMostOne j (by simp) equal
      simp [smaller, zero, Ne.symm equal]

/-- The controlled observation space of the independent product is the sum of the component spaces. -/
theorem independent_wordSpan_iff (defaults : ∀ i, Input i) (indices : List Index)
    (distinct : indices.Nodup) (exhaustive : ∀ i, i ∈ indices) (f : Observation (∀ i, State i)) :
    (independentMachine machines).WordSpan (independentCoordinate coordinate) f ↔
      ∃ pieces : ∀ i, Observation (State i),
        (∀ i, (machines i).WordSpan (coordinate i) (pieces i)) ∧ f = componentSum indices pieces := by
  constructor
  · intro member
    induction member with
    | zero => exact ⟨fun _ => zeroObservation, fun _ => .zero, (componentSum_zero indices).symm⟩
    | generator seed =>
      obtain ⟨⟨i, bit⟩, commands, rfl⟩ := seed
      let obs := (machines i).wordObservation (coordinate i) bit (commands.map (· i))
      let pieces := singleComponent i obs (fun _ => zeroObservation)
      refine ⟨pieces, fun j => ?_, ?_⟩
      · by_cases equal : j = i
        · subst j
          exact .generator ⟨bit, commands.map (· i), by simp [pieces, singleComponent, obs]⟩
        · simpa [pieces, singleComponent, equal] using
            (BoolSpan.zero : (machines j).WordSpan (coordinate j) zeroObservation)
      · rw [independent_word_observation]
        funext states
        symm
        unfold componentSum
        rw [fold_unique indices distinct i (fun j _ unequal => by simp [pieces, singleComponent, unequal, zeroObservation]),
          if_pos (exhaustive i)]
        simp [pieces, singleComponent, obs]
    | add _ _ left right =>
      obtain ⟨a, ina, rfl⟩ := left
      obtain ⟨b, inb, rfl⟩ := right
      exact ⟨fun i => addObservation (a i) (b i), fun i => .add (ina i) (inb i), (componentSum_add indices a b).symm⟩
  · rintro ⟨pieces, known, rfl⟩
    clear distinct exhaustive
    induction indices with
    | nil => exact .zero
    | cons i rest ih => exact .add (embed_wordSpan machines coordinate defaults i (known i)) ih

/-- Evaluation with just one component varied recovers its summand when all parts vanish at the anchor. -/
theorem componentSum_injective (indices : List Index) (distinct : indices.Nodup)
    (exhaustive : ∀ i, i ∈ indices) (anchor : ∀ i, State i)
    (a b : ∀ i, Observation (State i)) (vanishA : ∀ i, a i (anchor i) = false)
    (vanishB : ∀ i, b i (anchor i) = false) (same : componentSum indices a = componentSum indices b) : a = b := by
  funext i value
  let states := singleComponent i value anchor
  have evaluates (parts : ∀ i, Observation (State i)) (vanishes : ∀ i, parts i (anchor i) = false) :
      componentSum indices parts states = parts i value := by
    unfold componentSum
    rw [fold_unique indices distinct i (fun j _ unequal => by simpa [states, singleComponent, unequal] using vanishes j),
      if_pos (exhaustive i)]
    simp [states, singleComponent]
  have atState := congrFun same states
  rw [evaluates a vanishA, evaluates b vanishB] at atState
  exact atState

omit [DecidableEq Index] in
theorem wordSpan_vanishes_on_fixed {i : Index} (anchor : State i)
    (fixed : ∀ command, (machines i).advance command anchor = anchor)
    (zero : ∀ bit, coordinate i bit ((machines i).emit anchor) = false)
    {f : Observation (State i)} (member : (machines i).WordSpan (coordinate i) f) : f anchor = false := by
  have runFixed (commands : List (Input i)) : (machines i).run anchor commands = anchor := by
    induction commands with
    | nil => rfl
    | cons command rest ih => rw [run, fixed, ih]
  induction member with
  | zero => rfl
  | generator seed =>
    obtain ⟨bit, commands, rfl⟩ := seed
    simp [wordObservation, runFixed, zero]
  | add _ _ left right => simp [addObservation, left, right]

end CVLab
