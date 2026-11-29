import CVLab.ControlledLifting
import CVLab.FiniteBoard

namespace CVLab

structure WordTables where
  seeds : Array Nat
  transitions : Array (Array Nat)

def transitionTable {Input Output : Type} (machine : BoundaryMachine (Fin n) Input Output)
    (input : Input) : Array Nat :=
  ((List.finRange n).map fun state => (machine.advance input state).val).toArray

def pullRow (n : Nat) (transition : Array Nat) (row : Nat) : Nat :=
  packBits (fun state => row.testBit transition[state]!) 0 n

theorem pullRow_correct {Input Output : Type} (machine : BoundaryMachine (Fin n) Input Output)
    (input : Input) (row : Nat) :
    rowObservation n (pullRow n (transitionTable machine input) row) =
      pullback (machine.advance input) (rowObservation n row) := by
  funext state
  simp only [rowObservation, pullback, pullRow, testBit_packBits, Nat.zero_le, Nat.zero_add,
    true_and, if_pos state.isLt, transitionTable]
  have index : ((List.finRange n).map fun state => (machine.advance input state).val).toArray[state.val]! =
      (machine.advance input state).val := by
    let values := (List.finRange n).map fun state => (machine.advance input state).val
    have inBounds : state.val < values.length := by
      simpa only [values, List.length_map, List.length_finRange] using state.isLt
    change values.toArray[state.val]! = _
    rw [List.getElem!_toArray, getElem!_pos values state.val inBounds]
    simp only [values, List.getElem_map, List.getElem_finRange]
    exact congrArg (fun s : Fin n => (machine.advance input s).val) (Fin.ext rfl)
  rw [index]

def WordTables.Matches (table : WordTables) (machine : BoundaryMachine (Fin n) (Fin k) Output)
    (coordinate : Fin q → Output → Bool) : Prop :=
  (∀ index, table.seeds[index.val]! = tabulate (machine.wordObservation coordinate index [])) ∧
  (∀ input, table.transitions[input.val]! = transitionTable machine input)

def WordTables.wordRow (table : WordTables) (n : Nat) (index : Fin q) (commands : List (Fin k)) : Nat :=
  commands.foldr (fun input row => pullRow n table.transitions[input.val]! row) table.seeds[index.val]!

theorem WordTables.wordRow_correct {table : WordTables} {machine : BoundaryMachine (Fin n) (Fin k) Output}
    {coordinate : Fin q → Output → Bool} (checked : table.Matches machine coordinate)
    (index : Fin q) (commands : List (Fin k)) :
    rowObservation n (table.wordRow n index commands) = machine.wordObservation coordinate index commands := by
  induction commands with
  | nil =>
    change rowObservation n table.seeds[index.val]! = _
    rw [checked.1 index, tabulate_observation]
  | cons input rest ih =>
    change rowObservation n (pullRow n table.transitions[input.val]! (table.wordRow n index rest)) = _
    rw [checked.2 input, pullRow_correct, ih]
    rfl

def verifyWordClosure (n k q : Nat) (table : WordTables) (basis : List PivotRow) : Bool :=
  (List.finRange q).all (fun index => reduceRow basis table.seeds[index.val]! == 0) &&
    (List.finRange k).all (fun input =>
      basis.all (fun pivot => reduceRow basis (pullRow n table.transitions[input.val]! pivot.row) == 0))

structure ControlledObservationBasis (machine : BoundaryMachine (Fin n) (Fin k) Output)
    (coordinate : Fin q → Output → Bool) (basis : List PivotRow) (dimension : Nat) : Prop where
  size : basis.length = dimension
  spans : ∀ observation, machine.WordSpan coordinate observation ↔ rowSpan n (basis.map PivotRow.row) observation
  independent : ∀ flags, flags.length = basis.length → true ∈ flags →
    rowObservation n (xorFlags basis flags) ≠ zeroObservation

theorem controlled_basis_of_verified {table : WordTables} {machine : BoundaryMachine (Fin n) (Fin k) Output}
    {coordinate : Fin q → Output → Bool} {basis : List PivotRow} {dimension : Nat}
    {words : List (Fin q × List (Fin k))} {generators : List Nat}
    (checked : table.Matches machine coordinate)
    (rows : words.map (fun entry => table.wordRow n entry.1 entry.2) = generators)
    (rank : basis.length = dimension)
    (verified : verifyBasis n generators basis = true)
    (closure : verifyWordClosure n k q table basis = true) :
    ControlledObservationBasis machine coordinate basis dimension := by
  refine ⟨rank, ?_, verifyBasis_independent verified⟩
  intro observation
  rw [verifyWordClosure, Bool.and_eq_true] at closure
  constructor
  · apply machine.wordSpan_least coordinate (rowSpan n (basis.map PivotRow.row)) .zero ?_ BoolSpan.add ?_
    · intro index
      rw [← WordTables.wordRow_correct checked index []]
      exact reduceRow_zero_mem n basis _ (beq_iff_eq.mp (List.all_eq_true.mp closure.1 index (mem_finRange index)))
    · intro input f member
      induction member with
      | zero => exact .zero
      | generator seed =>
        obtain ⟨row, present, rfl⟩ := seed
        obtain ⟨pivot, pivotMem, rfl⟩ := List.mem_map.mp present
        rw [← pullRow_correct, ← checked.2 input]
        exact reduceRow_zero_mem n basis _ (beq_iff_eq.mp
          (List.all_eq_true.mp (List.all_eq_true.mp closure.2 input (mem_finRange input)) pivot pivotMem))
      | add _ _ left right => exact .add left right
  · intro member
    have witnessed := (verifyBasis_span verified observation).mpr member
    clear member
    induction witnessed with
    | zero => exact .zero
    | generator seed =>
      obtain ⟨row, present, rfl⟩ := seed
      rw [← rows] at present
      obtain ⟨⟨index, commands⟩, _, rfl⟩ := List.mem_map.mp present
      exact .generator ⟨index, commands, WordTables.wordRow_correct checked index commands⟩
    | add _ _ left right => exact .add left right

end CVLab
