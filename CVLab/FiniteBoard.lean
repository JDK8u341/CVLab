import CVLab.Dynamics
import CVLab.Rank

namespace CVLab

def packBits (value : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | length + 1 => (if value (start + length) then 2 ^ (start + length) else 0) |||
      packBits value start length

theorem testBit_packBits (value : Nat → Bool) (start length i : Nat) :
    (packBits value start length).testBit i =
      if start ≤ i ∧ i < start + length then value i else false := by
  induction length with
  | zero =>
    have outside : ¬ (start ≤ i ∧ i < start + 0) := by omega
    rw [if_neg outside]
    simp [packBits]
  | succ length ih =>
    rw [packBits, Nat.testBit_or, ih]
    by_cases last : start + length = i
    · have below : ¬ (start ≤ i ∧ i < start + length) := by omega
      have inside : start ≤ i ∧ i < start + (length + 1) := by omega
      rw [if_neg below, if_pos inside, ← last]
      cases h : value (start + length) <;> simp [h, Nat.testBit_two_pow]
    · have ownBit : (if value (start + length) then 2 ^ (start + length) else 0).testBit i = false := by
        cases h : value (start + length) <;> simp [h, Nat.testBit_two_pow, last]
      rw [ownBit, Bool.false_or]
      have inside : (start ≤ i ∧ i < start + length) ↔ (start ≤ i ∧ i < start + (length + 1)) := by omega
      by_cases here : start ≤ i ∧ i < start + length
      · rw [if_pos here, if_pos (inside.mp here)]
      · rw [if_neg here, if_neg (here ∘ inside.mpr)]

theorem packBits_bound (value : Nat → Bool) (length : Nat) :
    packBits value 0 length < 2 ^ length := by
  apply Nat.lt_pow_two_of_testBit
  intro i outside
  simp [testBit_packBits, Nat.not_lt.mpr outside]

abbrev BoardState := Fin 512

def boardCoord (i : Nat) : Point := (i % 3, i / 3)

def boardIndex (p : Point) : Nat := p.1.toNat + 3 * p.2.toNat

def boardConfig (wrap : Bool) (state : BoardState) : Config := fun p =>
  if wrap then state.val.testBit (boardIndex (p.1 % 3, p.2 % 3))
  else if 0 ≤ p.1 ∧ p.1 < 3 ∧ 0 ≤ p.2 ∧ p.2 < 3 then state.val.testBit (boardIndex p)
  else false

def boardStep (rule : Rule) (wrap : Bool) (state : BoardState) : BoardState :=
  ⟨packBits (fun i => step rule (boardConfig wrap state) (boardCoord i)) 0 9,
    packBits_bound _ 9⟩

def boardObservation (cell : Fin 9) : Observation BoardState :=
  fun state => state.val.testBit cell.val

theorem boardStep_cell (rule : Rule) (wrap : Bool) (state : BoardState) (cell : Fin 9) :
    boardObservation cell (boardStep rule wrap state) = step rule (boardConfig wrap state) (boardCoord cell.val) := by
  simp [boardObservation, boardStep, testBit_packBits, cell.isLt]

def tabulate (value : Observation (Fin n)) : Nat :=
  packBits (fun i => if h : i < n then value ⟨i, h⟩ else false) 0 n

theorem tabulate_observation (value : Observation (Fin n)) : rowObservation n (tabulate value) = value := by
  funext state
  simp [rowObservation, tabulate, testBit_packBits, state.isLt]

def horizonLevel (transition : BoardState → BoardState) (time : Nat) : List Nat :=
  (List.finRange 9).map fun i => tabulate (coordAt transition (boardObservation i) time)

def horizonRows (transition : BoardState → BoardState) (horizon : Nat) : List Nat :=
  (List.range (horizon + 1)).flatMap (horizonLevel transition)

theorem horizonRows_zero (transition : BoardState → BoardState) :
    horizonRows transition 0 = horizonLevel transition 0 := by
  simp [horizonRows, List.range_succ]

theorem horizonRows_succ (transition : BoardState → BoardState) (horizon : Nat) :
    horizonRows transition (horizon + 1) = horizonRows transition horizon ++ horizonLevel transition (horizon + 1) := by
  unfold horizonRows
  rw [List.range_succ, List.flatMap_append]
  simp

theorem horizonRows_length (transition : BoardState → BoardState) (horizon : Nat) :
    (horizonRows transition horizon).length = 9 * (horizon + 1) := by
  induction horizon with
  | zero => simp [horizonRows_zero, horizonLevel]
  | succ t ih => simp [horizonRows_succ, horizonLevel, ih, Nat.mul_succ]

theorem horizonRows_take (transition : BoardState → BoardState) (horizon : Nat) :
    (horizonRows transition (horizon + 1)).take (9 * (horizon + 1)) = horizonRows transition horizon := by
  rw [horizonRows_succ, ← horizonRows_length transition horizon]
  exact List.take_left

theorem mem_finRange (i : Fin n) : i ∈ List.finRange n := by
  have bound : i.val < (List.finRange n).length := by simp
  have index : (List.finRange n)[i.val] = i := by
    rw [List.getElem_finRange]
    exact Fin.ext rfl
  rw [← index]
  exact List.getElem_mem bound

theorem horizonRows_eq (transition : BoardState → BoardState) (horizon : Nat)
    (f : Observation BoardState) :
    rowSpan 512 (horizonRows transition horizon) f ↔ HorizonSpan transition boardObservation horizon f := by
  have generators (g : Observation BoardState) :
      (∃ row ∈ horizonRows transition horizon, g = rowObservation 512 row) ↔
        (∃ i t, t ≤ horizon ∧ g = coordAt transition (boardObservation i) t) := by
    simp only [horizonRows, horizonLevel, List.mem_flatMap, List.mem_range, List.mem_map, mem_finRange,
      true_and, Nat.lt_succ_iff]
    constructor
    · rintro ⟨row, ⟨time, bound, cell, rfl⟩, eq⟩
      rw [tabulate_observation] at eq
      exact ⟨cell, time, bound, eq⟩
    · rintro ⟨cell, time, bound, rfl⟩
      exact ⟨_, ⟨time, bound, cell, rfl⟩, (tabulate_observation _).symm⟩
  constructor
  · intro member
    induction member with
    | zero => exact .zero
    | generator seed => exact .generator ((generators _).mp seed)
    | add _ _ left right => exact .add left right
  · intro member
    induction member with
    | zero => exact .zero
    | generator seed => exact .generator ((generators _).mpr seed)
    | add _ _ left right => exact .add left right

structure BoardOrbitBasis (transition : BoardState → BoardState) (basis : List PivotRow) (size : Nat) : Prop where
  length : basis.length = size
  spans : ∀ f, rowSpan 512 (basis.map PivotRow.row) f ↔ OrbitSpan transition boardObservation f
  independent : ∀ flags, flags.length = size → true ∈ flags →
    rowObservation 512 (xorFlags basis flags) ≠ zeroObservation

theorem boardOrbitBasis_of_verified {transition : BoardState → BoardState} {horizon size : Nat}
    {basis : List PivotRow} (length : basis.length = size)
    (early : verifyBasis 512 (horizonRows transition horizon) basis = true)
    (late : verifyBasis 512 (horizonRows transition (horizon + 1)) basis = true) :
    BoardOrbitBasis transition basis size := by
  have plateau {f : Observation BoardState} :
      HorizonSpan transition boardObservation (horizon + 1) f → HorizonSpan transition boardObservation horizon f :=
    (horizonRows_eq transition horizon f).mp ∘ (verifyBasis_span early f).mpr ∘
      (verifyBasis_span late f).mp ∘ (horizonRows_eq transition (horizon + 1) f).mpr
  refine ⟨length, ?_, ?_⟩
  · intro f
    exact (verifyBasis_span early f).symm.trans ((horizonRows_eq transition horizon f).trans
      (horizonSpan_eq_of_plateau plateau f))
  · intro flags sizeOfFlags nonzero
    exact verifyBasis_independent early flags (sizeOfFlags.trans length.symm) nonzero

end CVLab
