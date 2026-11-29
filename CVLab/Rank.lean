import CVLab.Lifting

namespace CVLab

structure PivotRow where
  pivot : Nat
  row : Nat
  witness : Nat

def rowObservation (states : Nat) (row : Nat) : Observation (Fin states) :=
  fun state => row.testBit state.val

def rowSpan (states : Nat) (rows : List Nat) : Observation (Fin states) → Prop :=
  BoolSpan (fun f => ∃ row ∈ rows, f = rowObservation states row)

@[simp] theorem rowObservation_zero (n : Nat) : rowObservation n 0 = zeroObservation := by
  funext state
  simp [rowObservation, zeroObservation]

theorem rowObservation_xor (n x y : Nat) :
    rowObservation n (x ^^^ y) = addObservation (rowObservation n x) (rowObservation n y) := by
  funext state
  exact Nat.testBit_xor x y state.val

theorem rowSpan_mono {n : Nat} {xs ys : List Nat} {f : Observation (Fin n)}
    (sub : ∀ x ∈ xs, x ∈ ys) (member : rowSpan n xs f) : rowSpan n ys f := by
  induction member with
  | zero => exact .zero
  | generator seed =>
    obtain ⟨x, hx, eq⟩ := seed
    exact .generator ⟨x, sub x hx, eq⟩
  | add _ _ left right => exact .add left right

theorem rowSpan_trans {n : Nat} {xs ys : List Nat} {f : Observation (Fin n)}
    (sub : ∀ x ∈ xs, rowSpan n ys (rowObservation n x)) (member : rowSpan n xs f) :
    rowSpan n ys f := by
  induction member with
  | zero => exact .zero
  | generator seed =>
    obtain ⟨x, hx, rfl⟩ := seed
    exact sub x hx
  | add _ _ left right => exact .add left right

private theorem xor_interchange : ∀ a b c d : Bool,
    Bool.xor (Bool.xor a b) (Bool.xor c d) = Bool.xor (Bool.xor a c) (Bool.xor b d) := by decide

theorem rowSpan_preserves_four_point {n : Nat} {rows : List Nat} {f : Observation (Fin n)}
    (a b c d : Fin n) (checks : ∀ row ∈ rows,
      Bool.xor (row.testBit a.val) (row.testBit b.val) =
        Bool.xor (row.testBit c.val) (row.testBit d.val)) (member : rowSpan n rows f) :
    Bool.xor (f a) (f b) = Bool.xor (f c) (f d) := by
  induction member with
  | zero => rfl
  | generator seed =>
    obtain ⟨row, present, rfl⟩ := seed
    exact checks row present
  | @add f g _ _ ihf ihg =>
    simp only [addObservation]
    rw [xor_interchange (f a), xor_interchange (f c), ihf, ihg]

def xorMask : List Nat → Nat → Nat
  | [], _ => 0
  | row :: rows, mask =>
    let rest := xorMask rows (mask / 2)
    if mask.testBit 0 then row ^^^ rest else rest

theorem xorMask_mem (states : Nat) (rows : List Nat) (mask : Nat) :
    rowSpan states rows (rowObservation states (xorMask rows mask)) := by
  induction rows generalizing mask with
  | nil =>
    rw [xorMask, rowObservation_zero]
    exact .zero
  | cons row rows ih =>
    have tail := rowSpan_mono (fun _ h => List.mem_cons_of_mem row h) (ih (mask / 2))
    simp only [xorMask]
    split
    · rw [rowObservation_xor]
      exact .add (.generator ⟨row, by simp, rfl⟩) tail
    · exact tail

def reduceRow : List PivotRow → Nat → Nat
  | [], row => row
  | p :: tail, row => reduceRow tail (if row.testBit p.pivot then row ^^^ p.row else row)

theorem reduceRow_zero_mem (states : Nat) (basis : List PivotRow) (row : Nat)
    (reduced : reduceRow basis row = 0) : rowSpan states (basis.map PivotRow.row) (rowObservation states row) := by
  induction basis generalizing row with
  | nil =>
    change row = 0 at reduced
    subst row
    rw [rowObservation_zero]
    exact .zero
  | cons p tail ih =>
    simp only [reduceRow] at reduced
    split at reduced
    · have residual := rowSpan_mono (fun _ h => List.mem_cons_of_mem p.row h) (ih _ reduced)
      have head : rowSpan states ((p :: tail).map PivotRow.row) (rowObservation states p.row) :=
        .generator ⟨p.row, by simp, rfl⟩
      have identity : p.row ^^^ (row ^^^ p.row) = row := by
        rw [← Nat.xor_assoc, Nat.xor_comm p.row row, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [← identity, rowObservation_xor]
      exact .add head residual
    · exact rowSpan_mono (fun _ h => List.mem_cons_of_mem p.row h) (ih _ reduced)

def xorFlags : List PivotRow → List Bool → Nat
  | p :: basis, use :: flags => (if use then p.row else 0) ^^^ xorFlags basis flags
  | _, _ => 0

theorem xorFlags_zero_bit (basis : List PivotRow) (flags : List Bool) (i : Nat)
    (allZero : ∀ p ∈ basis, p.row.testBit i = false) : (xorFlags basis flags).testBit i = false := by
  induction basis generalizing flags with
  | nil => simp [xorFlags]
  | cons p tail ih =>
    cases flags with
    | nil => simp [xorFlags]
    | cons flag flags =>
      rw [xorFlags, Nat.testBit_xor, ih flags (fun q h => allZero q (List.mem_cons_of_mem p h))]
      cases flag <;> simp [allZero p (by simp)]

def triangular (states : Nat) : List PivotRow → Bool
  | [] => true
  | p :: tail => decide (p.pivot < states) && p.row.testBit p.pivot &&
      tail.all (fun q => !(q.row.testBit p.pivot)) && triangular states tail

theorem triangular_independent (states : Nat) (basis : List PivotRow) (flags : List Bool)
    (check : triangular states basis = true) (lengths : flags.length = basis.length)
    (nonzero : true ∈ flags) : ∃ state : Fin states, (xorFlags basis flags).testBit state.val = true := by
  induction basis generalizing flags with
  | nil =>
    have empty : flags = [] := List.length_eq_zero_iff.mp lengths
    simp [empty] at nonzero
  | cons p tail ih =>
    cases flags with
    | nil => simp at nonzero
    | cons use flags =>
      have parts := check
      simp only [triangular, Bool.and_eq_true] at parts
      rcases parts with ⟨⟨⟨bound, pivot⟩, zero⟩, rest⟩
      cases use with
      | false =>
        have actual : true ∈ flags := by simpa using nonzero
        simpa [xorFlags] using ih flags rest (by simpa using lengths) actual
      | true =>
        refine ⟨⟨p.pivot, of_decide_eq_true bound⟩, ?_⟩
        have absent := xorFlags_zero_bit tail flags p.pivot (by simpa using List.all_eq_true.mp zero)
        simp [xorFlags, Nat.testBit_xor, absent, pivot]

def verifyBasis (states : Nat) (generators : List Nat) (basis : List PivotRow) : Bool :=
  triangular states basis &&
    basis.all (fun p => xorMask generators p.witness == p.row) &&
    generators.all (fun row => reduceRow basis row == 0)

theorem verifyBasis_span {n : Nat} {generators : List Nat} {basis : List PivotRow}
    (checked : verifyBasis n generators basis = true) (f : Observation (Fin n)) :
    rowSpan n generators f ↔ rowSpan n (basis.map PivotRow.row) f := by
  simp only [verifyBasis, Bool.and_eq_true] at checked
  constructor
  · intro member
    apply rowSpan_trans ?_ member
    intro row input
    exact reduceRow_zero_mem n basis row (beq_iff_eq.mp (List.all_eq_true.mp checked.2 row input))
  · intro member
    apply rowSpan_trans ?_ member
    intro row input
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp input
    have reconstructed := beq_iff_eq.mp (List.all_eq_true.mp checked.1.2 p hp)
    rw [← reconstructed]
    exact xorMask_mem n generators p.witness

theorem verifyBasis_independent {n : Nat} {generators : List Nat} {basis : List PivotRow}
    (checked : verifyBasis n generators basis = true) (flags : List Bool)
    (lengths : flags.length = basis.length) (nonzero : true ∈ flags) :
    rowObservation n (xorFlags basis flags) ≠ zeroObservation := by
  simp only [verifyBasis, Bool.and_eq_true] at checked
  obtain ⟨state, separates⟩ := triangular_independent n basis flags checked.1.1 lengths nonzero
  intro equality
  have value := congrFun equality state
  change (xorFlags basis flags).testBit state.val = false at value
  simp [value] at separates

end CVLab
