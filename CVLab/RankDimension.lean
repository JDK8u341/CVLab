import CVLab.Rank
import CVLab.InteractionExamples

namespace CVLab

open BoundaryMachine

private theorem xorMask_zero_input (rows : List Nat) : xorMask rows 0 = 0 := by
  induction rows with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem xorMask_add_input (rows : List Nat) (x y : Nat) :
    xorMask rows (x ^^^ y) = xorMask rows x ^^^ xorMask rows y := by
  induction rows generalizing x y with
  | nil => simp [xorMask]
  | cons row rows ih =>
    have divides : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := Nat.xor_div_two_pow (n := 1)
    simp only [xorMask, divides, ih, Nat.testBit_xor]
    cases x.testBit 0 <;> cases y.testBit 0 <;>
      simp [Bool.xor] <;>
      apply Nat.eq_of_testBit_eq <;> intro bit <;> simp only [Nat.testBit_xor] <;>
      cases row.testBit bit <;> cases (xorMask rows (x / 2)).testBit bit <;>
      cases (xorMask rows (y / 2)).testBit bit <;> decide

private theorem xorMask_picks (rows : List Nat) (row : Nat) (present : row ∈ rows) :
    ∃ mask : Nat, mask < 2 ^ rows.length ∧ xorMask rows mask = row := by
  induction rows with
  | nil => cases present
  | cons head rest ih =>
    rcases List.mem_cons.mp present with rfl | more
    · refine ⟨1, ?_, ?_⟩
      · rw [List.length_cons, Nat.pow_succ]
        have positive : 0 < 2 ^ rest.length := Nat.two_pow_pos _
        omega
      · change row ^^^ xorMask rest 0 = row
        rw [xorMask_zero_input, Nat.xor_zero]
    · obtain ⟨mask, fits, picked⟩ := ih more
      refine ⟨2 * mask, ?_, ?_⟩
      · rw [List.length_cons, Nat.pow_succ]
        omega
      · simp [xorMask, Nat.mul_mod_right, picked]

private theorem rowSpan_mask {n : Nat} {rows : List Nat} {f : Observation (Fin n)}
    (inSpan : rowSpan n rows f) :
    ∃ mask : Fin (2 ^ rows.length), f = rowObservation n (xorMask rows mask.val) := by
  induction inSpan with
  | zero =>
    refine ⟨⟨0, Nat.two_pow_pos _⟩, ?_⟩
    rw [xorMask_zero_input, rowObservation_zero]
  | generator seed =>
    obtain ⟨row, member, rfl⟩ := seed
    obtain ⟨mask, fits, eq⟩ := xorMask_picks rows row member
    exact ⟨⟨mask, fits⟩, congrArg (rowObservation n) eq.symm⟩
  | @add f g _ _ ihf ihg =>
    obtain ⟨a, rfl⟩ := ihf
    obtain ⟨b, rfl⟩ := ihg
    refine ⟨⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩, ?_⟩
    rw [xorMask_add_input, rowObservation_xor]

private theorem xorMask_zero_bit (rows : List Nat) (mask bit : Nat)
    (zero : ∀ row ∈ rows, row.testBit bit = false) : (xorMask rows mask).testBit bit = false := by
  induction rows generalizing mask with
  | nil => simp [xorMask]
  | cons head rest ih =>
    have tail := ih (mask / 2) (fun row listed => zero row (List.mem_cons_of_mem _ listed))
    cases low : mask.testBit 0
    · simpa only [xorMask, low, Bool.false_eq_true, if_false] using tail
    · rw [xorMask, if_pos low, Nat.testBit_xor, zero head (List.mem_cons_self ..), tail]
      rfl

private theorem triangular_mask_nonzero (n : Nat) (basis : List PivotRow) (mask : Nat)
    (checked : triangular n basis = true) (fits : mask < 2 ^ basis.length)
    (nonzero : mask ≠ 0) : ∃ s : Fin n, (xorMask (basis.map PivotRow.row) mask).testBit s.val = true := by
  induction basis generalizing mask with
  | nil => simp at fits; omega
  | cons p rest ih =>
    obtain ⟨⟨⟨pivotFits, pivotSet⟩, zeroTail⟩, tailProof⟩ :=
      (by simpa only [triangular, Bool.and_eq_true] using checked :
        ((decide (p.pivot < n) = true ∧ p.row.testBit p.pivot = true) ∧
          rest.all (fun q => !(q.row.testBit p.pivot)) = true) ∧ triangular n rest = true)
    cases low : mask.testBit 0
    · have smaller : mask / 2 < 2 ^ rest.length := by
        rw [List.length_cons, Nat.pow_succ] at fits
        exact (Nat.div_lt_iff_lt_mul (by decide)).mpr fits
      have even : mask % 2 ≠ 1 := by simpa only [Nat.testBit_zero, decide_eq_false_iff_not] using low
      have high : mask / 2 ≠ 0 := by omega
      obtain ⟨s, saw⟩ := ih (mask / 2) tailProof smaller high
      exact ⟨s, by simpa only [List.map_cons, xorMask, low, Bool.false_eq_true, if_false] using saw⟩
    · have gone : (xorMask (rest.map PivotRow.row) (mask / 2)).testBit p.pivot = false := by
        apply xorMask_zero_bit
        intro row present
        obtain ⟨q, listed, rfl⟩ := List.mem_map.mp present
        simpa only [Bool.not_eq_true'] using List.all_eq_true.mp zeroTail q listed
      refine ⟨⟨p.pivot, of_decide_eq_true pivotFits⟩, ?_⟩
      rw [List.map_cons, xorMask, if_pos low, Nat.testBit_xor, pivotSet, gone]
      rfl

private theorem triangular_mask_injective (n : Nat) (basis : List PivotRow)
    (checked : triangular n basis = true) (a b : Fin (2 ^ basis.length))
    (same : rowObservation n (xorMask (basis.map PivotRow.row) a.val) =
      rowObservation n (xorMask (basis.map PivotRow.row) b.val)) : a = b := by
  apply Fin.ext
  apply Classical.byContradiction
  intro unequal
  have nonzero : a.val ^^^ b.val ≠ 0 := by
    intro gone
    have eq := congrArg (· ^^^ b.val) gone
    change (a.val ^^^ b.val) ^^^ b.val = 0 ^^^ b.val at eq
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at eq
    exact unequal eq
  obtain ⟨state, separates⟩ := triangular_mask_nonzero n basis (a.val ^^^ b.val) checked
    (Nat.xor_lt_two_pow a.isLt b.isLt) nonzero
  have atState := congrFun same state
  change (xorMask (basis.map PivotRow.row) a.val).testBit state.val =
    (xorMask (basis.map PivotRow.row) b.val).testBit state.val at atState
  rw [xorMask_add_input, Nat.testBit_xor, atState, Bool.xor_self] at separates
  contradiction

/-- Independent rows require at least as many features for a linear readout of their span. -/
theorem rank_le_linear_features (n : Nat) (basis : List PivotRow) (features : List Nat)
    (checked : triangular n basis = true)
    (spans : ∀ row ∈ basis, rowSpan n features (rowObservation n row.row)) : basis.length ≤ features.length := by
  classical
  let codes : List (Observation (Fin n)) := (List.finRange (2 ^ basis.length)).map
    (fun mask => rowObservation n (xorMask (basis.map PivotRow.row) mask.val))
  let lifted : List (Observation (Fin n)) := (List.finRange (2 ^ features.length)).map
    (fun mask => rowObservation n (xorMask features mask.val))
  have distinct : codes.Nodup := List.pairwise_map.mpr ((finRange_distinct _).imp
    (fun different equal => different (triangular_mask_injective n basis checked _ _ equal)))
  have covered : ∀ row ∈ codes, row ∈ lifted := by
    intro row listed
    obtain ⟨mask, _, rfl⟩ := List.mem_map.mp listed
    have inSpan : rowSpan n features (rowObservation n (xorMask (basis.map PivotRow.row) mask.val)) := by
      apply rowSpan_trans ?_ (xorMask_mem n (basis.map PivotRow.row) mask.val)
      intro value present
      obtain ⟨p, found, rfl⟩ := List.mem_map.mp present
      exact spans p found
    obtain ⟨index, choice⟩ := rowSpan_mask inSpan
    exact List.mem_map.mpr ⟨index, mem_finRange index, choice.symm⟩
  have count := nodup_length_of_subset codes lifted distinct covered
  have powers : 2 ^ basis.length ≤ 2 ^ features.length := by
    simpa only [codes, lifted, List.length_map, List.length_finRange] using count
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp powers

end CVLab
