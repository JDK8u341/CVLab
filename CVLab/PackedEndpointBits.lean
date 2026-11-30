import CVLab.PackedEndpoint

namespace CVLab

open BoundaryMachine

/-- Lay out one fixed-width block per public letter, so merging columns is a bitwise union. -/
@[nospecialize] def packPortColumn (width : Nat) (column : PortColumn) : Nat :=
  column.foldr (fun (label, mask) accum => ((mask % 2 ^ width) <<< (width * label.val)) ||| accum) 0

private theorem bit_of_block (width : Nat) (label other : Fin 128) (mask bit : Nat) (inside : bit < width) :
    ((mask % 2 ^ width) <<< (width * other.val)).testBit (width * label.val + bit) =
      (decide (label = other) && mask.testBit bit) := by
  rcases Nat.lt_trichotomy label.val other.val with lt | equal | gt
  · have past : width * (label.val + 1) ≤ width * other.val := Nat.mul_le_mul_left width lt
    rw [Nat.mul_add, Nat.mul_one] at past
    have earlier : ¬ width * label.val + bit ≥ width * other.val := by omega
    have different : label ≠ other := fun eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq)
    simp only [Nat.testBit_shiftLeft, decide_eq_false earlier, decide_eq_false different, Bool.false_and]
  · have same : label = other := Fin.ext equal
    subst other
    have difference : width * label.val + bit - width * label.val = bit := by omega
    rw [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, difference, decide_eq_true inside, Bool.true_and]
    simp
  · have past : width * (other.val + 1) ≤ width * label.val := Nat.mul_le_mul_left width gt
    rw [Nat.mul_add, Nat.mul_one] at past
    have later : ¬ width * label.val + bit - width * other.val < width := by omega
    have different : label ≠ other := fun eq => (Nat.ne_of_gt gt) (congrArg Fin.val eq)
    simp only [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, decide_eq_false later, Bool.false_and, Bool.and_false,
      decide_eq_false different]

theorem packPortColumn_bit (width : Nat) (column : PortColumn) (label : Fin 128) (bit : Nat) (inside : bit < width) :
    (packPortColumn width column).testBit (width * label.val + bit) =
      (readLabelMask (labelMasks column) label).testBit bit := by
  induction column with
  | nil => simp [packPortColumn, readLabelMask, labelMasks, Array.getElem?_replicate, label.isLt]
  | cons head rest ih =>
    rcases head with ⟨other,mask⟩
    have lhs := bit_of_block width label other mask bit inside
    change (((mask % 2 ^ width) <<< (width * other.val)) ||| packPortColumn width rest).testBit
      (width * label.val + bit) = _
    rw [Nat.testBit_or, lhs, ih]
    apply Bool.eq_iff_iff.mpr
    rw [labelMasks_member, Bool.or_eq_true]
    simp only [Bool.and_eq_true, decide_eq_true_eq, labelMasks_member, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨same, fits⟩ | ⟨code, present, value⟩)
      · exact ⟨mask, .inl ⟨same, rfl⟩, fits⟩
      · exact ⟨code, .inr present, value⟩
    · rintro ⟨m, ⟨same, rfl⟩ | inTail, enabled⟩
      · exact .inl ⟨same, enabled⟩
      · exact .inr ⟨m, inTail, enabled⟩

private theorem packPortColumn_append (width : Nat) (a b : PortColumn) :
    packPortColumn width (a ++ b) = packPortColumn width a ||| packPortColumn width b := by
  induction a with
  | nil => simp [packPortColumn]
  | cons row rest ih =>
    change _ ||| packPortColumn width (rest ++ b) = (_ ||| packPortColumn width rest) ||| packPortColumn width b
    rw [ih, Nat.or_assoc]

@[nospecialize] def packedPortStep (ports : Nat) (table : PortTable) (pool : Nat) : Nat :=
  (List.finRange ports).foldr (fun p current =>
    if pool.testBit p.val then packPortColumn ports (portColumn table p) ||| current else current) 0

theorem packedPortStep_eq (ports : Nat) (table : PortTable) (pool : Nat) :
    packedPortStep ports table pool =
      packPortColumn ports ((List.finRange ports).flatMap fun port : Fin ports =>
        if pool.testBit port.val then portColumn table port else []) := by
  unfold packedPortStep
  generalize List.finRange ports = indices
  induction indices with
  | nil => rfl
  | cons port rest ih =>
    rw [List.foldr_cons, List.flatMap_cons, packPortColumn_append, ← ih]
    by_cases enabled : pool.testBit port.val = true
    · rw [if_pos enabled, if_pos enabled]
    · simp [enabled, packPortColumn]

private theorem labelMasks_bound {width : Nat} (column : PortColumn)
    (bounded : ∀ label mask, (label,mask) ∈ column → mask < 2 ^ width) (label : Fin 128) :
    readLabelMask (labelMasks column) label < 2 ^ width := by
  apply Nat.lt_pow_two_of_testBit
  intro bit beyond
  cases found : (readLabelMask (labelMasks column) label).testBit bit
  · rfl
  · obtain ⟨mask, given, set⟩ := (labelMasks_member _ _ _).mp found
    have low := Nat.lt_of_lt_of_le (bounded label mask given) (Nat.pow_le_pow_right (by decide) beyond)
    exact False.elim (Bool.noConfusion ((Nat.testBit_lt_two_pow low).symm.trans set))

/-- Equality of the packed rows implies exact equality of every represented successor mask. -/
theorem packedPortStep_matches (ports : Nat) (table : PortTable) (pool : Nat) (targets : Fin 128 → Nat)
    (bounded : ∀ port : Fin ports, ∀ label mask, (label,mask) ∈ portColumn table port → mask < 2 ^ ports)
    (targetBound : ∀ label, targets label < 2 ^ ports)
    (check : packedPortStep ports table pool =
      packPortColumn ports ((List.finRange 128).map fun label => (label, targets label)))
    (label : Fin 128) :
    readLabelMask (packedEndpointTransfers ports table pool) label = targets label := by
  let samples := (List.finRange ports).flatMap fun port : Fin ports =>
    if pool.testBit port.val then portColumn table port else []
  have boundSample (l : Fin 128) (m : Nat) (found : (l,m) ∈ samples) : m < 2 ^ ports := by
    obtain ⟨port, _, present⟩ := List.mem_flatMap.mp found
    by_cases enabled : pool.testBit port.val = true
    · apply bounded port l m
      simpa only [if_pos enabled] using present
    · simp [enabled] at present
  apply Nat.eq_of_testBit_eq
  intro bit
  by_cases inside : bit < ports
  · have equal := congrArg (fun n : Nat => n.testBit (ports * label.val + bit)) check
    change (packedPortStep ports table pool).testBit _ =
      (packPortColumn ports ((List.finRange 128).map fun l => (l, targets l))).testBit _ at equal
    rw [packedPortStep_eq, packPortColumn_bit _ _ _ _ inside, packPortColumn_bit _ _ _ _ inside] at equal
    have known : (readLabelMask (labelMasks ((List.finRange 128).map fun l => (l, targets l))) label).testBit bit =
        (targets label).testBit bit := by
      apply Bool.eq_iff_iff.mpr
      simp only [labelMasks_member, List.mem_map, mem_finRange, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨m, ⟨l, rfl, rfl⟩, chosen⟩
        exact chosen
      · intro chosen
        exact ⟨targets label, ⟨label, rfl, rfl⟩, chosen⟩
    rw [known] at equal
    exact equal
  · have higher := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_of_not_gt inside)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (labelMasks_bound samples boundSample label) higher)).trans
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (targetBound label) higher)).symm

end CVLab
