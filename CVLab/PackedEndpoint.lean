import CVLab.SpatialEndpointRecognizer

namespace CVLab

open BoundaryMachine

abbrev PortColumn := List (Fin 128 × Nat)

def readLabelMask (values : Array Nat) (label : Fin 128) : Nat := values[label.val]?.getD 0

/-- Scatter sparse contributions by label, taking the union at each destination. -/
@[nospecialize] def labelMasks (column : PortColumn) : Array Nat :=
  column.foldr (fun (label, mask) values => values.modify label.val (fun old => mask ||| old))
    (Array.replicate 128 0)

private theorem labelMasks_size (column : PortColumn) : (labelMasks column).size = 128 := by
  induction column with
  | nil => rfl
  | cons row rest ih =>
    change ((labelMasks rest).modify row.1.val (fun old => row.2 ||| old)).size = 128
    simp [ih]

private theorem labelMasks_insert (row : Fin 128 × Nat) (rest : PortColumn) (label : Fin 128) :
    readLabelMask (labelMasks (row :: rest)) label =
      if row.1 = label then row.2 ||| readLabelMask (labelMasks rest) label else readLabelMask (labelMasks rest) label := by
  have inside : label.val < (labelMasks rest).size := by rw [labelMasks_size]; exact label.isLt
  change ((labelMasks rest).modify row.1.val (fun old => row.2 ||| old))[label.val]?.getD 0 = _
  rw [Array.getElem?_modify]
  by_cases same : row.1 = label
  · subst label
    simp [readLabelMask, Array.getElem?_eq_getElem inside]
  · rw [if_neg same, if_neg (fun eq => same (Fin.ext eq))]
    rfl

theorem labelMasks_member (column : PortColumn) (label : Fin 128) (bit : Nat) :
    (readLabelMask (labelMasks column) label).testBit bit = true ↔
      ∃ mask : Nat, (label,mask) ∈ column ∧ mask.testBit bit = true := by
  induction column with
  | nil => simp [labelMasks, readLabelMask, Array.getElem?_replicate, label.isLt]
  | cons row rest ih =>
    rw [labelMasks_insert]
    rcases row with ⟨label', state⟩
    by_cases equal : label' = label
    · subst label'
      simp only [if_pos rfl, if_true, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · rintro (here | ⟨mask, present, value⟩)
        · exact ⟨state, .inl rfl, here⟩
        · exact ⟨mask, .inr present, value⟩
      · rintro ⟨mask, rfl | later, value⟩
        · exact .inl value
        · exact .inr ⟨mask, later, value⟩
    · have notEq : label ≠ label' := Ne.symm equal
      simp only [if_neg equal, ih, List.mem_cons, Prod.mk.injEq, notEq, false_and, false_or]

abbrev PortTable := Array PortColumn

def portColumn {ports : Nat} (table : PortTable) (port : Fin ports) : PortColumn :=
  table[port.val]?.getD []

@[nospecialize] def packedEndpointTransfers (ports : Nat) (table : PortTable) (pool : Nat) : Array Nat :=
  labelMasks ((List.finRange ports).flatMap fun port =>
    if pool.testBit port.val then portColumn table port else [])

theorem packedEndpointTransfers_member (ports : Nat) (table : PortTable) (pool : Nat) (label : Fin 128) (bit : Nat) :
    (readLabelMask (packedEndpointTransfers ports table pool) label).testBit bit = true ↔
      ∃ right : Fin ports, pool.testBit right.val = true ∧
        (readLabelMask (labelMasks (portColumn table right)) label).testBit bit = true := by
  simp only [packedEndpointTransfers, labelMasks_member, List.mem_flatMap, mem_finRange, true_and]
  constructor
  · rintro ⟨mask, ⟨port, present⟩, sees⟩
    by_cases bitSet : pool.testBit port.val = true
    · exact ⟨port, bitSet, mask, by simpa only [if_pos bitSet] using present, sees⟩
    · simp [bitSet] at present
  · rintro ⟨port, present, mask, within, out⟩
    exact ⟨mask, ⟨port, by simpa only [if_pos present] using within⟩, out⟩

def packedEndpointBoundary (ports : Nat) (test : Fin ports → Bool) : Nat :=
  packStateSet ((List.finRange ports).filter test)

theorem packedEndpointBoundary_member (ports : Nat) (test : Fin ports → Bool) (i : Nat) :
    (packedEndpointBoundary ports test).testBit i = true ↔ ∃ port : Fin ports, port.val = i ∧ test port = true := by
  simp only [packedEndpointBoundary, packStateSet_bit, List.mem_filter, mem_finRange, true_and, and_comm]

def packedBoundaryAccepts (left : Nat) (pool : Nat) : Bool := (left &&& pool) != 0

private theorem packedBoundaryAccepts_exact (ports : Nat) (left : Fin ports → Bool) (pool : Nat) :
    packedBoundaryAccepts (packedEndpointBoundary ports left) pool = true ↔
      ∃ i : Fin ports, left i = true ∧ pool.testBit i.val = true := by
  simp only [packedBoundaryAccepts, bne_iff_ne]
  constructor
  · intro nonzero
    apply Classical.byContradiction
    intro absent
    apply nonzero
    apply Nat.eq_of_testBit_eq
    intro bit
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases allowed : (packedEndpointBoundary ports left).testBit bit
    · rfl
    · obtain ⟨found, equality, passed⟩ := (packedEndpointBoundary_member ports left bit).mp allowed
      cases possible : pool.testBit bit
      · rfl
      · exact False.elim (absent ⟨found, passed, equality.symm ▸ possible⟩)
  · rintro ⟨i, leftFits, found⟩ noHit
    have enabled := (packedEndpointBoundary_member ports left i.val).mpr ⟨i, rfl, leftFits⟩
    have check := congrArg (fun n : Nat => n.testBit i.val) noHit
    simp only [Nat.testBit_and, enabled, found, Bool.true_and, Nat.zero_testBit] at check
    contradiction

@[nospecialize] def packedEndpointMachine (ports : Nat) (table : PortTable) (left : Nat) :
    BoundaryMachine Nat (Fin 128) Bool where
  emit := packedBoundaryAccepts left
  advance label pool := readLabelMask (packedEndpointTransfers ports table pool) label

private def maskAlong {ports : Nat} (table : PortTable) (right : Fin ports → Bool)
    (word : List (Fin 128)) : Nat :=
  word.foldr (fun label pool => readLabelMask (packedEndpointTransfers ports table pool) label)
    (packedEndpointBoundary ports right)

private theorem maskAlong_exact {ports : Nat} (table : PortTable) (right : Fin ports → Bool)
    (words : List (Fin 128)) (start : Fin ports) :
    (maskAlong table right words).testBit start.val = true ↔
      ∃ port : Fin (words.length + 1) → Fin ports, port 0 = start ∧ right (port (Fin.last words.length)) = true ∧
        ∀ i : Fin words.length, (readLabelMask (labelMasks (portColumn table (port i.succ))) words[i.val]).testBit
          (port i.castSucc).val = true := by
  induction words generalizing start with
  | nil =>
    change (packedEndpointBoundary ports right).testBit start.val = true ↔ _
    rw [packedEndpointBoundary_member]
    constructor
    · rintro ⟨p, equal, allowed⟩
      exact ⟨fun _ => p, Fin.ext equal, allowed, fun i => Fin.elim0 i⟩
    · rintro ⟨path, first, allowed, _⟩
      exact ⟨path 0, congrArg Fin.val first, allowed⟩
  | cons label rest ih =>
    change (readLabelMask (packedEndpointTransfers ports table (maskAlong table right rest)) label).testBit start.val = true ↔ _
    rw [packedEndpointTransfers_member]
    constructor
    · rintro ⟨next, accepted, edge⟩
      obtain ⟨tail, first, fits, each⟩ := (ih next).mp accepted
      let path : Fin (rest.length + 2) → Fin ports := Fin.cases start tail
      refine ⟨path, rfl, fits, fun i => ?_⟩
      cases i using Fin.cases with
      | zero =>
        change (readLabelMask (labelMasks (portColumn table (tail 0))) label).testBit start.val = true
        rwa [first]
      | succ j => exact each j
    · rintro ⟨path, first, fits, each⟩
      let next := path ((0 : Fin (rest.length + 1)).succ)
      refine ⟨next, (ih next).mpr ⟨fun j => path j.succ, rfl, fits, fun j => each j.succ⟩, ?_⟩
      have edge := each (⟨0, Nat.succ_pos _⟩ : Fin (label :: rest).length)
      change (readLabelMask (labelMasks (portColumn table next)) label).testBit (path 0).val = true at edge
      rwa [first] at edge

/-- A verified local relation gives an exact deterministic recognizer of compatible-endpoint paths. -/
theorem packedEndpointMachine_exact {ports : Nat} (table : PortTable) (left right : Fin ports → Bool)
    (word : List (Fin 128)) :
    let machine := packedEndpointMachine ports table (packedEndpointBoundary ports left)
    machine.emit (machine.run (packedEndpointBoundary ports right) word) = true ↔
      ∃ path : Fin (word.reverse.length + 1) → Fin ports, left (path 0) = true ∧
        right (path (Fin.last word.reverse.length)) = true ∧
        ∀ i : Fin word.reverse.length,
          (readLabelMask (labelMasks (portColumn table (path i.succ))) word.reverse[i.val]).testBit
            (path i.castSucc).val = true := by
  have run_eq (xs : List (Fin 128)) (init : Nat) :
      (packedEndpointMachine ports table (packedEndpointBoundary ports left)).run init xs =
        xs.reverse.foldr (fun label pool => readLabelMask (packedEndpointTransfers ports table pool) label) init := by
    induction xs generalizing init with
    | nil => rfl
    | cons label tail ih =>
      rw [run, ih, List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
      rfl
  dsimp only
  rw [run_eq]
  change packedBoundaryAccepts (packedEndpointBoundary ports left) (maskAlong table right word.reverse) = true ↔ _
  rw [packedBoundaryAccepts_exact]
  constructor
  · rintro ⟨start, accepted, member⟩
    obtain ⟨path, initial, finish, fits⟩ := (maskAlong_exact table right word.reverse start).mp member
    exact ⟨path, initial.symm ▸ accepted, finish, fits⟩
  · rintro ⟨path, start, finish, fits⟩
    exact ⟨path 0, start, (maskAlong_exact table right word.reverse _).mpr ⟨path, rfl, finish, fits⟩⟩

end CVLab
