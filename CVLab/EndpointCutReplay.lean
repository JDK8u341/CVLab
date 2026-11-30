import CVLab.EndpointCutContext
import CVLab.EndpointColorReplay

namespace CVLab

open BoundaryMachine

def cutSlice (ports row : Nat) (label : Fin 128) : Nat := (row >>> (ports * label.val)) % 2 ^ ports

theorem cutSlice_bit (row : Nat) (label : Fin 128) (p : Fin ports) :
    (cutSlice ports row label).testBit p.val = row.testBit (ports * label.val + p.val) := by
  simp only [cutSlice, Nat.testBit_mod_two_pow, p.isLt, decide_true, Bool.true_and, Nat.testBit_shiftRight,
    Nat.add_comm]

@[nospecialize] def cutForwardStep (ports : Nat) (columns : Array Nat) (label : Fin 128) (current : Nat) : Nat :=
  cutSlice ports (cachedPortStep ports columns current) label

@[nospecialize] def cutBackwardStep (ports : Nat) (columns : Array Nat) (label : Fin 128) (current : Nat) : Nat :=
  packedEndpointBoundary ports fun source => packedBoundaryAccepts current (cutSlice ports columns[source.val]! label)

private theorem cutBit_intersection {ports : Nat} (wide other : Nat) (bounded : other < 2 ^ ports) :
    packedBoundaryAccepts wide other = true ↔
      ∃ p : Fin ports, wide.testBit p.val = true ∧ other.testBit p.val = true := by
  simp only [packedBoundaryAccepts, bne_iff_ne]
  constructor
  · intro enabled
    apply Classical.byContradiction
    intro absent
    apply enabled
    apply Nat.eq_of_testBit_eq
    intro bit
    rw [Nat.zero_testBit, Nat.testBit_and]
    by_cases inside : bit < ports
    · cases first : wide.testBit bit <;> cases second : other.testBit bit <;> try rfl
      exact (absent ⟨⟨bit,inside⟩,first,second⟩).elim
    · have high := Nat.lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inside))
      simp only [Nat.testBit_lt_two_pow high, Bool.and_false]
  · rintro ⟨p,first,second⟩ empty
    have failed := congrArg (fun bits : Nat => bits.testBit p.val) empty
    simp only [Nat.testBit_and, first, second, Bool.true_and, Nat.zero_testBit] at failed
    contradiction

section Replay

variable {ports : Nat} (table : PortTable) (columns : Array Nat)
variable (checked : ∀ p : Fin ports, columns[p.val]! = packPortColumn ports (portColumn table p))
include checked

theorem cutForwardStep_exact (label : Fin 128) (current : Nat) (p : Fin ports) :
    (cutForwardStep ports columns label current).testBit p.val =
      (readLabelMask (packedEndpointTransfers ports table current) label).testBit p.val := by
  rw [cutForwardStep, cutSlice_bit, cachedPortStep_exact ports columns table current checked,
    packedPortStep_eq, packPortColumn_bit _ _ _ _ p.isLt]
  rfl

theorem cutBackwardStep_exact (label : Fin 128) (current : Nat) (p : Fin ports) :
    (cutBackwardStep ports columns label current).testBit p.val = true ↔
      ∃ q : Fin ports, (readLabelMask (labelMasks (portColumn table p)) label).testBit q.val = true ∧
        current.testBit q.val = true := by
  have edge (q : Fin ports) :
      (cutSlice ports columns[p.val]! label).testBit q.val =
        (readLabelMask (labelMasks (portColumn table p)) label).testBit q.val := by
    rw [cutSlice_bit, checked p, packPortColumn_bit _ _ _ _ q.isLt]
  have size : cutSlice ports columns[p.val]! label < 2 ^ ports := Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [cutBackwardStep, packedEndpointBoundary_member]
  constructor
  · rintro ⟨a,same,valid⟩
    have eq : a = p := Fin.ext same
    obtain ⟨q,bit,hasEdge⟩ := (cutBit_intersection current _ size).mp (eq ▸ valid)
    exact ⟨q,(edge q).symm ▸ hasEdge,bit⟩
  · rintro ⟨q,hasEdge,bit⟩
    exact ⟨p,rfl,(cutBit_intersection current _ size).mpr ⟨q,bit,edge q ▸ hasEdge⟩⟩

@[nospecialize] def cutForward (ports : Nat) (columns : Array Nat) (start : Nat) (word : List (Fin 128)) : Nat :=
  word.foldl (fun pool label => cutForwardStep ports columns label pool) start

@[nospecialize] def cutBackward (ports : Nat) (columns : Array Nat) (start : Nat) (word : List (Fin 128)) : Nat :=
  word.foldr (cutBackwardStep ports columns) start

theorem cutForward_exact (east : Fin ports → Bool) (word : List (Fin 128)) (p : Fin ports) :
    (cutForward ports columns (packedEndpointBoundary ports east) word).testBit p.val = true ↔
      EndpointRightContext table east word p := by
  have loop (word : List (Fin 128)) (a b : Nat)
      (same : ∀ q : Fin ports, a.testBit q.val = b.testBit q.val) (p : Fin ports) :
      (cutForward ports columns a word).testBit p.val =
        ((packedEndpointMachine ports table 0).run b word).testBit p.val := by
    induction word generalizing a b with
    | nil => exact same p
    | cons label rest ih =>
      apply ih
      intro q
      rw [cutForwardStep_exact table columns checked]
      apply Bool.eq_iff_iff.mpr
      simp only [packedEndpointMachine, packedEndpointTransfers_member, same]
  rw [loop word _ _ (fun _ => rfl)]
  rfl

theorem cutBackward_exact (west : Fin ports → Bool) (word : List (Fin 128)) (p : Fin ports) :
    (cutBackward ports columns (packedEndpointBoundary ports west) word).testBit p.val = true ↔
      EndpointLeftContext table west word p := by
  induction word generalizing p with
  | nil =>
    rw [endpointLeftContext_nil]
    change (packedEndpointBoundary ports west).testBit p.val = true ↔ _
    rw [packedEndpointBoundary_member]
    exact ⟨fun ⟨q,eq,read⟩ => Fin.ext eq ▸ read, fun good => ⟨p,rfl,good⟩⟩
  | cons label rest ih =>
    change (cutBackwardStep ports columns label (cutBackward ports columns (packedEndpointBoundary ports west)
      rest)).testBit p.val = true ↔ _
    rw [cutBackwardStep_exact table columns checked, endpointLeftContext_cons]
    simp only [ih]

end Replay

end CVLab
