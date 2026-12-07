import CVLab.SeparatorBoundaryOrder

namespace CVLab.SeparatorTree

/-- Each open occurrence retains its destination offset, including repeated
occurrences of the same address. Fixed slots need no wire entries. -/
structure PortWires (parent keys : List Point) where
  private mk ::
  openSlots : List (Point × Nat)
  private slots_eq : openSlots = keys.zipIdx.filter (fun slot => !parent.contains slot.1)

def PortWires.compile (order : BoundaryOrder parent) (keys : List Point) : PortWires parent keys :=
  ⟨keys.zipIdx.filter (fun slot => !order.contains slot.1),by
    apply List.filter_congr
    intro slot _
    apply congrArg Bool.not
    exact Bool.eq_iff_iff.mpr (by rw [order.contains_eq,List.contains_iff_mem])⟩

private def scatter (slots : List (Point × Nat)) (row : Config) (fixed : Nat) : Nat :=
  slots.foldl (fun acc slot => if row slot.1 then acc ||| (1 <<< slot.2) else acc) fixed

private theorem testBit_scatter (slots : List (Point × Nat)) (row : Config) (fixed i : Nat) :
    (scatter slots row fixed).testBit i =
      (fixed.testBit i || slots.any (fun slot => decide (slot.2 = i) && row slot.1)) := by
  induction slots generalizing fixed with
  | nil => simp [scatter]
  | cons slot rest ih =>
    simp only [scatter,List.foldl_cons]
    change (scatter rest row (if row slot.1 then fixed ||| (1 <<< slot.2) else fixed)).testBit i = _
    rw [ih]
    cases h : row slot.1 <;> simp [h,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_assoc]

private theorem testBit_openSlots (wires : PortWires parent keys) (row : Config) (i : Nat) :
    (scatter wires.openSlots row 0).testBit i =
      (encodeSites keys (fun p => !parent.contains p && row p)).val.testBit i := by
  rw [testBit_scatter,wires.slots_eq,Nat.zero_testBit,Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_filter,List.mem_zipIdx_iff_getElem?,Bool.and_eq_true,decide_eq_true_eq,
    encodeSites,testBit_packBits,Nat.zero_le,Nat.zero_add,true_and]
  by_cases within : i < keys.length
  · rw [if_pos within]
    simp only [List.getElem?_eq_getElem within,Option.getD_some,Bool.and_eq_true]
    constructor
    · rintro ⟨⟨point,offset⟩,⟨found,free⟩,same,read⟩
      change offset = i at same
      subst offset
      rw [List.getElem?_eq_getElem within] at found
      have equal : point = keys[i] := (Option.some.inj found).symm
      exact ⟨equal ▸ free,equal ▸ read⟩
    · rintro ⟨free,read⟩
      exact ⟨(keys[i],i),⟨List.getElem?_eq_getElem within,free⟩,rfl,read⟩
  · rw [if_neg within]
    simp only [Bool.false_eq_true,iff_false]
    rintro ⟨⟨point,offset⟩,⟨found,_⟩,rfl,_⟩
    rw [List.getElem?_eq_none (Nat.le_of_not_lt within)] at found
    cases found

private theorem scatter_openSlots (wires : PortWires parent keys) (row : Config) :
    scatter wires.openSlots row 0 = (encodeSites keys (fun p => !parent.contains p && row p)).val :=
  Nat.eq_of_testBit_eq (testBit_openSlots wires row)

/-- Start with the known part of the child key. The caller can keep this key
for the entire search and only write open slots in individual trials. -/
def PortWires.complete (wires : PortWires parent keys) (fixed : SiteBits keys) (row : Config) : SiteBits keys :=
  ⟨scatter wires.openSlots row fixed.val,by
    apply Nat.lt_pow_two_of_testBit
    intro i outside
    have openBound : scatter wires.openSlots row 0 < 2 ^ i := by
      rw [scatter_openSlots]
      exact Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.pow_le_pow_right (by decide) outside)
    have noOpen := Nat.testBit_lt_two_pow openBound
    rw [testBit_scatter,Nat.zero_testBit,Bool.false_or] at noOpen
    have fixedBound := Nat.lt_of_lt_of_le fixed.isLt (Nat.pow_le_pow_right (by decide) outside)
    rw [testBit_scatter,Nat.testBit_lt_two_pow fixedBound,noOpen]
    rfl⟩

theorem PortWires.complete_eq (wires : PortWires parent keys) (pin row : Config) :
    wires.complete (encodeSites keys (pasteRegion parent pin (fun _ => false))) row =
      encodeSites keys (pasteRegion parent pin row) := by
  apply Fin.ext
  change scatter wires.openSlots row _ = _
  apply Nat.eq_of_testBit_eq
  intro i
  have patch := testBit_openSlots wires row i
  rw [testBit_scatter,Nat.zero_testBit,Bool.false_or] at patch
  rw [testBit_scatter,patch]
  by_cases within : i < keys.length
  · simp only [encodeSites,testBit_packBits,Nat.zero_add,Nat.zero_le,true_and,if_pos within,
      List.getElem?_eq_getElem within,Option.getD_some]
    by_cases fixed : keys[i] ∈ parent <;> simp [pasteRegion,fixed,List.contains_iff_mem]
  · simp [encodeSites,testBit_packBits,within]

end CVLab.SeparatorTree
