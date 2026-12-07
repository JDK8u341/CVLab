import CVLab.SeparatorBoundaryOrder

namespace CVLab.SeparatorTree

open Std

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


theorem PortWires.complete_zero (wires : PortWires parent keys) (row : Config) :
    wires.complete ⟨0,Nat.two_pow_pos _⟩ row = encodeSites keys (fun p => !parent.contains p && row p) := by
  apply Fin.ext
  exact scatter_openSlots wires row

theorem PortWires.complete_empty (wires : PortWires parent keys) (base : SiteBits keys) :
    wires.complete base (fun _ => false) = base := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  simp [PortWires.complete,testBit_scatter]

/-- Combine two components of the same bounded key. -/
def mergePortKey (fixed openKey : SiteBits keys) : SiteBits keys :=
  ⟨fixed.val ||| openKey.val,Nat.or_lt_two_pow fixed.isLt openKey.isLt⟩

theorem PortWires.merge_open_eq (wires : PortWires parent keys) (pin row : Config) :
    mergePortKey (encodeSites keys (pasteRegion parent pin (fun _ => false)))
        (wires.complete ⟨0,Nat.two_pow_pos _⟩ row) =
      encodeSites keys (pasteRegion parent pin row) := by
  rw [← wires.complete_eq pin row]
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [mergePortKey,PortWires.complete,Nat.testBit_or,testBit_scatter,Nat.zero_testBit,Bool.false_or]

private abbrev EditTable := TreeMap Point (List Nat)

private def offsetsAt (table : EditTable) (site : Point) : List Nat := (table[site]?).getD []

private def addOffset (table : EditTable) (slot : Point × Nat) : EditTable :=
  table.insert slot.1 (slot.2 :: offsetsAt table slot.1)

private theorem mem_offsets_add (table : EditTable) (slot : Point × Nat) (p : Point) (i : Nat) :
    i ∈ offsetsAt (addOffset table slot) p ↔ (p,i) = slot ∨ i ∈ offsetsAt table p := by
  by_cases same : slot.1 = p
  · have sameSlot : (p,i) = slot ↔ i = slot.2 := by simp [Prod.ext_iff,same]
    simp [addOffset,offsetsAt,same,sameSlot]
  · have different : compare slot.1 p ≠ .eq := fun eq => same (compare_eq_iff_eq.mp eq)
    have differentSlot : (p,i) ≠ slot := fun eq => same (congrArg Prod.fst eq).symm
    simp [addOffset,offsetsAt,TreeMap.getElem?_insert,different,differentSlot]

private theorem mem_offsets_fold (slots : List (Point × Nat)) (table : EditTable) (p : Point) (i : Nat) :
    i ∈ offsetsAt (slots.foldl addOffset table) p ↔ (p,i) ∈ slots ∨ i ∈ offsetsAt table p := by
  induction slots generalizing table with
  | nil => simp
  | cons head tail ih =>
    rw [List.foldl_cons,ih,mem_offsets_add,List.mem_cons]
    simp only [or_left_comm,or_assoc]

/-- The positions affected by an address assignment. Repeated slots of that
address remain in the same edit, while pinned slots are excluded. -/
structure PortEdit (parent keys : List Point) (point : Point) where
  private mk ::
  offsets : List Nat
  private offsets_eq : ∀ i, i ∈ offsets ↔
    (point,i) ∈ keys.zipIdx.filter (fun slot => !parent.contains slot.1)

/-- Index the open slots once, so each search step can carry its two sparse edits. -/
structure PortEdits (parent keys : List Point) where
  private mk ::
  private table : EditTable
  private table_eq : ∀ p i, i ∈ offsetsAt table p ↔
    (p,i) ∈ keys.zipIdx.filter (fun slot => !parent.contains slot.1)

def PortWires.edits (wires : PortWires parent keys) : PortEdits parent keys :=
  ⟨wires.openSlots.foldl addOffset ∅,by
    intro p i
    rw [mem_offsets_fold,wires.slots_eq]
    simp [offsetsAt]⟩

@[macro_inline] def PortEdits.at (edits : PortEdits parent keys) (point : Point) : PortEdit parent keys point :=
  ⟨offsetsAt edits.table point,edits.table_eq point⟩

private def assignBit (value : Bool) (code i : Nat) : Nat :=
  if code.testBit i = value then code else code ^^^ (1 <<< i)

private theorem testBit_assignBit (value : Bool) (code offset i : Nat) :
    (assignBit value code offset).testBit i = if i = offset then value else code.testBit i := by
  by_cases fixed : code.testBit offset = value
  · by_cases same : i = offset <;> simp [assignBit,fixed,same]
  · by_cases same : i = offset
    · subst i
      cases value <;> cases old : code.testBit offset <;>
        simp_all [assignBit,Nat.testBit_xor,Nat.shiftLeft_eq]
    · simp [assignBit,fixed,same,Ne.symm same,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow]

private theorem testBit_assignOffsets (offsets : List Nat) (value : Bool) (code i : Nat) :
    (offsets.foldl (assignBit value) code).testBit i = if i ∈ offsets then value else code.testBit i := by
  induction offsets generalizing code with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldl_cons,ih,testBit_assignBit]
    by_cases inRest : i ∈ rest <;> by_cases firstEq : i = first <;> simp [inRest,firstEq]

/-- Set or clear exactly the listed positions, including when an address is
assigned repeatedly along one search path. -/
def PortEdit.assign (edit : PortEdit parent keys point) (code : SiteBits keys) (value : Bool) :
    SiteBits keys :=
  ⟨edit.offsets.foldl (assignBit value) code.val,by
    apply Nat.lt_pow_two_of_testBit
    intro i above
    have absent : i ∉ edit.offsets := by
      intro present
      have wanted := (List.mem_filter.mp ((edit.offsets_eq i).mp present)).1
      have within := List.snd_lt_of_mem_zipIdx wanted
      simp at within
      omega
    rw [testBit_assignOffsets,if_neg absent]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le code.isLt (Nat.pow_le_pow_right (by decide) above))⟩

theorem PortEdit.assign_eq (edit : PortEdit parent keys point) (row : Config) (value : Bool) :
    edit.assign (encodeSites keys (fun p => !parent.contains p && row p)) value =
      encodeSites keys (fun p => !parent.contains p && (if p = point then value else row p)) := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  change (edit.offsets.foldl (assignBit value) _).testBit i = _
  rw [testBit_assignOffsets]
  simp only [edit.offsets_eq,List.mem_filter,List.mem_zipIdx_iff_getElem?]
  by_cases within : i < keys.length
  · simp only [encodeSites,testBit_packBits,Nat.zero_le,Nat.zero_add,true_and,if_pos within,
      List.getElem?_eq_getElem within,Option.getD_some,Option.some.injEq]
    by_cases same : keys[i] = point
    · rw [same]
      cases fixed : parent.contains point <;> simp [fixed]
    · simp [same]
  · simp [encodeSites,testBit_packBits,within,List.getElem?_eq_none (Nat.le_of_not_lt within)]

theorem PortEdit.assign_overwrite (edit : PortEdit parent keys point) (key : SiteBits keys)
    (first second : Bool) : edit.assign (edit.assign key first) second = edit.assign key second := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [PortEdit.assign,testBit_assignOffsets]
  by_cases touched : i ∈ edit.offsets <;> simp [touched]

/-- Remember one bit for an address. All its open occurrences agree in
keys encoded from a configuration, so undo only needs this representative. -/
def PortEdit.remember (edit : PortEdit parent keys point) (key : SiteBits keys) : Bool :=
  match edit.offsets with
  | [] => false
  | first::_ => key.val.testBit first

theorem PortEdit.restore_encoded (edit : PortEdit parent keys point) (row : Config) (value : Bool) :
    let key := encodeSites keys (fun p => !parent.contains p && row p)
    edit.assign (edit.assign key value) (edit.remember key) = key := by
  dsimp only
  cases offsets : edit.offsets with
  | nil =>
    apply Fin.ext
    simp [PortEdit.assign,offsets]
  | cons first rest =>
    have listed : first ∈ edit.offsets := by simp [offsets]
    obtain ⟨atSlot,free⟩ := List.mem_filter.mp ((edit.offsets_eq first).mp listed)
    have inside : first < keys.length := by simpa using List.snd_lt_of_mem_zipIdx atSlot
    have atPoint := List.mem_zipIdx_iff_getElem?.mp atSlot
    have remembered : edit.remember (encodeSites keys (fun p => !parent.contains p && row p)) = row point := by
      simp only [PortEdit.remember,offsets,encodeSites,testBit_packBits,Nat.zero_add,Nat.zero_le,true_and,
        if_pos inside,atPoint,Option.getD_some]
      change (!parent.contains point && row point) = row point
      change (!parent.contains point) = true at free
      rw [free,Bool.true_and]
    rw [remembered,edit.assign_eq,edit.assign_eq]
    apply encodeSites_congr
    intro p _
    by_cases same : p = point <;> simp [same]

end CVLab.SeparatorTree
