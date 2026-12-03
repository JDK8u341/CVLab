import CVLab.ThresholdProjection

namespace CVLab.ThresholdSeamClosure.Projection

private structure Block where
  start : Nat
  stop : Nat
  value : Nat

private def Block.locate (b : Block) (i : Nat) : Option Nat :=
  if b.start ≤ i ∧ i < b.stop then some (b.value+(i-b.start)) else none

private def blocks (base : Nat) : List Range → List Block
  | [] => []
  | r :: rest => ⟨base,base+r.size,r.lo⟩ :: blocks (base+r.size) rest

private theorem block_bounds (ranges : List Range) (base : Nat) (b : Block) (used : b ∈ blocks base ranges) :
    base ≤ b.start ∧ b.start ≤ b.stop := by
  induction ranges generalizing base with
  | nil => simp [blocks] at used
  | cons r rest ih =>
    rcases List.mem_cons.mp used with rfl | past
    · exact ⟨Nat.le_refl _,Nat.le_add_right ..⟩
    · obtain ⟨before,within⟩ := ih _ past
      exact ⟨Nat.le_trans (Nat.le_add_right ..) before,within⟩

private theorem blocks_order (base : Nat) (ranges : List Range) :
    (blocks base ranges).Pairwise (fun a b => a.stop ≤ b.start) := by
  induction ranges generalizing base with
  | nil => simp [blocks]
  | cons r rest ih => exact List.pairwise_cons.mpr ⟨fun _ used => (block_bounds _ _ _ used).1,ih _⟩

private theorem block_matches (ranges : List Range) (base i x : Nat) : select ranges i = some x ↔
    ∃ b ∈ blocks base ranges, b.locate (base+i) = some x := by
  induction ranges generalizing base i with
  | nil => simp [select,blocks]
  | cons r rest ih =>
    by_cases before : i < r.size
    · have within : base ≤ base+i ∧ base+i < base+r.size := by omega
      have signed : base+i-base = i := by omega
      constructor
      · intro found
        exact ⟨⟨base,base+r.size,r.lo⟩,by simp [blocks],by
          simpa [Block.locate,within,signed] using (if_pos before).symm.trans found⟩
      · rintro ⟨b,used,found⟩
        rcases List.mem_cons.mp used with rfl | later
        · simpa [select,before,Block.locate,within,signed] using found
        · have lower := (block_bounds _ _ _ later).1
          have outside : ¬(b.start ≤ base+i ∧ base+i < b.stop) := by omega
          simp [Block.locate,outside] at found
    · have outside : ¬(base ≤ base+i ∧ base+i < base+r.size) := by omega
      have shift : base+r.size+(i-r.size) = base+i := by omega
      rw [select,if_neg before,ih (base+r.size),shift]
      constructor
      · rintro ⟨b,used,found⟩
        exact ⟨b,List.mem_cons_of_mem _ used,found⟩
      · rintro ⟨b,used,found⟩
        rcases List.mem_cons.mp used with rfl | tail
        · simp [Block.locate,outside,before] at found
        · exact ⟨b,tail,found⟩

/-- A prepared array of cumulative ordinal stops, one per retained interval. -/
structure OrdinalIndex where
  private entries : Array Block
  total : Nat

def OrdinalIndex.build (ranges : List Range) : OrdinalIndex :=
  ⟨(blocks 0 ranges).toArray,count ranges⟩

private def upper (entries : Array Block) (i j : Nat) : Bool :=
  if h : j < entries.size then decide (i < entries[j].stop) else true

def OrdinalIndex.lookupBlock (index : OrdinalIndex) (i : Nat) : MonotoneSearch.Result :=
  MonotoneSearch.search (upper index.entries i) 0 index.entries.size

def OrdinalIndex.select (index : OrdinalIndex) (i : Nat) : Option Nat :=
  let slot := (index.lookupBlock i).index
  index.entries[slot]?.bind (fun e => e.locate i)

def OrdinalIndex.size (index : OrdinalIndex) : Nat := index.entries.size

private theorem blocks_length (base : Nat) (ranges : List Range) : (blocks base ranges).length = ranges.length := by
  induction ranges generalizing base <;> simp_all [blocks]

theorem OrdinalIndex.size_build (ranges : List Range) : (OrdinalIndex.build ranges).size = ranges.length := by
  simp [OrdinalIndex.size,OrdinalIndex.build,blocks_length]

theorem OrdinalIndex.block_comparisons (index : OrdinalIndex) (i : Nat) :
    (index.lookupBlock i).comparisons ≤ index.size.log2+1 :=
  MonotoneSearch.comparison_bound _ _ _ _ (by simpa [OrdinalIndex.size] using (Nat.lt_log2_self (n := index.entries.size)))

private theorem upper_mono (ranges : List Range) (i a b : Nat) (le : a ≤ b)
    (hit : upper (OrdinalIndex.build ranges).entries i a = true) :
    upper (OrdinalIndex.build ranges).entries i b = true := by
  let entries := (OrdinalIndex.build ranges).entries
  by_cases inside : b < entries.size
  · have before : a < entries.size := Nat.lt_of_le_of_lt le inside
    change upper entries i a = true at hit
    have aOn : i < entries[a].stop := by simpa [upper,before] using hit
    have stops : entries[a].stop ≤ entries[b].stop := by
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · subst b
        exact Nat.le_refl _
      · have hb : b < (blocks 0 ranges).length := by simpa [entries,OrdinalIndex.build] using inside
        have ha : a < (blocks 0 ranges).length := Nat.lt_trans lt hb
        have order := List.pairwise_iff_getElem.mp (blocks_order 0 ranges) a b ha hb lt
        have bounds := (block_bounds _ _ _ (List.getElem_mem hb)).2
        simpa [entries,OrdinalIndex.build] using Nat.le_trans order bounds
    change upper entries i b = true
    simp [upper,inside,Nat.lt_of_lt_of_le aOn stops]
  · change upper entries i b = true
    simp [upper,inside]

theorem OrdinalIndex.select_exact (ranges : List Range) (i : Nat) :
    (OrdinalIndex.build ranges).select i = Projection.select ranges i := by
  let entries := (OrdinalIndex.build ranges).entries
  let slot := (MonotoneSearch.search (upper entries i) 0 entries.size).index
  have equals (x : Nat) : (entries[slot]?.bind fun e => e.locate i) = some x ↔ Projection.select ranges i = some x := by
    rw [show Projection.select ranges i = some x ↔ _ from block_matches ranges 0 i x]
    simp only [Nat.zero_add]
    constructor
    · intro got
      obtain ⟨b,member,found⟩ := Option.bind_eq_some.mp got
      have inArray := Array.mem_iff_getElem?.mpr ⟨slot,member⟩
      exact ⟨b,by simpa [entries,OrdinalIndex.build] using inArray,found⟩
    · rintro ⟨b,used,found⟩
      have inArray : b ∈ entries := by simpa [entries,OrdinalIndex.build] using used
      let spec := MonotoneSearch.search_spec (upper entries i) (upper_mono ranges i) 0 entries.size (Nat.zero_le _)
      change 0 ≤ slot ∧ slot ≤ entries.size ∧
        (∀ j, 0 ≤ j → j < slot → upper entries i j = false) ∧
        (∀ j, slot ≤ j → j < entries.size → upper entries i j = true) at spec
      obtain ⟨j,inside,eq⟩ := Array.mem_iff_getElem.mp inArray
      have valid : b.start ≤ i ∧ i < b.stop := by
        unfold Block.locate at found
        split at found
        · assumption
        · contradiction
      have on : upper entries i j = true := by simp [upper,inside,eq,valid.2]
      have lower : slot ≤ j := by
        apply Nat.le_of_not_gt
        intro before
        rw [spec.2.2.1 j (Nat.zero_le _) before] at on
        contradiction
      have same : slot = j := by
        apply Nat.le_antisymm lower
        apply Nat.le_of_not_gt
        intro earlier
        have atIn : slot < entries.size := Nat.lt_trans earlier inside
        have hAt : slot < (blocks 0 ranges).length := by simpa [entries,OrdinalIndex.build] using atIn
        have hJ : j < (blocks 0 ranges).length := by simpa [entries,OrdinalIndex.build] using inside
        have stops := List.pairwise_iff_getElem.mp (blocks_order 0 ranges) slot j hAt hJ earlier
        have gap : entries[slot].stop ≤ b.start := by simpa [entries,OrdinalIndex.build,← eq] using stops
        have next := spec.2.2.2 slot (Nat.le_refl _) atIn
        simp [upper,atIn] at next
        omega
      exact Option.bind_eq_some.mpr ⟨b,by rw [same,Array.getElem?_eq_getElem inside,eq],found⟩
  change (entries[slot]?.bind fun e => e.locate i) = _
  cases h : Projection.select ranges i with
  | some x => exact (equals x).mpr h
  | none =>
    cases g : (entries[slot]?.bind fun e => e.locate i) with
    | none => rfl
    | some x => have impossible := (equals x).mp g; simp [h] at impossible

def OrdinalIndex.recover (index : OrdinalIndex) (sample : Nat → Bool) : Option MonotoneSearch.Result :=
  recoverBy index.total index.select sample

theorem OrdinalIndex.recover_exact (ranges : List Range) (sample : Nat → Bool) :
    (OrdinalIndex.build ranges).recover sample = Projection.recover ranges sample := by
  have selectEqual := funext (OrdinalIndex.select_exact ranges)
  change recoverBy (count ranges) (OrdinalIndex.build ranges).select sample = recoverBy (count ranges) (Projection.select ranges) sample
  rw [selectEqual]

end CVLab.ThresholdSeamClosure.Projection
