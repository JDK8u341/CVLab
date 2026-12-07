import CVLab.SeparatorTree
import Std.Data.TreeMap.Lemmas
import Std.Data.TreeSet.Lemmas

namespace CVLab.SeparatorTree

open Std

private abbrev Occurrences := TreeMap Point (List Nat)

private def stamps (table : Occurrences) (point : Point) : List Nat :=
  (table[point]?).getD []

private def orderedStamps (entries : List (Nat × Point)) : Prop :=
  entries.Pairwise (fun a b => compare a b = .lt)

private theorem ordered_eq_of_members (left right : List (Nat × Point))
    (lo : orderedStamps left) (hi : orderedStamps right) (same : ∀ row, row ∈ left ↔ row ∈ right) :
    left = right := by
  induction left generalizing right with
  | nil =>
    symm
    exact List.eq_nil_iff_forall_not_mem.mpr fun row found => List.not_mem_nil ((same row).mpr found)
  | cons first tail ih =>
    cases right with
    | nil => exact (List.not_mem_nil ((same first).mp List.mem_cons_self)).elim
    | cons second rest =>
      have a := List.pairwise_cons.mp lo
      have b := List.pairwise_cons.mp hi
      have heads : first = second := by
        by_cases eq : first = second
        · exact eq
        · have foundA := (List.mem_cons.mp ((same first).mp List.mem_cons_self)).resolve_left eq
          have foundB := (List.mem_cons.mp ((same second).mpr List.mem_cons_self)).resolve_left (Ne.symm eq)
          have clash := a.1 second foundB
          rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := first) (b := second),b.1 first foundA] at clash
          cases clash
      subst second
      apply congrArg (first :: ·)
      apply ih rest a.2 b.2
      intro row
      by_cases eq : row = first
      · subst row
        constructor
        · intro inside
          have clash := a.1 first inside
          simp at clash
        · intro inside
          have clash := b.1 first inside
          simp at clash
      · simpa only [List.mem_cons,eq,false_or] using same row

private structure OrderStore where
  next : Nat
  table : Occurrences
  slots : TreeSet (Nat × Point)

private def OrderStore.Valid (store : OrderStore) (keys : List Point) : Prop :=
  store.slots.toList.map Prod.snd = keys ∧
    (∀ row ∈ store.slots.toList, row.1 < store.next) ∧
    (∀ point stamp, stamp ∈ stamps store.table point ↔ (stamp,point) ∈ store.slots)

/-- Position labels survive deletions. Each bucket retains every
occurrence of its address, including repeated addresses in an interface. -/
structure BoundaryOrder (keys : List Point) where
  private mk ::
  private store : OrderStore
  private valid : store.Valid keys

private def BoundaryOrder.empty : BoundaryOrder [] :=
  ⟨⟨0,∅,∅⟩,⟨rfl,fun _ found => (List.not_mem_nil found).elim,by simp [stamps]⟩⟩

private theorem stamps_insert (table : Occurrences) (point inserted : Point) (stamp : Nat) :
    stamps (table.insert inserted (stamp :: stamps table inserted)) point =
      if inserted = point then stamp :: stamps table point else stamps table point := by
  by_cases same : inserted = point
  · subst inserted
    simp [stamps]
  · have different : compare inserted point ≠ .eq := fun equal => same (compare_eq_iff_eq.mp equal)
    simp [stamps,TreeMap.getElem?_insert,different,same]

private def OrderStore.push (prior : OrderStore) (point : Point) : OrderStore :=
  ⟨prior.next+1,prior.table.insert point (prior.next :: stamps prior.table point),
    prior.slots.insert (prior.next,point)⟩

private theorem OrderStore.push_slots (prior : OrderStore) (point : Point)
    (bounded : ∀ row ∈ prior.slots.toList, row.1 < prior.next) :
    (prior.push point).slots.toList = prior.slots.toList ++ [(prior.next,point)] := by
  apply ordered_eq_of_members _ _ TreeSet.ordered_toList
  · refine List.pairwise_append.mpr ⟨TreeSet.ordered_toList,by simp,?_⟩
    intro row listed other present
    have same : other = (prior.next,point) := by simpa using present
    subst other
    change (compare row.1 prior.next).then (compare row.2 point) = .lt
    simp [Nat.compare_eq_lt.mpr (bounded row listed)]
  · intro row
    simp only [push,TreeSet.mem_toList,TreeSet.mem_insert,compare_eq_iff_eq,List.mem_append,List.mem_singleton]
    exact ⟨fun hit => hit.elim (fun same => .inr same.symm) Or.inl,
      fun hit => hit.elim Or.inr (fun same => .inl same.symm)⟩

private theorem OrderStore.push_valid (prior : OrderStore) (point : Point) (valid : prior.Valid keys) :
    (prior.push point).Valid (keys ++ [point]) := by
  obtain ⟨shape,bounded,exactAt⟩ := valid
  refine ⟨?_,?_,?_⟩
  · rw [prior.push_slots point bounded,List.map_append,shape]
    rfl
  · intro row present
    rw [prior.push_slots point bounded,List.mem_append,List.mem_singleton] at present
    rcases present with earlier | rfl
    · exact Nat.lt_trans (bounded row earlier) (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self _
  · intro address stamp
    change stamp ∈ stamps (prior.table.insert point (prior.next :: stamps prior.table point)) address ↔
      (stamp,address) ∈ prior.slots.insert (prior.next,point)
    rw [stamps_insert,TreeSet.mem_insert,compare_eq_iff_eq]
    by_cases same : point = address
    · subst address
      simp [exactAt,eq_comm]
    · simp [same,exactAt]

private theorem OrderStore.append_valid (prior : OrderStore) (added : List Point) (valid : prior.Valid keys) :
    (added.foldl OrderStore.push prior).Valid (keys ++ added) := by
  induction added generalizing prior keys with
  | nil => simpa only [List.foldl_nil,List.append_nil] using valid
  | cons point rest ih =>
    simpa only [List.foldl_cons,List.append_assoc,List.singleton_append]
      using ih (prior.push point) (prior.push_valid point valid)

/-- Add new positions after the prior boundary. Earlier stamps are
shared with the parent even if some earlier positions were erased. -/
-- Inline the operations that edit or inspect the store so recursive callers can
-- pass a suspended list index without forcing it as a function argument.
@[macro_inline] def BoundaryOrder.append (prior : BoundaryOrder keys) (added : List Point) : BoundaryOrder (keys ++ added) :=
  ⟨added.foldl OrderStore.push prior.store,prior.store.append_valid added prior.valid⟩

def BoundaryOrder.ofList (keys : List Point) : BoundaryOrder keys :=
  BoundaryOrder.empty.append keys

private theorem stamps_erase (removed : List Point) (table : Occurrences) (point : Point) :
    stamps (removed.foldl TreeMap.erase table) point =
      if point ∈ removed then [] else stamps table point := by
  induction removed generalizing table with
  | nil => rfl
  | cons first rest ih =>
    rw [List.foldl_cons,ih]
    by_cases later : point ∈ rest
    · simp [later]
    · have eraseRead : (table.erase first)[point]? = if first = point then none else table[point]? := by
        rw [TreeMap.getElem?_erase]
        by_cases same : first = point
        · simp [same]
        · have different : compare first point ≠ .eq := fun equal => same (compare_eq_iff_eq.mp equal)
          simp [same,different]
      by_cases same : first = point
      · simp [stamps,eraseRead,same,later]
      · simp [stamps,eraseRead,same,Ne.symm same,later]

private theorem eraseSlots_mem (removed : List (Nat × Point)) (slots : TreeSet (Nat × Point))
    (row : Nat × Point) : row ∈ removed.foldl TreeSet.erase slots ↔ row ∈ slots ∧ row ∉ removed := by
  induction removed generalizing slots with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldl_cons,ih,TreeSet.mem_erase]
    by_cases same : row = first
    · subst row
      simp
    · have different : compare first row ≠ .eq := fun eq => same (compare_eq_iff_eq.mp eq).symm
      simp [same,different]

private def OrderStore.remove (prior : OrderStore) (removed : List Point) : OrderStore :=
  let rows := removed.flatMap fun point => (stamps prior.table point).map (·,point)
  ⟨prior.next,removed.foldl TreeMap.erase prior.table,rows.foldl TreeSet.erase prior.slots⟩

private theorem OrderStore.remove_slots_mem (prior : OrderStore) (removed : List Point) (valid : prior.Valid keys)
    (row : Nat × Point) : row ∈ (prior.remove removed).slots ↔ row ∈ prior.slots ∧ row.2 ∉ removed := by
  rw [remove,eraseSlots_mem]
  have inRows : row ∈ removed.flatMap (fun point => (stamps prior.table point).map (·,point)) ↔
      row ∈ prior.slots ∧ row.2 ∈ removed := by
    simp only [List.mem_flatMap,List.mem_map,valid.2.2]
    constructor
    · rintro ⟨point,listed,stamp,there,rfl⟩
      exact ⟨there,listed⟩
    · rintro ⟨there,listed⟩
      exact ⟨row.2,listed,row.1,there,Prod.eta _⟩
  rw [inRows]
  exact ⟨fun ⟨there,kept⟩ => ⟨there,fun dropped => kept ⟨there,dropped⟩⟩,
    fun ⟨there,kept⟩ => ⟨there,fun dropped => kept dropped.2⟩⟩

private theorem OrderStore.remove_slots (prior : OrderStore) (removed : List Point) (valid : prior.Valid keys) :
    (prior.remove removed).slots.toList = prior.slots.toList.filter (fun row => !removed.contains row.2) := by
  apply ordered_eq_of_members _ _ TreeSet.ordered_toList (TreeSet.ordered_toList.filter _)
  intro row
  simp [List.mem_filter,List.contains_iff_mem,prior.remove_slots_mem removed valid]

/-- Delete all occurrences of the selected addresses. -/
@[macro_inline] def BoundaryOrder.remove (prior : BoundaryOrder keys) (removed : List Point) :
    BoundaryOrder (keys.filter fun point => !removed.contains point) :=
  ⟨prior.store.remove removed,by
    obtain ⟨shape,bounded,exactAt⟩ := prior.valid
    refine ⟨?_,?_,?_⟩
    · rw [prior.store.remove_slots removed prior.valid]
      simp only [← shape,List.filter_map]
      rfl
    · intro row listed
      rw [prior.store.remove_slots removed prior.valid] at listed
      exact bounded row (List.mem_filter.mp listed).1
    · intro point stamp
      change stamp ∈ stamps (removed.foldl TreeMap.erase prior.store.table) point ↔
        (stamp,point) ∈ (prior.store.remove removed).slots
      rw [stamps_erase,prior.store.remove_slots_mem removed prior.valid]
      by_cases gone : point ∈ removed <;> simp [gone,exactAt]⟩

/-- Recover the ordered list when a list-based consumer needs it. -/
@[macro_inline] def BoundaryOrder.toList (order : BoundaryOrder keys) : List Point :=
  order.store.slots.toList.map Prod.snd

theorem BoundaryOrder.toList_eq (order : BoundaryOrder keys) : order.toList = keys :=
  order.valid.1

/-- The address index tests membership without scanning the ordered slots. -/
@[macro_inline] def BoundaryOrder.contains (order : BoundaryOrder keys) (point : Point) : Bool :=
  !(stamps order.store.table point).isEmpty

theorem BoundaryOrder.contains_eq (order : BoundaryOrder keys) (point : Point) :
    order.contains point = true ↔ point ∈ keys := by
  have present : (stamps order.store.table point).isEmpty = false ↔
      ∃ stamp, stamp ∈ stamps order.store.table point := by
    cases stamps order.store.table point <;> simp
  rw [BoundaryOrder.contains,Bool.not_eq_true',present]
  conv => rhs; rw [← order.toList_eq]
  simp only [BoundaryOrder.toList,List.mem_map,TreeSet.mem_toList,order.valid.2.2]
  constructor
  · rintro ⟨stamp,found⟩
    exact ⟨(stamp,point),found,rfl⟩
  · rintro ⟨⟨stamp,_⟩,found,rfl⟩
    exact ⟨stamp,found⟩

private theorem BoundaryOrder.encodeVal (order : BoundaryOrder keys) (pin : Config) :
    order.store.slots.foldr (fun row code => pushSiteBit (pin row.2) code) 0 =
      (encodeSitesSequential keys pin).val := by
  conv => rhs; rw [← order.toList_eq]
  simp only [TreeSet.foldr_eq_foldr_toList,encodeSitesSequential,BoundaryOrder.toList,List.foldl_reverse,List.foldr_map]

/-- Read the live slots in order and encode directly from the persistent tree. -/
@[macro_inline] def BoundaryOrder.encode (order : BoundaryOrder keys) (pin : Config) : SiteBits keys :=
  ⟨order.store.slots.foldr (fun row code => pushSiteBit (pin row.2) code) 0,by
    rw [order.encodeVal]
    exact (encodeSitesSequential keys pin).isLt⟩

theorem BoundaryOrder.encode_eq (order : BoundaryOrder keys) (pin : Config) :
    order.encode pin = encodeSites keys pin := by
  apply Fin.ext
  exact (order.encodeVal pin).trans (congrArg Fin.val (congrFun (congrFun encodeSites_eq_sequential.symm keys) pin))

/-- Collect occurrences of the requested addresses and sort their
positions. Duplicate addresses in the request do not duplicate slots. -/
def BoundaryOrder.select (order : BoundaryOrder keys) (wanted : List Point) : List Point :=
  let found := (TreeSet.ofList (wanted.flatMap fun point => (stamps order.store.table point).map (·,point))).toList
  found.map Prod.snd

theorem BoundaryOrder.select_exact (order : BoundaryOrder keys) (wanted : List Point) :
    order.select wanted = SeparatorTree.restrict keys wanted := by
  let model := order.store.slots.toList
  have shape : model.map Prod.snd = keys := order.valid.1
  let found := (TreeSet.ofList (wanted.flatMap fun point => (stamps order.store.table point).map (·,point))).toList
  let expected := model.filter fun row => wanted.contains row.2
  have same (row : Nat × Point) : row ∈ found ↔ row ∈ expected := by
    simp only [found,expected,TreeSet.mem_toList,TreeSet.mem_iff_contains,TreeSet.contains_ofList,
      List.contains_iff_mem,List.mem_flatMap,List.mem_map,List.mem_filter,order.valid.2.2,model]
    constructor
    · rintro ⟨point,used,stamp,listed,rfl⟩
      exact ⟨listed,used⟩
    · rintro ⟨listed,used⟩
      exact ⟨row.2,used,row.1,listed,Prod.eta _⟩
  have equality := ordered_eq_of_members found expected TreeSet.ordered_toList (TreeSet.ordered_toList.filter _) same
  change found.map Prod.snd = _
  rw [equality,← shape]
  simp only [expected,SeparatorTree.restrict,List.filter_map,Function.comp_apply]
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  intro row _
  change wanted.contains row.2 = @List.contains Point instBEqOfDecidableEq wanted row.2
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]

end CVLab.SeparatorTree
