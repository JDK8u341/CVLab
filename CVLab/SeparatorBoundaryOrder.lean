import CVLab.SeparatorTree
import Std.Data.TreeMap.Lemmas
import Std.Data.TreeSet.Lemmas

namespace CVLab.SeparatorTree

open Std

private structure SlotBucket where
  first : Nat
  all : List Nat

private abbrev Occurrences := TreeMap Point SlotBucket

private def stamps (table : Occurrences) (point : Point) : List Nat :=
  ((table[point]?).map SlotBucket.all).getD []

private def firstStamp (table : Occurrences) (point : Point) : Option Nat :=
  (table[point]?).map SlotBucket.first

private def insertStamp (table : Occurrences) (point : Point) (stamp : Nat) : Occurrences :=
  let bucket := match table[point]? with
    | none => ⟨stamp,[stamp]⟩
    | some prior => ⟨prior.first,stamp :: prior.all⟩
  table.insert point bucket

private theorem stamps_empty_of_noFirst (table : Occurrences) (point : Point)
    (missing : firstStamp table point = none) : stamps table point = [] := by
  cases found : table[point]? <;> simp_all [firstStamp,stamps]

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
    (∀ point stamp, stamp ∈ stamps store.table point ↔ (stamp,point) ∈ store.slots) ∧
    (∀ point first, firstStamp store.table point = some first →
      first ∈ stamps store.table point ∧ ∀ stamp ∈ stamps store.table point, first ≤ stamp)

/-- Position labels survive deletions. Each bucket retains every
occurrence of its address, including repeated addresses in an interface. -/
structure BoundaryOrder (keys : List Point) where
  private mk ::
  private store : OrderStore
  private valid : store.Valid keys

private def BoundaryOrder.empty : BoundaryOrder [] :=
  ⟨⟨0,∅,∅⟩,⟨rfl,fun _ found => (List.not_mem_nil found).elim,by simp [stamps],by simp [firstStamp]⟩⟩

private theorem stamps_insert (table : Occurrences) (point inserted : Point) (stamp : Nat) :
    stamps (insertStamp table inserted stamp) point =
      if inserted = point then stamp :: stamps table point else stamps table point := by
  by_cases same : inserted = point
  · subst inserted
    cases found : table[point]? <;> simp [insertStamp,stamps,found]
  · have different : compare inserted point ≠ .eq := fun equal => same (compare_eq_iff_eq.mp equal)
    cases found : table[inserted]? <;> simp [insertStamp,stamps,TreeMap.getElem?_insert,different,same,found]

private theorem firstStamp_insert (table : Occurrences) (point inserted : Point) (stamp : Nat) :
    firstStamp (insertStamp table inserted stamp) point =
      if inserted = point then some ((firstStamp table point).getD stamp) else firstStamp table point := by
  by_cases same : inserted = point
  · subst inserted
    cases found : table[point]? <;> simp [insertStamp,firstStamp,found]
  · have different : compare inserted point ≠ .eq := fun equal => same (compare_eq_iff_eq.mp equal)
    cases found : table[inserted]? <;> simp [insertStamp,firstStamp,TreeMap.getElem?_insert,different,same,found]

private def OrderStore.push (prior : OrderStore) (point : Point) : OrderStore :=
  ⟨prior.next+1,insertStamp prior.table point prior.next,prior.slots.insert (prior.next,point)⟩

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
  obtain ⟨shape,bounded,exactAt,firstAt⟩ := valid
  refine ⟨?_,?_,?_,?_⟩
  · rw [prior.push_slots point bounded,List.map_append,shape]
    rfl
  · intro row present
    rw [prior.push_slots point bounded,List.mem_append,List.mem_singleton] at present
    rcases present with earlier | rfl
    · exact Nat.lt_trans (bounded row earlier) (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self _
  · intro address stamp
    change stamp ∈ stamps (insertStamp prior.table point prior.next) address ↔
      (stamp,address) ∈ prior.slots.insert (prior.next,point)
    rw [stamps_insert,TreeSet.mem_insert,compare_eq_iff_eq]
    by_cases same : point = address
    · subst address
      simp [exactAt,eq_comm]
    · simp [same,exactAt]
  · intro address first found
    change firstStamp (insertStamp prior.table point prior.next) address = some first at found
    change first ∈ stamps (insertStamp prior.table point prior.next) address ∧
      ∀ stamp ∈ stamps (insertStamp prior.table point prior.next) address, first ≤ stamp
    rw [firstStamp_insert] at found
    rw [stamps_insert]
    by_cases same : point = address
    · subst address
      simp only [if_pos rfl] at found ⊢
      cases previous : firstStamp prior.table point with
      | none =>
        simp [previous] at found
        subst first
        simp [stamps_empty_of_noFirst _ _ previous]
      | some old =>
        have ⟨listed,smallest⟩ := firstAt point old previous
        have earlier := bounded (old,point) (TreeSet.mem_toList.mpr ((exactAt _ _).mp listed))
        simp [previous] at found
        subst first
        exact ⟨.tail _ listed,fun stamp present => (List.mem_cons.mp present).elim
          (fun eq => eq ▸ Nat.le_of_lt earlier) (smallest stamp)⟩
    · simp only [if_neg same] at found ⊢
      exact firstAt address first found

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

private theorem bucket_erase (removed : List Point) (table : Occurrences) (point : Point) :
    (removed.foldl TreeMap.erase table)[point]? =
      if point ∈ removed then none else table[point]? := by
  induction removed generalizing table with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldl_cons,ih]
    by_cases later : point ∈ rest
    · simp [later]
    · by_cases same : first = point
      · subst first
        simp [later]
      · have different : compare first point ≠ .eq := fun equal => same (compare_eq_iff_eq.mp equal)
        simp [TreeMap.getElem?_erase,different,Ne.symm same,later]

private theorem stamps_erase (removed : List Point) (table : Occurrences) (point : Point) :
    stamps (removed.foldl TreeMap.erase table) point =
      if point ∈ removed then [] else stamps table point := by
  unfold stamps
  rw [bucket_erase]
  split <;> rfl

private theorem firstStamp_erase (removed : List Point) (table : Occurrences) (point : Point) :
    firstStamp (removed.foldl TreeMap.erase table) point =
      if point ∈ removed then none else firstStamp table point := by
  unfold firstStamp
  rw [bucket_erase]
  split <;> rfl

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
    simp only [List.mem_flatMap,List.mem_map,valid.2.2.1]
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
    obtain ⟨shape,bounded,exactAt,firstAt⟩ := prior.valid
    refine ⟨?_,?_,?_,?_⟩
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
      by_cases gone : point ∈ removed <;> simp [gone,exactAt]
    · intro point first found
      change firstStamp (removed.foldl TreeMap.erase prior.store.table) point = some first at found
      change first ∈ stamps (removed.foldl TreeMap.erase prior.store.table) point ∧
        ∀ stamp ∈ stamps (removed.foldl TreeMap.erase prior.store.table) point, first ≤ stamp
      rw [firstStamp_erase] at found
      rw [stamps_erase]
      by_cases gone : point ∈ removed
      · simp [gone] at found
      · simp only [if_neg gone] at found ⊢
        exact firstAt point first found⟩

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
  simp only [BoundaryOrder.toList,List.mem_map,TreeSet.mem_toList,order.valid.2.2.1]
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

open Std.DTreeMap.Internal

-- Follow one branch per comparison, counting the entire smaller subtree by size.
private def rankBelow (key : Nat × Point) : Impl (Nat × Point) (fun _ => Unit) → Nat
  | .leaf => 0
  | .inner _ root _ left right =>
    if compare root key = .lt then left.size + 1 + rankBelow key right else rankBelow key left

private theorem rankBelow_exact (key : Nat × Point) (tree : Impl (Nat × Point) (fun _ => Unit))
    (balanced : tree.Balanced) (ordered : tree.Ordered) :
    rankBelow key tree = (tree.toListModel.filter fun row => decide (compare row.1 key = .lt)).length := by
  induction tree with
  | leaf => rfl
  | inner size root value left right ihLeft ihRight =>
    rw [rankBelow,Impl.toListModel_inner,List.filter_append,List.length_append]
    by_cases smaller : compare root key = .lt
    · have allLeft : left.toListModel.filter (fun row => decide (compare row.1 key = .lt)) = left.toListModel := by
        apply List.filter_eq_self.mpr
        intro row present
        exact decide_eq_true (TransCmp.lt_trans (ordered.compare_left present) smaller)
      rw [if_pos smaller,ihRight balanced.right ordered.right,allLeft,Impl.size_eq_length _ balanced.left]
      simp [smaller,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · have noneRight : right.toListModel.filter (fun row => decide (compare row.1 key = .lt)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro row found
        obtain ⟨present,counted⟩ := List.mem_filter.mp found
        have afterRoot := ordered.compare_right present
        have beforeKey := of_decide_eq_true counted
        exact smaller (TransCmp.lt_trans afterRoot beforeKey)
      rw [if_neg smaller,ihLeft balanced.left ordered.left]
      simp [smaller,noneRight]

private def countBelow (slots : TreeSet (Nat × Point)) (key : Nat × Point) : Nat :=
  rankBelow key slots.inner.inner.inner

private theorem countBelow_eq (slots : TreeSet (Nat × Point)) (key : Nat × Point) :
    countBelow slots key = (slots.toList.filter fun row => decide (compare row key = .lt)).length := by
  let tree := slots.inner.inner.inner
  have wf := slots.inner.inner.wf
  change rankBelow key tree = _
  rw [rankBelow_exact key tree wf.balanced wf.ordered]
  have model : slots.toList = tree.toListModel.map Sigma.fst := by
    change tree.foldr (fun a _ acc => a :: acc) [] = _
    rw [Impl.foldr_eq_foldr]
    induction tree.toListModel with
    | nil => rfl
    | cons row rest ih =>
      simp only [List.foldr_cons,List.map_cons,ih]
  rw [model,List.filter_map,List.length_map]
  rfl

private theorem firstPosition (rows : List (Nat × Point)) (first : Nat) (point : Point)
    (sorted : rows.Pairwise (fun a b => compare a b = .lt)) (hit : (first,point) ∈ rows)
    (earliest : ∀ stamp, (stamp,point) ∈ rows → first ≤ stamp) :
    (rows.map Prod.snd).idxOf point = (rows.filter fun row => decide (compare row (first,point) = .lt)).length := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem hit
  have ltBefore (row : Nat × Point) (listed : row ∈ before) : compare row (first,point) = .lt :=
    sorted.rel_of_mem_append listed List.mem_cons_self
  have noBefore : point ∉ before.map Prod.snd := by
    intro found
    obtain ⟨⟨stamp,p⟩,present,same⟩ := List.mem_map.mp found
    change p = point at same
    subst p
    have earlier := ltBefore _ present
    change (compare stamp first).then (compare point point) = .lt at earlier
    have lt : stamp < first := by
      apply Nat.compare_eq_lt.mp
      cases ranked : compare stamp first <;> simp_all [Ordering.then]
    exact Nat.not_lt_of_ge (earliest stamp (List.mem_append_left _ present)) lt
  have keepBefore : before.filter (fun row => decide (compare row (first,point) = .lt)) = before :=
    List.filter_eq_self.mpr (fun row listed => decide_eq_true (ltBefore row listed))
  have dropAfter : after.filter (fun row => decide (compare row (first,point) = .lt)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro row found
    obtain ⟨listed,smaller⟩ := List.mem_filter.mp found
    have later := List.rel_of_pairwise_cons (List.pairwise_append.mp sorted).2.1 listed
    rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := row) (b := (first,point)), later] at smaller
    exact Bool.noConfusion smaller
  rw [List.map_append,List.idxOf_append,List.filter_append,keepBefore]
  simp [noBefore,dropAfter]

/-- Find the first live slot of this address in the current packed key.
The address lookup gives its stable stamp, and subtree sizes give its rank. -/
@[macro_inline] def BoundaryOrder.slotIndex? (order : BoundaryOrder keys) (point : Point) : Option Nat :=
  (firstStamp order.store.table point).map (fun stamp => countBelow order.store.slots (stamp,point))

theorem BoundaryOrder.slotIndex_eq (order : BoundaryOrder keys) (point : Point) :
    order.slotIndex? point = if point ∈ keys then some (keys.idxOf point) else none := by
  unfold BoundaryOrder.slotIndex?
  cases found : firstStamp order.store.table point with
  | none =>
    have absent : point ∉ keys := by
      intro listed
      have yes := (order.contains_eq point).mpr listed
      simp [BoundaryOrder.contains,stamps_empty_of_noFirst _ _ found] at yes
    simp [absent]
  | some stamp =>
    obtain ⟨listed,minimum⟩ := order.valid.2.2.2 point stamp found
    have inRows : (stamp,point) ∈ order.store.slots.toList :=
      TreeSet.mem_toList.mpr ((order.valid.2.2.1 _ _).mp listed)
    have inKeys : point ∈ keys := order.toList_eq ▸ List.mem_map_of_mem inRows
    have rank := firstPosition order.store.slots.toList stamp point TreeSet.ordered_toList inRows
      (fun other mem => minimum other ((order.valid.2.2.1 _ _).mpr (TreeSet.mem_toList.mp mem)))
    change order.toList.idxOf point = _ at rank
    rw [order.toList_eq] at rank
    simp [inKeys,countBelow_eq,rank]

/-- Read an encoded boundary in place, keeping the supplied configuration at other addresses. -/
@[macro_inline] def BoundaryOrder.paste (order : BoundaryOrder keys) (code : SiteBits keys) (other : Config) :
    Config := fun point =>
  match order.slotIndex? point with
  | none => other point
  | some bit => code.val.testBit bit

theorem BoundaryOrder.paste_eq (order : BoundaryOrder keys) (code : SiteBits keys) :
    order.paste code = pasteRegion keys (decodeSites keys code) := by
  funext other point
  unfold BoundaryOrder.paste
  rw [order.slotIndex_eq]
  by_cases present : point ∈ keys <;> simp [present,pasteRegion,decodeSites]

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
      List.contains_iff_mem,List.mem_flatMap,List.mem_map,List.mem_filter,order.valid.2.2.1,model]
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
