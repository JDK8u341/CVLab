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

private structure OrderStore where
  next : Nat
  table : Occurrences

private def OrderStore.Valid (store : OrderStore) (keys : List Point) : Prop :=
  ∃ model : List (Nat × Point), model.map Prod.snd = keys ∧ orderedStamps model ∧
    (∀ row ∈ model, row.1 < store.next) ∧
    (∀ point stamp, stamp ∈ stamps store.table point ↔ (stamp,point) ∈ model)

/-- Position labels survive deletions. Each bucket retains every
occurrence of its address, including repeated addresses in an interface. -/
structure BoundaryOrder (keys : List Point) where
  private mk ::
  private store : OrderStore
  private valid : store.Valid keys

private def BoundaryOrder.empty : BoundaryOrder [] :=
  ⟨⟨0,∅⟩,⟨[],rfl,List.Pairwise.nil,by simp,by simp [stamps]⟩⟩

private theorem stamps_insert (table : Occurrences) (point inserted : Point) (stamp : Nat) :
    stamps (table.insert inserted (stamp :: stamps table inserted)) point =
      if inserted = point then stamp :: stamps table point else stamps table point := by
  by_cases same : inserted = point
  · subst inserted
    simp [stamps]
  · have different : compare inserted point ≠ .eq := fun equal => same (compare_eq_iff_eq.mp equal)
    simp [stamps,TreeMap.getElem?_insert,different,same]

private def OrderStore.push (prior : OrderStore) (point : Point) : OrderStore :=
  ⟨prior.next+1,prior.table.insert point (prior.next :: stamps prior.table point)⟩

private theorem OrderStore.push_valid (prior : OrderStore) (point : Point) (valid : prior.Valid keys) :
    (prior.push point).Valid (keys ++ [point]) := by
    obtain ⟨model,shape,order,bounded,exactAt⟩ := valid
    refine ⟨model ++ [(prior.next,point)],by simp [shape],?_,?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨order,by simp,?_⟩
      intro row listed other present
      have same : other = (prior.next,point) := by simpa using present
      subst other
      have first := Nat.compare_eq_lt.mpr (bounded row listed)
      change (compare row.1 prior.next).then (compare row.2 point) = .lt
      simp [first]
    · intro row present
      rcases List.mem_append.mp present with earlier | last
      · exact Nat.lt_trans (bounded row earlier) (Nat.lt_succ_self _)
      · have same : row = (prior.next,point) := by simpa using last
        subst row
        exact Nat.lt_succ_self _
    · intro address stamp
      change stamp ∈ stamps (prior.table.insert point (prior.next :: stamps prior.table point)) address ↔ _
      rw [stamps_insert]
      by_cases same : point = address
      · subst address
        simp [exactAt,or_comm]
      · simp [same,exactAt,Ne.symm same]

private theorem OrderStore.append_valid (prior : OrderStore) (added : List Point) (valid : prior.Valid keys) :
    (added.foldl OrderStore.push prior).Valid (keys ++ added) := by
  induction added generalizing prior keys with
  | nil => simpa only [List.foldl_nil,List.append_nil] using valid
  | cons point rest ih =>
    simpa only [List.foldl_cons,List.append_assoc,List.singleton_append]
      using ih (prior.push point) (prior.push_valid point valid)

/-- Add new positions after the prior boundary. Earlier stamps are
shared with the parent even if some earlier positions were erased. -/
def BoundaryOrder.append (prior : BoundaryOrder keys) (added : List Point) : BoundaryOrder (keys ++ added) :=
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

/-- Delete all occurrences of the selected addresses. -/
def BoundaryOrder.remove (prior : BoundaryOrder keys) (removed : List Point) :
    BoundaryOrder (keys.filter fun point => !removed.contains point) :=
  ⟨⟨prior.store.next,removed.foldl TreeMap.erase prior.store.table⟩,by
    obtain ⟨model,shape,order,bounded,exactAt⟩ := prior.valid
    let keep := fun row : Nat × Point => !removed.contains row.2
    refine ⟨model.filter keep,?_,order.filter _,?_,?_⟩
    · rw [← shape,List.filter_map]
      rfl
    · exact fun row listed => bounded row (List.mem_filter.mp listed).1
    · intro point stamp
      change stamp ∈ stamps (removed.foldl TreeMap.erase prior.store.table) point ↔ _
      rw [stamps_erase,List.mem_filter]
      by_cases gone : point ∈ removed
      · simp [keep,gone]
      · simp [keep,gone,exactAt]⟩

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

/-- Collect occurrences of the requested addresses and sort their
positions. Duplicate addresses in the request do not duplicate slots. -/
def BoundaryOrder.select (order : BoundaryOrder keys) (wanted : List Point) : List Point :=
  let found := (TreeSet.ofList (wanted.flatMap fun point => (stamps order.store.table point).map (·,point))).toList
  found.map Prod.snd

theorem BoundaryOrder.select_exact (order : BoundaryOrder keys) (wanted : List Point) :
    order.select wanted = SeparatorTree.restrict keys wanted := by
  obtain ⟨model,shape,sorted,_,exactAt⟩ := order.valid
  let found := (TreeSet.ofList (wanted.flatMap fun point => (stamps order.store.table point).map (·,point))).toList
  let expected := model.filter fun row => wanted.contains row.2
  have same (row : Nat × Point) : row ∈ found ↔ row ∈ expected := by
    simp only [found,expected,TreeSet.mem_toList,TreeSet.mem_iff_contains,TreeSet.contains_ofList,
      List.contains_iff_mem,List.mem_flatMap,List.mem_map,List.mem_filter,exactAt]
    constructor
    · rintro ⟨point,used,stamp,listed,rfl⟩
      exact ⟨listed,used⟩
    · rintro ⟨listed,used⟩
      exact ⟨row.2,used,row.1,listed,Prod.eta _⟩
  have equality := ordered_eq_of_members found expected TreeSet.ordered_toList (sorted.filter _) same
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
