import CVLab.FiniteCapacityFlow
import Std.Data.TreeSet.Lemmas

namespace CVLab.FiniteCapacityFlow

open Std

private abbrev NeighborTable := TreeMap Nat (TreeSet Nat)

private def readRow (table : NeighborTable) (i : Nat) : TreeSet Nat := table.getD i ∅

private def insertNeighbor (table : NeighborTable) (i j : Nat) : NeighborTable :=
  let row := (readRow table i).containsThenInsert j
  if row.1 then table else table.insert i row.2

private theorem readRow_insert_other (table : NeighborTable) {i j k : Nat} (other : i ≠ k) :
    readRow (insertNeighbor table i j) k = readRow table k := by
  unfold insertNeighbor
  dsimp only
  split
  · rfl
  · simp [readRow,TreeMap.getD_insert,compare_eq_iff_eq,other]

private theorem insertNeighbor_size_le (table : NeighborTable) (i j : Nat) :
    (insertNeighbor table i j).size ≤ table.size+1 := by
  unfold insertNeighbor
  dsimp only
  split
  · exact Nat.le_succ _
  · exact TreeMap.size_insert_le

private theorem mem_readRow_insert (table : NeighborTable) (i j k v : Nat) :
    v ∈ readRow (insertNeighbor table i j) k ↔ (i = k ∧ j = v) ∨ v ∈ readRow table k := by
  by_cases same : i = k
  · subst k
    unfold insertNeighbor
    simp only [TreeSet.containsThenInsert_fst,TreeSet.containsThenInsert_snd]
    split
    · rename_i hit
      have present : j ∈ readRow table i := TreeSet.mem_iff_contains.mpr hit
      simp only [true_and]
      exact ⟨Or.inr,fun h => h.elim (fun e => e ▸ present) id⟩
    · simp [readRow,TreeSet.mem_insert,compare_eq_iff_eq]
  · rw [readRow_insert_other table same]
    simp [same]

private def addNeighbors (a : WeightedArc) (table : NeighborTable) : NeighborTable :=
  if a.capacity = 0 then table
  else insertNeighbor (insertNeighbor table a.tail a.head) a.head a.tail

private theorem addNeighbors_size_le (a : WeightedArc) (table : NeighborTable) :
    (addNeighbors a table).size ≤ table.size+2 := by
  unfold addNeighbors
  split
  · exact Nat.le_add_right _ _
  · exact Nat.le_trans (insertNeighbor_size_le _ _ _) (Nat.succ_le_succ (insertNeighbor_size_le _ _ _))

private theorem readRow_add (a : WeightedArc) (table : NeighborTable) (i j : Nat) :
    j ∈ readRow (addNeighbors a table) i ↔
      (((a.tail = i ∧ a.head = j) ∨ (a.head = i ∧ a.tail = j)) ∧ 0 < a.capacity) ∨
        j ∈ readRow table i := by
  by_cases zero : a.capacity = 0
  · simp [addNeighbors,zero]
  · simp only [addNeighbors,if_neg zero,mem_readRow_insert]
    have positive := Nat.pos_of_ne_zero zero
    by_cases tail : a.tail = i <;> by_cases head : a.head = i <;>
      simp [tail,head,positive,or_assoc,or_left_comm]

private theorem readRow_grow (table : NeighborTable) (added : List WeightedArc) (i j : Nat) :
    j ∈ readRow (added.foldr addNeighbors table) i ↔
      (∃ a ∈ added, (a.tail = i ∧ a.head = j ∨ a.tail = j ∧ a.head = i) ∧ 0 < a.capacity) ∨
        j ∈ readRow table i := by
  induction added with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons,readRow_add,ih,List.mem_cons,exists_eq_or_imp]
    constructor
    · rintro (⟨ports,pos⟩ | h)
      · exact .inl (.inl ⟨ports.elim Or.inl (fun p => .inr p.symm),pos⟩)
      · exact h.elim (fun p => .inl (.inr p)) Or.inr
    · rintro ((⟨ports,pos⟩ | h) | h)
      · exact .inl ⟨ports.elim Or.inl (fun p => .inr p.symm),pos⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)

/-- A version of the ordered neighbor rows that directly shares unchanged trees with earlier versions. -/
structure PersistentNeighbors (arcs : List WeightedArc) where
  private table : NeighborTable
  private support : ∀ i j, j ∈ readRow table i ↔
    ∃ a ∈ arcs, (a.tail = i ∧ a.head = j ∨ a.tail = j ∧ a.head = i) ∧ 0 < a.capacity

def PersistentNeighbors.vertices (index : PersistentNeighbors arcs) (i : Nat) : List Nat :=
  (readRow index.table i).toList

def PersistentNeighbors.contains (index : PersistentNeighbors arcs) (i j : Nat) : Bool :=
  (readRow index.table i).contains j

def PersistentNeighbors.rowCount (index : PersistentNeighbors arcs) : Nat :=
  index.table.size

theorem PersistentNeighbors.mem_vertices (index : PersistentNeighbors arcs) (i j : Nat) :
    j ∈ index.vertices i ↔
      ∃ a ∈ arcs, (a.tail = i ∧ a.head = j ∨ a.tail = j ∧ a.head = i) ∧ 0 < a.capacity := by
  rw [vertices,TreeSet.mem_toList,index.support]

theorem PersistentNeighbors.contains_exact (index : PersistentNeighbors arcs) (i j : Nat) :
    index.contains i j = true ↔ j ∈ index.vertices i := by
  rw [vertices,TreeSet.mem_toList,TreeSet.mem_iff_contains]
  rfl

/-- The rows have precisely the reference solver's order, including before any residual flow. -/
def PersistentNeighbors.index (rows : PersistentNeighbors arcs) (n : Nat) (bounded : ∀ a ∈ arcs, a.bounded n) :
    Neighbors (Network.ofArcs n arcs) :=
  Network.arcNeighborsOf n arcs bounded rows.vertices
    (fun i => ((readRow rows.table i).ordered_toList).imp (fun h => Nat.compare_eq_lt.mp h))
    rows.mem_vertices

private def PersistentNeighbors.empty : PersistentNeighbors [] :=
  ⟨∅,fun i j => by simp [readRow]⟩

/-- Apply only the new incidences. No graph size or old arc list is consulted. -/
@[inline] def PersistentNeighbors.grow (old : PersistentNeighbors arcs) (added : List WeightedArc) :
    PersistentNeighbors (arcs++added) := by
  refine ⟨added.foldr addNeighbors old.table,?_⟩
  intro i j
  rw [readRow_grow,old.support]
  simp only [List.mem_append]
  constructor
  · rintro (⟨a,h,ports,pos⟩ | ⟨a,h,ports,pos⟩)
    · exact ⟨a,.inr h,ports,pos⟩
    · exact ⟨a,.inl h,ports,pos⟩
  · rintro ⟨a,h,ports,pos⟩
    exact h.elim (fun used => .inr ⟨a,used,ports,pos⟩) (fun used => .inl ⟨a,used,ports,pos⟩)

def PersistentNeighbors.ofArcs (arcs : List WeightedArc) : PersistentNeighbors arcs :=
  PersistentNeighbors.empty.grow arcs

/-- The same ordered rows serve two inventories with equal capacities, regardless of multiplicities. -/
@[inline] def PersistentNeighbors.rebaseNetwork {other : List WeightedArc} (rows : PersistentNeighbors arcs) (n : Nat)
    (bounded : ∀ a ∈ arcs, a.bounded n) (otherBounded : ∀ a ∈ other, a.bounded n)
    (same : Network.ofArcs n arcs = Network.ofArcs n other) : PersistentNeighbors other := by
  refine ⟨rows.table,?_⟩
  intro i j
  rw [rows.support,← Network.pairActive_ofArcs n arcs bounded,← Network.pairActive_ofArcs n other otherBounded,same]

theorem PersistentNeighbors.grow_rowCount (old : PersistentNeighbors arcs) (added : List WeightedArc) :
    (old.grow added).rowCount ≤ old.rowCount+2*added.length := by
  change (added.foldr addNeighbors old.table).size ≤ old.table.size+2*added.length
  induction added with
  | nil => simp
  | cons a rest ih =>
    have head := addNeighbors_size_le a (rest.foldr addNeighbors old.table)
    simp only [List.length_cons,List.foldr_cons] at *
    omega

theorem PersistentNeighbors.ofArcs_rowCount (arcs : List WeightedArc) :
    (ofArcs arcs).rowCount ≤ 2*arcs.length := by
  simpa [ofArcs,rowCount,empty] using PersistentNeighbors.empty.grow_rowCount arcs

/-- A row without positive added incidences is left untouched, even in a branched history. -/
theorem PersistentNeighbors.grow_untouched (old : PersistentNeighbors arcs) (added : List WeightedArc) (i : Nat)
    (untouched : ∀ a ∈ added, 0 < a.capacity → a.tail ≠ i ∧ a.head ≠ i) :
    (old.grow added).vertices i = old.vertices i := by
  suffices same : readRow (added.foldr addNeighbors old.table) i = readRow old.table i by
    exact congrArg TreeSet.toList same
  induction added with
  | nil => rfl
  | cons a rest ih =>
    have tail := ih (fun b used => untouched b (List.mem_cons_of_mem a used))
    by_cases zero : a.capacity = 0
    · simpa [addNeighbors,zero] using tail
    · obtain ⟨left,right⟩ := untouched a List.mem_cons_self (Nat.pos_of_ne_zero zero)
      simpa [addNeighbors,zero,readRow_insert_other _ left,readRow_insert_other _ right] using tail

private def eraseNeighbor (table : NeighborTable) (i j : Nat) : NeighborTable :=
  let row := (readRow table i).erase j
  if row.isEmpty then table.erase i else table.insert i row

private theorem mem_readRow_erase (table : NeighborTable) (i j k v : Nat) :
    v ∈ readRow (eraseNeighbor table i j) k ↔ v ∈ readRow table k ∧ ¬ (i = k ∧ j = v) := by
  unfold eraseNeighbor
  dsimp only
  by_cases same : i = k
  · subst k
    split
    · rename_i empty
      have absent : v ∉ (readRow table i).erase j := fun used => by
        have nonempty := TreeSet.isEmpty_eq_false_of_contains (TreeSet.mem_iff_contains.mp used)
        simp [empty] at nonempty
      simpa [readRow,TreeMap.getD_erase_self,TreeSet.mem_erase,compare_eq_iff_eq,and_comm] using absent
    · simp [readRow,TreeMap.getD_insert_self,TreeSet.mem_erase,compare_eq_iff_eq,and_comm]
  · split <;> simp [readRow,TreeMap.getD_erase,TreeMap.getD_insert,compare_eq_iff_eq,same]

/-- Restrict support at a single unordered pair, keeping other rows and entries shared. -/
@[inline] def PersistentNeighbors.restrictPair (old : PersistentNeighbors arcs) (u v : Nat) (drop : Bool)
    (retained : ∀ i j, (∃ a ∈ reduced, (a.tail = i ∧ a.head = j ∨ a.tail = j ∧ a.head = i) ∧ 0 < a.capacity) ↔
      (∃ a ∈ arcs, (a.tail = i ∧ a.head = j ∨ a.tail = j ∧ a.head = i) ∧ 0 < a.capacity) ∧
        ¬(drop = true ∧ ((u = i ∧ v = j) ∨ (v = i ∧ u = j)))) : PersistentNeighbors reduced := by
  refine ⟨if drop then eraseNeighbor (eraseNeighbor old.table u v) v u else old.table,?_⟩
  intro i j
  rw [retained,← old.support]
  cases drop <;> simp [mem_readRow_erase] <;> exact and_assoc

end CVLab.FiniteCapacityFlow
