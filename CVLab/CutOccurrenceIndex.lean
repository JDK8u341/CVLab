import CVLab.FiniteCapacityFlow
import Std.Data.TreeMap.Lemmas

namespace CVLab.FiniteCapacityFlow

open Std

/-- A persistent directory of all occurrences at one fixed capacity. The reference list stays suspended. -/
structure OccurrenceIndex (arcs : Unit → List WeightedArc) (weight : Nat) where
  count : Nat
  count_eq : count = (arcs ()).length
  buckets : TreeMap (Nat × Nat) (List Nat)
  exactAt : ∀ u v pos, pos ∈ buckets.getD (u,v) [] ↔ (arcs ())[pos]? = some ⟨u,v,weight⟩
  descending : ∀ u v, (buckets.getD (u,v) []).Pairwise (fun i j => j < i)

variable {arcs : Unit → List WeightedArc} {weight : Nat}

/-- Return an occurrence together with its certificate, without reading the reference list. -/
def OccurrenceIndex.lookup (index : OccurrenceIndex arcs weight) (u v : Nat) :
    Option {pos : Nat // (arcs ())[pos]? = some ⟨u,v,weight⟩} :=
  match found : (index.buckets.getD (u,v) []).head? with
  | none => none
  | some i => some ⟨i,(index.exactAt u v i).mp (List.mem_of_mem_head? (by simp [found]))⟩

theorem OccurrenceIndex.lookup_isSome (index : OccurrenceIndex arcs weight) (u v : Nat) :
    (index.lookup u v).isSome = true ↔ (⟨u,v,weight⟩ : WeightedArc) ∈ arcs () := by
  unfold lookup
  split
  · rename_i missing
    have empty := List.head?_eq_none_iff.mp missing
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    intro used
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp used
    have here := (index.exactAt u v i).mpr found
    simp [empty] at here
  · rename_i i found
    exact ⟨fun _ => List.mem_iff_getElem?.mpr ⟨i,(index.exactAt u v i).mp
      (List.mem_of_mem_head? (by simp [found]))⟩,fun _ => rfl⟩

theorem OccurrenceIndex.lookup_head (index : OccurrenceIndex arcs weight) (u v : Nat)
    {entry : {pos : Nat // (arcs ())[pos]? = some ⟨u,v,weight⟩}}
    (found : index.lookup u v = some entry) : (index.buckets.getD (u,v) []).head? = some entry.val := by
  unfold lookup at found
  split at found
  · contradiction
  · rename_i pos head
    exact head.trans (congrArg (some ∘ Subtype.val) (Option.some.inj found))

/-- At a matching pair the result is the greatest surviving ordinal. -/
theorem OccurrenceIndex.lookup_latest (index : OccurrenceIndex arcs weight) (u v : Nat)
    {entry : {pos : Nat // (arcs ())[pos]? = some ⟨u,v,weight⟩}}
    (found : index.lookup u v = some entry) (j : Nat) (matchesAt : (arcs ())[j]? = some ⟨u,v,weight⟩) :
    j ≤ entry.val := by
  obtain ⟨tail,shape⟩ := List.head?_eq_some_iff.mp (index.lookup_head u v found)
  have existing := (index.exactAt u v j).mpr matchesAt
  have order := index.descending u v
  rw [shape] at existing order
  rcases List.mem_cons.mp existing with rfl | earlier
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_cons.mp order).1 j earlier)

/-- Carry the directory across an equality of suspended inventories. -/
@[inline] def OccurrenceIndex.rebase (index : OccurrenceIndex arcs weight) {other : Unit → List WeightedArc}
    (same : arcs () = other ()) : OccurrenceIndex other weight :=
  ⟨index.count,index.count_eq.trans (congrArg List.length same),index.buckets,
    fun u v pos => by rw [← same]; exact index.exactAt u v pos,index.descending⟩

private def storeNext (buckets : TreeMap (Nat × Nat) (List Nat)) (weight pos : Nat) (arc : WeightedArc) :
    TreeMap (Nat × Nat) (List Nat) :=
  if arc.capacity = weight then
    buckets.insert (arc.tail,arc.head) (pos :: buckets.getD (arc.tail,arc.head) [])
  else buckets

private theorem storeNext_get (buckets : TreeMap (Nat × Nat) (List Nat)) (weight pos u v : Nat) (arc : WeightedArc) :
    (storeNext buckets weight pos arc).getD (u,v) [] =
      if arc = ⟨u,v,weight⟩ then pos :: buckets.getD (u,v) [] else buckets.getD (u,v) [] := by
  cases arc with
  | mk a b c =>
    by_cases left : a = u <;> by_cases right : b = v <;> by_cases capacity : c = weight <;>
      simp [storeNext,left,right,capacity,TreeMap.getD_insert,compare_eq_iff_eq,Prod.mk.injEq]

@[noinline] private def snoc (arcs : Unit → List WeightedArc) (arc : WeightedArc) (_ : Unit) : List WeightedArc :=
  arcs () ++ [arc]

@[inline] private def OccurrenceIndex.push (index : OccurrenceIndex arcs weight) (arc : WeightedArc) :
    OccurrenceIndex (snoc arcs arc) weight := by
  have before (u v j : Nat) (used : j ∈ index.buckets.getD (u,v) []) : j < index.count :=
    index.count_eq.symm ▸ (List.getElem?_eq_some_iff.mp ((index.exactAt u v j).mp used)).choose
  have absent (u v : Nat) : index.count ∉ index.buckets.getD (u,v) [] :=
    fun used => Nat.lt_irrefl _ (before u v _ used)
  refine ⟨index.count+1,by simp [snoc,index.count_eq],storeNext index.buckets weight index.count arc,?_,?_⟩
  · intro u v i
    rw [storeNext_get]
    by_cases prior : i < (arcs ()).length
    · have different : index.count ≠ i := by rw [index.count_eq]; omega
      dsimp only [snoc]
      rw [List.getElem?_append_left prior]
      split <;> simpa only [List.mem_cons,Ne.symm different,false_or] using index.exactAt u v i
    · have past : (arcs ())[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt prior)
      have missing : i ∉ index.buckets.getD (u,v) [] := by
        intro used
        have found := (index.exactAt u v i).mp used
        rw [past] at found
        contradiction
      by_cases endAt : i = index.count
      · subst i
        have read : (snoc arcs arc ())[index.count]? = some arc := by
          dsimp only [snoc]
          rw [index.count_eq,List.getElem?_concat_length]
        rw [read,Option.some.injEq]
        split <;> rename_i h <;> simp [h,absent]
      · have outside : (snoc arcs arc ()).length ≤ i := by
          have eq := index.count_eq
          simp only [snoc,List.length_append,List.length_singleton]
          omega
        rw [List.getElem?_eq_none outside]
        split <;> simp [endAt,missing]
  · intro u v
    rw [storeNext_get]
    split
    · exact List.pairwise_cons.mpr ⟨before u v,index.descending u v⟩
    · exact index.descending u v

private def appendArcs (arcs : Unit → List WeightedArc) (added : List WeightedArc) (_ : Unit) : List WeightedArc :=
  arcs () ++ added

/-- Assign successive ordinals to the batch and share the previously indexed buckets. -/
def OccurrenceIndex.extend {arcs : Unit → List WeightedArc} (index : OccurrenceIndex arcs weight) (extra : List WeightedArc) :
    OccurrenceIndex (appendArcs arcs extra) weight :=
  match extra with
  | [] => by
    have eq : arcs = appendArcs arcs [] := funext fun _ => by simp [appendArcs]
    exact eq ▸ index
  | a::rest => by
    let next := OccurrenceIndex.extend (arcs := snoc arcs a) (index.push a) rest
    have eq : appendArcs (snoc arcs a) rest = appendArcs arcs (a::rest) := funext fun _ => by
      simp [appendArcs,snoc,List.append_assoc]
    exact eq ▸ next
termination_by structural extra

theorem OccurrenceIndex.extend_count (index : OccurrenceIndex arcs weight) (extra : List WeightedArc) :
    (index.extend extra).count = index.count+extra.length := by
  rw [(index.extend extra).count_eq,index.count_eq]
  exact List.length_append

/-- Index a realized reference list once, including all parallel occurrences at the chosen weight. -/
def OccurrenceIndex.build (weight : Nat) (arcs : List WeightedArc) : OccurrenceIndex (fun _ => arcs) weight :=
  let empty : OccurrenceIndex (fun _ => []) weight := ⟨0,rfl,∅,by simp,by simp⟩
  empty.extend arcs

private def replaceBucket (buckets : TreeMap (Nat × Nat) (List Nat)) (key : Nat × Nat) (positions : List Nat) :
    TreeMap (Nat × Nat) (List Nat) :=
  match positions with
  | [] => buckets.erase key
  | _::_ => buckets.insert key positions

private theorem replaceBucket_get (buckets : TreeMap (Nat × Nat) (List Nat))
    (key query : Nat × Nat) (positions : List Nat) :
    (replaceBucket buckets key positions).getD query [] = if key = query then positions else buckets.getD query [] := by
  cases positions <;> simp [replaceBucket,TreeMap.getD_insert,TreeMap.getD_erase,compare_eq_iff_eq]

/-- Retire the newest indexed occurrence. Old ordinals and parallel occurrences remain available. -/
def OccurrenceIndex.retireHead (index : OccurrenceIndex arcs weight) (u v pos : Nat)
    (head : (index.buckets.getD (u,v) []).head? = some pos) (positive : 0 < weight) :
    OccurrenceIndex (fun _ => (arcs ()).set pos ⟨u,v,0⟩) weight := by
  let rest := (index.buckets.getD (u,v) []).tail
  have splitHead : index.buckets.getD (u,v) [] = pos::rest := by
    obtain ⟨tail,shape⟩ := List.head?_eq_some_iff.mp head
    simp [rest,shape]
  have notInTail : pos ∉ rest := by
    have valid := index.descending u v
    rw [splitHead] at valid
    exact fun here => Nat.lt_irrefl _ ((List.pairwise_cons.mp valid).1 _ here)
  have inside : pos < (arcs ()).length := by
    have here := List.mem_of_mem_head? (by simp [head] : pos ∈ (index.buckets.getD (u,v) []).head?)
    exact (List.getElem?_eq_some_iff.mp ((index.exactAt u v pos).mp here)).choose
  refine ⟨index.count,by simpa using index.count_eq,replaceBucket index.buckets (u,v) rest,?_,?_⟩
  · intro x y i
    rw [replaceBucket_get]
    by_cases equal : (u,v) = (x,y)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
      rw [if_pos rfl]
      by_cases same : i = pos
      · subst i
        simp [List.getElem?_set_self inside,notInTail,Nat.ne_of_gt positive,Ne.symm (Nat.ne_of_gt positive)]
      · rw [List.getElem?_set_ne (Ne.symm same),← index.exactAt,splitHead]
        simp [same]
    · rw [if_neg equal]
      by_cases same : i = pos
      · subst i
        have found : (arcs ())[pos]? = some ⟨u,v,weight⟩ := (index.exactAt u v pos).mp (splitHead ▸ List.mem_cons_self)
        rw [index.exactAt,found,List.getElem?_set_self inside]
        have different : ¬ (u = x ∧ v = y) := fun h => equal (Prod.ext h.1 h.2)
        simp [WeightedArc.mk.injEq,different,Ne.symm (Nat.ne_of_gt positive),and_assoc]
      · rw [List.getElem?_set_ne (Ne.symm same)]
        exact index.exactAt x y i
  · intro x y
    rw [replaceBucket_get]
    split
    · have valid := index.descending u v
      rw [splitHead] at valid
      exact (List.pairwise_cons.mp valid).2
    · exact index.descending x y

theorem OccurrenceIndex.retireHead_count (index : OccurrenceIndex arcs weight) (u v pos : Nat)
    (head : (index.buckets.getD (u,v) []).head? = some pos) (positive : 0 < weight) :
    (index.retireHead u v pos head positive).count = index.count := rfl

end CVLab.FiniteCapacityFlow
