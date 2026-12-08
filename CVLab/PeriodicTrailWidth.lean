import CVLab.PeriodicTrailCycle
import CVLab.MonotoneSearch

namespace CVLab.PeriodicColumns.TrailColumns

open FrontInverse (Span)
open TrailDistance (Query)

private inductive RightTest where
  | constant (value : Bool)
  | atLeast (cut : Nat)
  | exactly (position : Nat)

private def RightTest.read (test : RightTest) (right : Nat) : Bool :=
  match test with
  | .constant value => value
  | .atLeast cut => decide (cut ≤ right)
  | .exactly position => right == position

/-- Fix the clockwise distance from the starting hole. The other distance is unrestricted. -/
private def fixedLeft (query : Query) (left : Nat) : RightTest :=
  if query.trail then
    match query.age with
    | 0 => .constant false
    | n+1 =>
      match n%4 with
      | 0 => if n+1 < left then .atLeast (n+2)
        else if 0 < n ∧ left = n then .exactly n else .constant false
      | 1 => if left = n+1 then .atLeast (n+2)
        else if n+1 < left then .exactly (n+1) else .constant false
      | 2 => if n < left then .atLeast (n+1) else .constant false
      | _ => if left = n then .atLeast (n+2)
        else if left = n+1 then .exactly (n+1)
        else if n+1 < left then .exactly n else .constant false
  else if query.age < left then .atLeast (query.age+1) else .constant false

private theorem fixedLeft_exact (query : Query) (left right : Nat) :
    (fixedLeft query left).read right = query.readRun left right := by
  unfold fixedLeft Query.readRun
  split
  · cases query.age with
    | zero => rfl
    | succ n =>
      have phase : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
      rcases phase with h | h | h | h <;> simp only [TrailDistance.runRead,h] <;> repeat' split
      all_goals
        apply Bool.eq_iff_iff.mpr
        simp [RightTest.read] <;> omega
  · split <;> apply Bool.eq_iff_iff.mpr <;> simp [RightTest.read] <;> omega

private def RightTest.forbidden (test : RightTest) (left cap : Nat) (want : Bool) : List Span :=
  match test with
  | .constant value => if want == value then [] else [⟨left+1,cap⟩]
  | .atLeast cut =>
    if want then [⟨left+1,min cap (left+cut)⟩] else [⟨max (left+1) (left+cut),cap⟩]
  | .exactly position =>
    if want then [⟨left+1,min cap (left+position)⟩,⟨max (left+1) (left+position+1),cap⟩]
    else [⟨max (left+1) (left+position),min cap (left+position+1)⟩]

def Covered (spans : List Span) (width : Nat) : Prop := ∃ span ∈ spans, span.has width

private theorem covered_cons (head : Span) (tail : List Span) (width : Nat) :
    Covered (head::tail) width ↔ head.has width ∨ Covered tail width := by
  simp only [Covered,List.mem_cons,or_and_right,exists_or,exists_eq_left]

private theorem covered_nil (width : Nat) : ¬Covered [] width := by simp [Covered]

private theorem RightTest.forbidden_exact (test : RightTest) (left cap width : Nat) (want : Bool)
    (within : width < cap) :
    (∃ span ∈ test.forbidden left cap want, span.has width) ↔
      left < width ∧ test.read (width-left) ≠ want := by
  cases test with
  | constant value =>
    cases value <;> cases want <;> simp [RightTest.forbidden,RightTest.read,Span.has] <;> omega
  | atLeast cut =>
    cases want <;> simp [RightTest.forbidden,RightTest.read,Span.has,Nat.max_le,Nat.lt_min] <;> omega
  | exactly position =>
    change Covered ((RightTest.exactly position).forbidden left cap want) width ↔ _
    cases want <;>
      simp [RightTest.forbidden,RightTest.read,covered_cons,covered_nil,Span.has,Nat.max_le,Nat.lt_min] <;> omega

private theorem RightTest.forbidden_length (test : RightTest) (left cap : Nat) (want : Bool) :
    (test.forbidden left cap want).length ≤ 2 := by
  cases test with
  | constant value => cases value <;> cases want <;> simp [RightTest.forbidden]
  | atLeast cut => cases want <;> simp [RightTest.forbidden]
  | exactly position => cases want <;> simp [RightTest.forbidden]

private def badForProbe (start : Fin (p+1)) (probe : Probe) : List Span :=
  let left := clockwise start (residue p probe.column)
  let test := if left = 0 then RightTest.constant false else fixedLeft probe.query left
  (test.forbidden left (p+2) probe.query.live).filter fun span => decide (span.lo < span.hi)

private theorem badForProbe_exact (gap : Gap p) (probe : Probe) :
    (∃ span ∈ badForProbe gap.start probe, span.has gap.width) ↔
      ∃ value, gap.read probe = some value ∧ value ≠ probe.query.live := by
  let left := clockwise gap.start (residue p probe.column)
  let test := if left = 0 then RightTest.constant false else fixedLeft probe.query left
  have bound : gap.width < p+2 := Nat.lt_succ_of_le gap.width_bounds.2
  have same : ∀ span : Span, span.has gap.width → span.lo < span.hi := fun span hit => Nat.lt_of_le_of_lt hit.1 hit.2
  simp only [badForProbe,List.mem_filter,decide_eq_true_eq]
  rw [show (∃ span, (span ∈ test.forbidden left (p+2) probe.query.live ∧ span.lo < span.hi) ∧ span.has gap.width) ↔
    (∃ span ∈ test.forbidden left (p+2) probe.query.live, span.has gap.width) from
      ⟨fun ⟨span,used,atWidth⟩ => ⟨span,used.1,atWidth⟩,
        fun ⟨span,used,atWidth⟩ => ⟨span,⟨used,same span atWidth⟩,atWidth⟩⟩]
  rw [test.forbidden_exact left (p+2) gap.width probe.query.live bound]
  change (left < gap.width ∧ test.read (gap.width-left) ≠ probe.query.live) ↔
    ∃ value, (if left < gap.width then some (if left = 0 then false else probe.query.readRun left (gap.width-left))
      else none) = some value ∧ value ≠ probe.query.live
  by_cases covered : left < gap.width
  · simp only [covered,true_and,if_true,Option.some.injEq,exists_eq_left]
    by_cases atStart : left = 0
    · simp [test,atStart,RightTest.read]
    · simp [test,atStart,fixedLeft_exact]
  · simp [covered]

/-- All widths ruled out by the observations, at a particular starting residue. -/
def forbiddenWidths (start : Fin (p+1)) (probes : List Probe) : List Span := probes.flatMap (badForProbe start)

theorem forbiddenWidths_length (start : Fin (p+1)) (probes : List Probe) :
    (forbiddenWidths start probes).length ≤ 2*probes.length := by
  induction probes with
  | nil => simp [forbiddenWidths]
  | cons q rest ih =>
    let left := clockwise start (residue p q.column)
    let test := if left = 0 then RightTest.constant false else fixedLeft q.query left
    have atMostTwo : (badForProbe start q).length ≤ 2 :=
      Nat.le_trans (List.length_filter_le _ _) (test.forbidden_length left (p+2) q.query.live)
    simp only [forbiddenWidths,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

private theorem forbiddenWidths_proper (start : Fin (p+1)) (probes : List Probe) :
    ∀ span ∈ forbiddenWidths start probes, span.lo < span.hi := by
  intro span found
  obtain ⟨q,_,used⟩ := List.mem_flatMap.mp found
  exact of_decide_eq_true (List.mem_filter.mp used).2

theorem forbiddenWidths_exact (gap : Gap p) (probes : List Probe) :
    gap.accepts probes = true ↔ ¬∃ span ∈ forbiddenWidths gap.start probes, span.has gap.width := by
  simp only [Gap.accepts,List.all_eq_true,forbiddenWidths,List.mem_flatMap]
  constructor
  · rintro all ⟨span,⟨q,listed,used⟩,bad⟩
    obtain ⟨v,read,miss⟩ := (badForProbe_exact gap q).mp ⟨span,used,bad⟩
    have atQ := all q listed
    rw [read,beq_iff_eq] at atQ
    exact miss atQ
  · intro clear q listed
    cases read : gap.read q with
    | none => rfl
    | some v =>
      apply beq_iff_eq.mpr
      apply Classical.byContradiction
      intro wrong
      obtain ⟨span,used,bad⟩ := (badForProbe_exact gap q).mpr ⟨v,read,wrong⟩
      exact clear ⟨span,⟨q,listed,used⟩,bad⟩

private def mergeWidths (current : Span) : List Span → List Span
  | [] => [current]
  | next::rest =>
    if next.lo ≤ current.hi then mergeWidths ⟨current.lo,max current.hi next.hi⟩ rest
    else current :: mergeWidths next rest

private theorem mergeWidths_spec (current : Span) (rest : List Span) (proper : current.lo < current.hi)
    (properRest : ∀ s ∈ rest, s.lo < s.hi) (sorted : rest.Pairwise fun a b => a.lo ≤ b.lo)
    (lower : ∀ s ∈ rest, current.lo ≤ s.lo) :
    (∀ s ∈ mergeWidths current rest, current.lo ≤ s.lo ∧ s.lo < s.hi) ∧
    (mergeWidths current rest).Pairwise (fun a b => a.hi < b.lo) ∧
    (∀ w, Covered (mergeWidths current rest) w ↔ Covered (current::rest) w) := by
  induction rest generalizing current with
  | nil => simp [mergeWidths,proper]
  | cons next rest ih =>
    have properNext := properRest next List.mem_cons_self
    have properTail : ∀ s ∈ rest, s.lo < s.hi := fun s used => properRest s (List.mem_cons_of_mem _ used)
    have sortedTail := (List.pairwise_cons.mp sorted).2
    have nextAfter := lower next List.mem_cons_self
    by_cases overlap : next.lo ≤ current.hi
    · let joined : Span := ⟨current.lo,max current.hi next.hi⟩
      have properJoined : joined.lo < joined.hi := Nat.lt_of_lt_of_le proper (Nat.le_max_left _ _)
      obtain ⟨bounds,ordered,sem⟩ := ih joined properJoined properTail sortedTail
        (fun s used => lower s (List.mem_cons_of_mem _ used))
      have same (w : Nat) : joined.has w ↔ current.has w ∨ next.has w := by
        simp only [joined,Span.has]
        omega
      rw [mergeWidths,if_pos overlap]
      exact ⟨bounds,ordered,fun w => by rw [sem]; simp only [covered_cons,same,or_assoc]⟩
    · obtain ⟨bounds,ordered,sem⟩ := ih next properNext properTail sortedTail
        (fun s used => List.rel_of_pairwise_cons sorted used)
      rw [mergeWidths,if_neg overlap]
      refine ⟨?_,List.pairwise_cons.mpr ⟨?_,ordered⟩,?_⟩
      · intro s used
        rcases List.mem_cons.mp used with rfl | later
        · exact ⟨Nat.le_refl _,proper⟩
        · obtain ⟨after,valid⟩ := bounds s later
          exact ⟨Nat.le_trans nextAfter after,valid⟩
      · intro s used
        exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge overlap) (bounds s used).1
      · intro w
        simp only [covered_cons,sem]

private theorem mergeWidths_length (current : Span) (rest : List Span) :
    (mergeWidths current rest).length ≤ rest.length+1 := by
  induction rest generalizing current with
  | nil => simp [mergeWidths]
  | cons next rest ih =>
    unfold mergeWidths
    split
    · exact Nat.le_trans (ih _) (Nat.le_succ _)
    · simpa only [List.length_cons] using Nat.succ_le_succ (ih next)

private def mergeSorted : List Span → List Span
  | [] => []
  | first::rest => mergeWidths first rest

private theorem mergeSorted_spec (items : List Span) (sorted : items.Pairwise fun a b => a.lo ≤ b.lo)
    (valid : ∀ s ∈ items, s.lo < s.hi) :
    (∀ s ∈ mergeSorted items, s.lo < s.hi) ∧ (mergeSorted items).Pairwise (fun a b => a.hi < b.lo) ∧
      (∀ w, Covered (mergeSorted items) w ↔ Covered items w) := by
  cases items with
  | nil => exact ⟨by simp [mergeSorted],.nil,fun _ => Iff.rfl⟩
  | cons first rest =>
    have order := List.pairwise_cons.mp sorted
    obtain ⟨bounds,separated,sem⟩ := mergeWidths_spec first rest (valid first List.mem_cons_self)
      (fun s used => valid s (List.mem_cons_of_mem _ used)) order.2 order.1
    exact ⟨fun s used => (bounds s used).2,separated,sem⟩

private theorem mergeSorted_length (items : List Span) : (mergeSorted items).length ≤ items.length := by
  cases items with
  | nil => exact Nat.le_refl 0
  | cons first rest => exact mergeWidths_length first rest

private def normalizeWidths (spans : List Span) : List Span :=
  mergeSorted (spans.mergeSort (fun a b => decide (a.lo ≤ b.lo)))

private theorem normalizeWidths_spec (spans : List Span) (proper : ∀ s ∈ spans, s.lo < s.hi) :
    (∀ s ∈ normalizeWidths spans, s.lo < s.hi) ∧
    (normalizeWidths spans).Pairwise (fun a b => a.hi < b.lo) ∧
    (∀ w, Covered (normalizeWidths spans) w ↔ Covered spans w) := by
  let sorted := spans.mergeSort (fun a b => decide (a.lo ≤ b.lo))
  have ordering : sorted.Pairwise (fun a b : Span => a.lo ≤ b.lo) :=
    (List.sorted_mergeSort (fun _ _ _ => by simp; omega) (fun _ _ => by simp; omega) spans).imp of_decide_eq_true
  have membership (s : Span) : s ∈ sorted ↔ s ∈ spans := List.mem_mergeSort
  obtain ⟨valid,separated,sem⟩ := mergeSorted_spec sorted ordering (fun s used => proper s ((membership s).mp used))
  exact ⟨valid,separated,fun w => (sem w).trans (exists_congr fun s => and_congr_left fun _ => membership s)⟩

private theorem normalizeWidths_length (spans : List Span) : (normalizeWidths spans).length ≤ spans.length := by
  unfold normalizeWidths
  simpa using mergeSorted_length (spans.mergeSort (fun a b => decide (a.lo ≤ b.lo)))

/-- Disjoint forbidden width intervals in increasing order. The input list is used only in proofs. -/
structure WidthIntervals (input : List Span) where
  private spans : Array Span
  private proper : ∀ s ∈ spans.toList, s.lo < s.hi
  private separated : spans.toList.Pairwise (fun a b => a.hi < b.lo)
  private exactCover : ∀ w, Covered spans.toList w ↔ Covered input w

def WidthIntervals.prepare (input : List Span) (proper : ∀ s ∈ input, s.lo < s.hi) : WidthIntervals input :=
  let pieces := normalizeWidths input
  let spec := normalizeWidths_spec input proper
  ⟨pieces.toArray,by simpa using spec.1,by simpa using spec.2.1,by simpa using spec.2.2⟩

def WidthIntervals.size (index : WidthIntervals input) : Nat := index.spans.size

theorem WidthIntervals.prepare_size (input : List Span) (proper : ∀ s ∈ input, s.lo < s.hi) :
    (WidthIntervals.prepare input proper).size ≤ input.length := normalizeWidths_length input

abbrev WidthIndex (start : Fin (p+1)) (probes : List Probe) := WidthIntervals (forbiddenWidths start probes)

def WidthIndex.prepare (start : Fin (p+1)) (probes : List Probe) : WidthIndex start probes :=
  WidthIntervals.prepare _ (forbiddenWidths_proper start probes)

abbrev WidthIndex.size (index : WidthIndex start probes) : Nat := WidthIntervals.size index

theorem WidthIndex.prepare_size (start : Fin (p+1)) (probes : List Probe) :
    (WidthIndex.prepare start probes).size ≤ 2*probes.length :=
  Nat.le_trans (normalizeWidths_length _) (forbiddenWidths_length start probes)

private theorem WidthIntervals.lo_ordered (index : WidthIntervals input) :
    index.spans.toList.Pairwise (fun a b => decide (a.lo ≤ b.lo) = true) := by
  apply (List.pairwise_iff_getElem.mpr ?_)
  intro a b first second before
  have gap := List.pairwise_iff_getElem.mp index.separated a b first second before
  have proper := index.proper index.spans.toList[a] (List.getElem_mem first)
  exact decide_eq_true (by omega)

/-- Combine separately prepared batches by merging their sorted width intervals. -/
def WidthIntervals.append (a : WidthIntervals first) (b : WidthIntervals second) : WidthIntervals (first ++ second) :=
  let sorted := a.spans.toList.merge b.spans.toList (fun s t => decide (s.lo ≤ t.lo))
  have isSorted : sorted.Pairwise (fun s t => s.lo ≤ t.lo) :=
    (List.sorted_merge (fun _ _ _ => by simp; omega) (fun _ _ => by simp; omega) _ _ a.lo_ordered b.lo_ordered).imp
      of_decide_eq_true
  have valid : ∀ s ∈ sorted, s.lo < s.hi := fun s used => (List.mem_merge.mp used).elim (a.proper s) (b.proper s)
  let spec := mergeSorted_spec sorted isSorted valid
  ⟨(mergeSorted sorted).toArray,by simpa using spec.1,by simpa using spec.2.1,by
    intro width
    simp only [List.toList_toArray]
    rw [spec.2.2]
    have split (xs ys : List Span) : Covered (xs ++ ys) width ↔ Covered xs width ∨ Covered ys width := by
      simp only [Covered,List.mem_append,or_and_right,exists_or]
    simp only [sorted,Covered,List.mem_merge,or_and_right,exists_or]
    change Covered a.spans.toList width ∨ Covered b.spans.toList width ↔ Covered (first ++ second) width
    rw [a.exactCover,b.exactCover]
    exact (split first second).symm⟩

theorem WidthIntervals.append_size (a : WidthIntervals first) (b : WidthIntervals second) :
    (a.append b).size ≤ a.size+b.size := by
  simpa [WidthIntervals.append,WidthIntervals.size] using
    mergeSorted_length (a.spans.toList.merge b.spans.toList (fun s t => decide (s.lo ≤ t.lo)))

/-- Change the reference list without rebuilding the stored intervals. -/
def WidthIntervals.relabel (index : WidthIntervals first) (same : first = second) : WidthIntervals second :=
  ⟨index.spans,index.proper,index.separated,fun w => same ▸ index.exactCover w⟩

@[simp] theorem WidthIntervals.relabel_size (index : WidthIntervals first) (same : first = second) :
    (index.relabel same).size = index.size := rfl

def WidthIndex.append (a : WidthIndex start first) (b : WidthIndex start second) : WidthIndex start (first ++ second) :=
  (WidthIntervals.append a b).relabel (by simp [forbiddenWidths,List.flatMap_append])

theorem WidthIndex.append_size (a : WidthIndex start first) (b : WidthIndex start second) :
    (a.append b).size ≤ a.size+b.size := by
  simpa only [WidthIndex.append,WidthIndex.size,WidthIntervals.relabel_size] using WidthIntervals.append_size a b

private theorem WidthIntervals.ordered (index : WidthIntervals input) (a b : Nat) (before : a < b) (within : b < index.size) :
    (index.spans[a]'(Nat.lt_trans before within)).hi < index.spans[b].lo := by
  have order := List.pairwise_iff_getElem.mp index.separated a b
    (by have bound : a < index.spans.size := Nat.lt_trans before within; simpa using bound)
    (by have bound : b < index.spans.size := within; simpa using bound) before
  simpa using order

private def WidthIntervals.after (index : WidthIntervals input) (width i : Nat) : Bool :=
  if h : i < index.spans.size then decide (width < index.spans[i].hi) else true

private theorem WidthIntervals.after_mono (index : WidthIntervals input) (width a b : Nat)
    (increasing : a ≤ b) (hit : index.after width a = true) : index.after width b = true := by
  by_cases last : b < index.spans.size
  · by_cases same : a = b
    · simpa [same] using hit
    · have first : a < index.spans.size := by omega
      have order := index.ordered a b (by omega) last
      have proper := index.proper index.spans[b] (List.getElem_mem (l := index.spans.toList) (by simpa using last))
      simp only [WidthIntervals.after,dif_pos first,decide_eq_true_eq] at hit
      simp only [WidthIntervals.after,dif_pos last,decide_eq_true_eq]
      omega
  · simp [WidthIntervals.after,last]

private def WidthIntervals.search (index : WidthIntervals input) (width : Nat) : MonotoneSearch.Result :=
  MonotoneSearch.search (index.after width) 0 index.spans.size

/-- Test a width and report the number of binary-search comparisons. -/
def WidthIntervals.read (index : WidthIntervals input) (width : Nat) : Bool × Nat :=
  let result := index.search width
  let blocked := if h : result.index < index.spans.size then decide (index.spans[result.index].lo ≤ width) else false
  (!blocked,result.comparisons)

theorem WidthIntervals.read_comparisons (index : WidthIntervals input) (width : Nat) :
    (index.read width).2 ≤ index.size.log2+1 := by
  apply MonotoneSearch.comparison_bound
  change index.size-0 < 2^(index.size.log2+1)
  by_cases empty : index.size = 0
  · simp [empty]
  · simpa using (Nat.log2_lt empty).mp (Nat.lt_succ_self _)

theorem WidthIntervals.read_exact (index : WidthIntervals input) (width : Nat) :
    (index.read width).1 = true ↔ ¬Covered input width := by
  let j := (index.search width).index
  have split := MonotoneSearch.search_spec (index.after width) (index.after_mono width) 0 index.spans.size (Nat.zero_le _)
  change 0 ≤ j ∧ j ≤ index.spans.size ∧ _ at split
  have preceding (i : Nat) (inRange : i < index.spans.size) (before : i < j) : index.spans[i].hi ≤ width := by
    have off := split.2.2.1 i (Nat.zero_le _) before
    simpa [WidthIntervals.after,inRange] using off
  rw [← index.exactCover width]
  change (!(if inRange : j < index.spans.size then decide (index.spans[j].lo ≤ width) else false)) = true ↔
    ¬Covered index.spans.toList width
  by_cases inRange : j < index.spans.size
  · rw [dif_pos inRange,Bool.not_eq_true',decide_eq_false_iff_not]
    have beforeEnd : width < index.spans[j].hi := by
      have yes := split.2.2.2 j (Nat.le_refl _) inRange
      simpa [WidthIntervals.after,inRange] using yes
    constructor
    · intro no ⟨span,used,here⟩
      obtain ⟨i,bound,rfl⟩ := List.mem_iff_getElem.mp used
      have iFits : i < index.spans.size := by simpa using bound
      have whereAt : index.spans[i] = index.spans.toList[i] := (Array.getElem_toList iFits).symm
      rw [← whereAt] at here
      by_cases earlier : i < j
      · exact Nat.not_lt_of_ge (preceding i iFits earlier) here.2
      · by_cases same : i = j
        · subst i
          exact no here.1
        · have later := index.ordered j i (by omega) iFits
          have starts := here.1
          omega
    · intro no hit
      apply no
      exact ⟨index.spans[j],List.getElem_mem (l := index.spans.toList) (by simpa using inRange),⟨hit,beforeEnd⟩⟩
  · simp only [dif_neg inRange,Bool.not_false,true_iff]
    intro ⟨span,used,here⟩
    obtain ⟨i,bound,rfl⟩ := List.mem_iff_getElem.mp used
    have iFits : i < index.spans.size := by simpa using bound
    rw [Array.getElem_toList iFits] at here
    exact Nat.not_lt_of_ge (preceding i iFits (by omega)) here.2

abbrev WidthIndex.read (index : WidthIndex start probes) (width : Nat) : Bool × Nat := WidthIntervals.read index width

theorem WidthIndex.read_comparisons (index : WidthIndex start probes) (width : Nat) :
    (index.read width).2 ≤ index.size.log2+1 := WidthIntervals.read_comparisons index width

theorem WidthIndex.read_exact (index : WidthIndex start probes) (width : Nat) :
    (index.read width).1 = true ↔ ¬ ∃ span ∈ forbiddenWidths start probes, span.has width :=
  WidthIntervals.read_exact index width

def WidthIndex.compatible {start : Fin (p+1)} (index : WidthIndex start probes) (stop : Fin (p+1)) : Bool :=
  (index.read (Gap.mk start stop).width).1

theorem WidthIndex.compatible_exact {start : Fin (p+1)} (index : WidthIndex start probes) (stop : Fin (p+1)) :
    index.compatible stop = TrailColumns.compatible probes start stop := by
  apply Bool.eq_iff_iff.mpr
  exact (index.read_exact _).trans (forbiddenWidths_exact ⟨start,stop⟩ probes).symm

theorem WidthIndex.append_compatible {start : Fin (p+1)} (a : WidthIndex start first) (b : WidthIndex start second)
    (stop : Fin (p+1)) : (a.append b).compatible stop = (a.compatible stop && b.compatible stop) := by
  rw [WidthIndex.compatible_exact (a.append b) stop,WidthIndex.compatible_exact a stop,WidthIndex.compatible_exact b stop]
  exact (Gap.mk start stop).accepts_append first second

theorem WidthIndex.append_assoc_read {start : Fin (p+1)} (a : WidthIndex start first) (b : WidthIndex start second)
    (c : WidthIndex start third) (stop : Fin (p+1)) :
    ((a.append b).append c).compatible stop = (a.append (b.append c)).compatible stop := by
  rw [append_compatible (a.append b) c stop,append_compatible a b stop,
    append_compatible a (b.append c) stop,append_compatible b c stop,Bool.and_assoc]

open OrderedRangeFold (Interval)

private def lastRange (lo hi : Nat) : List Interval := if lo < hi then [⟨lo,hi⟩] else []

private def complement (cursor cap : Nat) : List Span → List Interval
  | [] => lastRange cursor cap
  | stop::rest =>
    if cap ≤ stop.lo then lastRange cursor cap
    else lastRange cursor stop.lo ++ complement (max cursor stop.hi) cap rest

private theorem lastRange_contains (lo hi w : Nat) :
    (lastRange lo hi).any (·.contains w) = true ↔ lo ≤ w ∧ w < hi := by
  unfold lastRange
  split <;> simp [Interval.contains] <;> omega

private theorem lastRange_separated (lo hi : Nat) : (lastRange lo hi).Pairwise (fun a b => a.hi ≤ b.lo) := by
  unfold lastRange
  split <;> simp

private theorem lastRange_edges (lo hi : Nat) (span : Interval) (used : span ∈ lastRange lo hi) :
    span.lo = lo ∧ span.hi = hi := by
  unfold lastRange at used
  split at used <;> simp_all

private theorem complement_order (cursor cap : Nat) (stops : List Span) (proper : ∀ s ∈ stops, s.lo < s.hi) :
    (complement cursor cap stops).Pairwise (fun a b => a.hi ≤ b.lo) ∧
      ∀ span ∈ complement cursor cap stops, cursor ≤ span.lo := by
  induction stops generalizing cursor with
  | nil =>
    exact ⟨lastRange_separated _ _,fun a used => Nat.le_of_eq (lastRange_edges _ _ a used).1.symm⟩
  | cons stop rest ih =>
    have valid := proper stop List.mem_cons_self
    have ⟨tailOrd,tailStart⟩ := ih (max cursor stop.hi) (fun s used => proper s (List.mem_cons_of_mem _ used))
    by_cases far : cap ≤ stop.lo
    · simp only [complement,if_pos far]
      exact ⟨lastRange_separated _ _,fun a used => Nat.le_of_eq (lastRange_edges _ _ a used).1.symm⟩
    · simp only [complement,if_neg far,List.pairwise_append]
      refine ⟨⟨lastRange_separated _ _,tailOrd,?_⟩,?_⟩
      · intro a inA b inB
        have first := (lastRange_edges _ _ a inA).2
        have last := tailStart b inB
        omega
      · intro a seen
        rcases List.mem_append.mp seen with first | last
        · exact Nat.le_of_eq (lastRange_edges _ _ a first).1.symm
        · exact Nat.le_trans (Nat.le_max_left ..) (tailStart a last)

private theorem complement_exact (cursor cap : Nat) (stops : List Span) (proper : ∀ s ∈ stops, s.lo < s.hi)
    (sorted : stops.Pairwise (fun a b => a.hi < b.lo)) (w : Nat) :
    (complement cursor cap stops).any (·.contains w) = true ↔ cursor ≤ w ∧ w < cap ∧ ¬Covered stops w := by
  induction stops generalizing cursor with
  | nil => rw [complement,lastRange_contains]; exact ⟨fun h => ⟨h.1,h.2,covered_nil _⟩,fun h => ⟨h.1,h.2.1⟩⟩
  | cons stop rest ih =>
    have valid := proper stop List.mem_cons_self
    have first (s : Span) (used : s ∈ rest) : stop.lo ≤ s.lo := by
      have h := List.rel_of_pairwise_cons sorted used
      omega
    have before (h : w < stop.lo) : ¬ Covered rest w := by
      intro ⟨s,used,hit⟩
      exact Nat.not_lt_of_ge (Nat.le_trans (first s used) hit.1) h
    by_cases far : cap ≤ stop.lo
    · simp only [complement,if_pos far,lastRange_contains,covered_cons,Span.has]
      constructor
      · rintro ⟨lo,hi⟩
        exact ⟨lo,hi,fun bad => bad.elim (fun hit => by omega) (before (by omega))⟩
      · exact fun ⟨lo,hi,_⟩ => ⟨lo,hi⟩
    · have refineTail := ih (max cursor stop.hi) (fun s used => proper s (List.mem_cons_of_mem _ used))
        (List.pairwise_cons.mp sorted).2
      simp only [complement,if_neg far,List.any_append,Bool.or_eq_true,lastRange_contains,refineTail,covered_cons,Span.has]
      constructor
      · rintro (⟨lo,hi⟩ | ⟨lo,hi,clear⟩)
        · exact ⟨lo,by omega,fun bad => bad.elim (fun hit => by omega) (before hi)⟩
        · exact ⟨by omega,hi,fun bad => bad.elim (fun hit => by omega) clear⟩
      · rintro ⟨lo,hi,clear⟩
        by_cases earlier : w < stop.lo
        · exact .inl ⟨lo,earlier⟩
        · have later : stop.hi ≤ w := by
            by_cases fits : stop.hi ≤ w
            · exact fits
            · exact (clear (.inl ⟨by omega,by omega⟩)).elim
          exact .inr ⟨Nat.max_le.mpr ⟨lo,later⟩,hi,fun bad => clear (.inr bad)⟩

private theorem complement_length (cursor cap : Nat) (stops : List Span) :
    (complement cursor cap stops).length ≤ stops.length+1 := by
  have one (a b : Nat) : (lastRange a b).length ≤ 1 := by unfold lastRange; split <;> simp
  induction stops generalizing cursor with
  | nil => exact one ..
  | cons stop rest ih =>
    by_cases far : cap ≤ stop.lo
    · simpa only [complement,if_pos far] using Nat.le_trans (one cursor cap) (by omega : 1 ≤ (stop::rest).length+1)
    · have tail := ih (max cursor stop.hi)
      have head := one cursor stop.lo
      simp only [complement,if_neg far,List.length_append,List.length_cons]
      omega

/-- Forward arcs use ordinary residue order, so allowed lengths translate into contiguous endpoint ranges. -/
def WidthIntervals.forwardRanges (index : WidthIntervals input) (start : Fin (p+1)) : List Interval :=
  (complement 1 (p+1) index.spans.toList).map fun span => ⟨start.val+span.lo,start.val+span.hi⟩

theorem WidthIntervals.forwardRanges_length (index : WidthIntervals input) (start : Fin (p+1)) :
    (index.forwardRanges start).length ≤ index.size+1 := by
  simpa [WidthIntervals.forwardRanges,WidthIntervals.size] using complement_length 1 (p+1) index.spans.toList

theorem WidthIntervals.forwardRanges_ordered (index : WidthIntervals input) (start : Fin (p+1)) :
    (index.forwardRanges start).Pairwise (fun a b => a.hi ≤ b.lo) :=
  (complement_order 1 (p+1) index.spans.toList index.proper).1.map _ (fun _ _ h => Nat.add_le_add_left h _)

theorem WidthIntervals.forwardRanges_exact (index : WidthIntervals input) (start stop : Fin (p+1))
    (forward : start.val < stop.val) : (index.forwardRanges start).any (·.contains stop.val) = (index.read (Gap.mk start stop).width).1 := by
  let width := stop.val-start.val
  have widthEq : (Gap.mk start stop).width = width := by
    have unequal : start ≠ stop := fun same => Nat.ne_of_lt forward (congrArg Fin.val same)
    simp [Gap.width,clockwise,unequal,Nat.le_of_lt forward,width]
  have domain : 1 ≤ width ∧ width < p+1 := by have bound := stop.isLt; dsimp [width]; omega
  apply Bool.eq_iff_iff.mpr
  rw [widthEq,index.read_exact,← index.exactCover width]
  have views : ∀ s : Interval,
      (Interval.mk (start.val+s.lo) (start.val+s.hi)).contains stop.val = s.contains width := by
    intro s
    apply Bool.eq_iff_iff.mpr
    simp only [Interval.contains,decide_eq_true_eq,width]
    omega
  rw [WidthIntervals.forwardRanges,List.any_map]
  simp only [Function.comp_def,views,complement_exact _ _ _ index.proper index.separated,domain,true_and]

abbrev WidthIndex.forwardRanges {start : Fin (p+1)} (index : WidthIndex start probes) : List Interval :=
  WidthIntervals.forwardRanges index start

theorem WidthIndex.forwardRanges_length {start : Fin (p+1)} (index : WidthIndex start probes) :
    (WidthIndex.forwardRanges index).length ≤ index.size+1 := WidthIntervals.forwardRanges_length index start

theorem WidthIndex.forwardRanges_ordered {start : Fin (p+1)} (index : WidthIndex start probes) :
    (WidthIndex.forwardRanges index).Pairwise (fun a b => a.hi ≤ b.lo) := WidthIntervals.forwardRanges_ordered index start

theorem WidthIndex.forwardRanges_exact {start : Fin (p+1)} (index : WidthIndex start probes) (stop : Fin (p+1))
    (forward : start.val < stop.val) : (WidthIndex.forwardRanges index).any (·.contains stop.val) = index.compatible stop :=
  WidthIntervals.forwardRanges_exact index start stop forward

private def prepareRows (pool : Array (Fin (p+1))) (probes : List Probe) :
    Vector (Σ start : Fin (p+1), WidthIndex start probes) pool.size :=
  Vector.ofFn fun i => ⟨pool[i.val],WidthIndex.prepare pool[i.val] probes⟩

private theorem prepareRows_exact (pool : Array (Fin (p+1))) (probes : List Probe) (i j : Fin pool.size) :
    (prepareRows pool probes)[i.val].2.compatible pool[j.val] = compatible probes pool[i.val] pool[j.val] := by
  rw [prepareRows,Vector.getElem_ofFn]
  exact WidthIndex.compatible_exact _ _

private theorem prepareRows_start (pool : Array (Fin (p+1))) (probes : List Probe) (i : Fin pool.size) :
    (prepareRows pool probes)[i.val].1 = pool[i.val] := by
  rw [prepareRows,Vector.getElem_ofFn]

private def solveFromWidths (pool : Array (Fin (p+1))) (probes : List Probe) (cache : Bool) : Option (List (Fin (p+1))) :=
  let rows := prepareRows pool probes
  let edge (i j : Fin pool.size) := rows[i.val].2.compatible pool[j.val]
  if cache then OrderedCycles.solveIndexedCached pool edge else OrderedCycles.solveIndexed pool edge

private theorem solveFromWidths_exact (pool : Array (Fin (p+1))) (probes : List Probe) (cache : Bool) :
    solveFromWidths pool probes cache = OrderedCycles.solveCached (compatible probes) pool := by
  cases cache <;> simp only [solveFromWidths,OrderedCycles.solveIndexedCached_exact,
    Bool.false_eq_true,if_false,if_true,OrderedCycles.solveCached_eq_indexed] <;>
    exact OrderedCycles.solveIndexed_congr _ _ _ (prepareRows_exact pool probes)

/-- Compile compatibility once per start. Set `cache` to materialize the resulting edge bits. -/
def solveHolesByWidth (p : Nat) (probes : List Probe) (cache : Bool := false) : Option (List (Fin (p+1))) :=
  if check p probes [] then some [] else solveFromWidths (candidates p probes).toArray probes cache

theorem solveHolesByWidth_exact (p : Nat) (probes : List Probe) (cache : Bool) :
    solveHolesByWidth p probes cache = solveHoles p probes := by
  simp only [solveHolesByWidth,solveHoles,solveFromWidths_exact]

def compileByWidth (p : Nat) (origin : Int) (probes : List Probe) (cache : Bool := false) : Option (FrontProgram p) :=
  (solveHolesByWidth p probes cache).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compileByWidth_exact (p : Nat) (origin : Int) (probes : List Probe) (cache : Bool) :
    compileByWidth p origin probes cache = compile p origin probes := by
  simp only [compileByWidth,solveHolesByWidth_exact,compile]

private def forwardOfRows {pool : Array (Fin (p+1))} {probes : List Probe}
    (rows : Vector (Σ start : Fin (p+1), WidthIndex start probes) pool.size) : Vector (List Interval) pool.size :=
  Vector.ofFn fun i => WidthIndex.forwardRanges rows[i.val].2

private theorem forwardOfRows_get {pool : Array (Fin (p+1))} {probes : List Probe}
    (rows : Vector (Σ start : Fin (p+1), WidthIndex start probes) pool.size) (i : Fin pool.size) :
    (forwardOfRows (pool := pool) rows)[i.val] = WidthIndex.forwardRanges rows[i.val].2 := by
  unfold forwardOfRows
  rw [Vector.getElem_ofFn]

private def solveFromRanges (pool : Array (Fin (p+1))) (probes : List Probe) : Option (List (Fin (p+1))) :=
  let rows := prepareRows pool probes
  let forwards := forwardOfRows (pool := pool) rows
  OrderedCycles.solveIndexedByRanges pool Fin.val (fun i j => rows[i.val].2.compatible pool[j.val])
    (fun i => forwards[i.val])

private theorem solveFromRanges_exact (pool : Array (Fin (p+1))) (probes : List Probe)
    (ordered : pool.toList.Pairwise (fun a b => a.val < b.val)) :
    solveFromRanges pool probes = OrderedCycles.solveCached (compatible probes) pool := by
  simp only [solveFromRanges,OrderedCycles.solveCached_eq_indexed]
  rw [OrderedCycles.solveIndexedByRanges_exact _ _ _ _ ordered]
  · exact OrderedCycles.solveIndexed_congr _ _ _ (prepareRows_exact pool probes)
  · intro i
    rw [forwardOfRows_get]
    exact WidthIndex.forwardRanges_ordered _
  · intro i j forward
    rw [forwardOfRows_get]
    exact WidthIndex.forwardRanges_exact _ _ (by rw [prepareRows_start]; exact forward)

/-- Compute the same stable optimum by taking minima over whole ranges of forward successors. -/
def solveHolesByRanges (p : Nat) (probes : List Probe) : Option (List (Fin (p+1))) :=
  if check p probes [] then some [] else solveFromRanges (candidates p probes).toArray probes

theorem solveHolesByRanges_exact (p : Nat) (probes : List Probe) : solveHolesByRanges p probes = solveHoles p probes := by
  have order : (candidates p probes).toArray.toList.Pairwise (fun a b => a.val < b.val) := by
    simpa using candidates_ordered p probes
  simp only [solveHolesByRanges,solveHoles,solveFromRanges_exact _ _ order]

def compileByRanges (p : Nat) (origin : Int) (probes : List Probe) : Option (FrontProgram p) :=
  (solveHolesByRanges p probes).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compileByRanges_exact (p : Nat) (origin : Int) (probes : List Probe) :
    compileByRanges p origin probes = compile p origin probes := by
  simp only [compileByRanges,solveHolesByRanges_exact,compile]

end CVLab.PeriodicColumns.TrailColumns
