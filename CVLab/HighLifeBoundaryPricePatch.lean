import CVLab.HighLifeBoundaryJoinOptimal
import CVLab.IntervalDistinctPair
import CVLab.IntervalMarkCounts

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

namespace SourceMemo

variable {α : Type u} [Ord α] [Std.TransOrd α] {read : α → Bool}

theorem cachedTrue_of_present (memo : SourceMemo read) (key : α) (known : memo.contains key = true) :
    memo.cachedTrue key = read key := by
  cases hit : memo.lookup key with
  | none =>
    have absent := (memo.lookup_none key).mp hit
    rw [known] at absent
    contradiction
  | some value => simpa only [cachedTrue,hit] using value.property

theorem cachedPossible_of_present (memo : SourceMemo read) (key : α) (known : memo.contains key = true) :
    memo.cachedPossible key = read key := by
  cases hit : memo.lookup key with
  | none =>
    have absent := (memo.lookup_none key).mp hit
    rw [known] at absent
    contradiction
  | some value => simpa only [cachedPossible,hit] using value.property

theorem cachedTrue_of_absent (memo : SourceMemo read) (key : α) (cold : memo.contains key = false) :
    memo.cachedTrue key = false := by
  simp only [cachedTrue,(memo.lookup_none key).mpr cold]

theorem cachedPossible_of_absent (memo : SourceMemo read) (key : α) (cold : memo.contains key = false) :
    memo.cachedPossible key = true := by
  simp only [cachedPossible,(memo.lookup_none key).mpr cold]

theorem cachedReads_agree (before after : SourceMemo read) (key : α)
    (unchanged : before.contains key = after.contains key) :
    before.cachedTrue key = after.cachedTrue key ∧ before.cachedPossible key = after.cachedPossible key := by
  cases first : before.contains key with
  | false =>
    have last := unchanged ▸ first
    rw [before.cachedTrue_of_absent key first,after.cachedTrue_of_absent key last,
      before.cachedPossible_of_absent key first,after.cachedPossible_of_absent key last]
    exact ⟨rfl,rfl⟩
  | true =>
    have last := unchanged ▸ first
    rw [before.cachedTrue_of_present key first,after.cachedTrue_of_present key last,
      before.cachedPossible_of_present key first,after.cachedPossible_of_present key last]
    exact ⟨rfl,rfl⟩

variable [Std.LawfulEqOrd α]

theorem singleton_other (memo : SourceMemo read) (selected key : α) (other : key ≠ selected) :
    let next := (memo.batch [selected]).next
    memo.cachedTrue key = next.cachedTrue key ∧ memo.cachedPossible key = next.cachedPossible key := by
  let next := (memo.batch [selected]).next
  have known := (memo.batch [selected]).membership key
  simp only [List.mem_singleton,other,or_false] at known
  exact memo.cachedReads_agree next key (Bool.eq_iff_iff.mpr known.symm)

theorem singleton_lower_same (memo : SourceMemo read) (key : α) (answer : read key = false) :
    (memo.batch [key]).next.cachedTrue = memo.cachedTrue := by
  funext other
  by_cases same : other = key
  · subst other
    let next := (memo.batch [key]).next
    have present : next.contains key = true := ((memo.batch [key]).membership key).mpr (.inr (by simp))
    rw [next.cachedTrue_of_present key present,answer]
    cases known : memo.contains key with
    | false => exact (memo.cachedTrue_of_absent key known).symm
    | true => exact ((memo.cachedTrue_of_present key known).trans answer).symm
  · exact (memo.singleton_other key other same).1.symm

theorem singleton_upper_same (memo : SourceMemo read) (key : α) (answer : read key = true) :
    (memo.batch [key]).next.cachedPossible = memo.cachedPossible := by
  funext other
  by_cases same : other = key
  · subst other
    let next := (memo.batch [key]).next
    have present : next.contains key = true := ((memo.batch [key]).membership key).mpr (.inr (by simp))
    rw [next.cachedPossible_of_present key present,answer]
    cases known : memo.contains key with
    | false => exact (memo.cachedPossible_of_absent key known).symm
    | true => exact ((memo.cachedPossible_of_present key known).trans answer).symm
  · exact (memo.singleton_other key other same).2.symm

end SourceMemo

namespace JoinPlan

variable {k slots : Nat} {base : ClosedView k} {classify : Fin k → Nat}
variable {leaves : Vector (Leaf base) slots}

private theorem mem_slice_index (leaves : Vector (Leaf base) slots) {item : Leaf base}
    {start width : Nat} (fits : start+width ≤ slots) :
    item ∈ slice leaves.toList start width ↔
      ∃ i : Fin slots, start ≤ i.val ∧ i.val < start+width ∧ leaves.get i = item := by
  simp only [slice,List.mem_iff_getElem,List.length_take,List.length_drop,Vector.length_toList]
  constructor
  · rintro ⟨i,hi,entry⟩
    have both := (Nat.lt_min.mp hi)
    exact ⟨⟨start+i,by omega⟩,by change start ≤ start+i; omega,by change start+i < _; omega,by
      simpa only [List.getElem_take,List.getElem_drop,Vector.getElem_toList] using entry⟩
  · rintro ⟨i,lo,hi,entry⟩
    let j := i.val-start
    have same : start+j = i.val := by dsimp [j]; omega
    refine ⟨j,Nat.lt_min.mpr ⟨by dsimp [j]; omega,by have := i.isLt; dsimp [j]; omega⟩,?_⟩
    simpa only [List.getElem_take,List.getElem_drop,Vector.getElem_toList,same] using entry

private def endAt (leaves : Vector (Leaf base) slots) (x : Fin k) (i : Nat) : Bool :=
  if fits : i < slots then (leaves.get ⟨i,fits⟩).endpoints.ends.contains x else false

private def startAt (leaves : Vector (Leaf base) slots) (x : Fin k) (i : Nat) : Bool :=
  if fits : i < slots then (leaves.get ⟨i,fits⟩).endpoints.starts.contains x else false

private theorem mem_span_end (leaves : Vector (Leaf base) slots) (x : Fin k) {start width : Nat}
    (fits : start+width ≤ slots) :
    x ∈ (summarize (slice leaves.toList start width)).ends ↔
      ∃ i, start ≤ i ∧ i < start+width ∧ endAt leaves x i = true := by
  simp only [summarize,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem,
    List.mem_flatMap,mem_slice_index leaves fits]
  constructor
  · rintro ⟨_,⟨i,lo,hi,rfl⟩,seen⟩
    exact ⟨i.val,lo,hi,by simpa only [endAt,i.isLt,dif_pos,List.contains_iff_mem] using seen⟩
  · rintro ⟨i,lo,hi,seen⟩
    have valid : i < slots := by omega
    exact ⟨leaves.get ⟨i,valid⟩,⟨⟨i,valid⟩,lo,hi,rfl⟩,by
      simpa only [endAt,valid,dif_pos,List.contains_iff_mem] using seen⟩

private theorem mem_span_start (leaves : Vector (Leaf base) slots) (x : Fin k) {start width : Nat}
    (fits : start+width ≤ slots) :
    x ∈ (summarize (slice leaves.toList start width)).starts ↔
      ∃ i, start ≤ i ∧ i < start+width ∧ startAt leaves x i = true := by
  simp only [summarize,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem,
    List.mem_flatMap,mem_slice_index leaves fits]
  constructor
  · rintro ⟨_,⟨i,lo,hi,rfl⟩,seen⟩
    exact ⟨i.val,lo,hi,by simpa only [startAt,i.isLt,dif_pos,List.contains_iff_mem] using seen⟩
  · rintro ⟨i,lo,hi,seen⟩
    have valid : i < slots := by omega
    exact ⟨leaves.get ⟨i,valid⟩,⟨⟨i,valid⟩,lo,hi,rfl⟩,by
      simpa only [startAt,valid,dif_pos,List.contains_iff_mem] using seen⟩

/-- Mark the slots that supply both roles for the same ordered key. -/
def keyMark (leaves : Vector (Leaf base) slots) (key : Edge k) (slot : Nat) : Bool :=
  endAt leaves key.1 slot && startAt leaves key.2 slot

theorem SpanProbeTable.mark_contains_endpoints (table : SpanProbeTable leaves classify) (key : Edge k)
    {s w : Nat} (fits : s+w ≤ slots) (positive : 0 < IntervalMarkCounts.count (keyMark leaves key) s w) :
    (table.directory s w).ends.contains key.1 = true ∧
      (table.directory s w).starts.contains key.2 = true := by
  obtain ⟨i,lo,hi,hit⟩ := (IntervalMarkCounts.count_positive (keyMark leaves key) s w).mp positive
  obtain ⟨source,target⟩ := Bool.and_eq_true_iff.mp hit
  rw [table.exactDirectory s w fits,List.contains_iff_mem,List.contains_iff_mem,
    mem_span_end leaves key.1 fits,mem_span_start leaves key.2 fits]
  exact ⟨⟨i,lo,hi,source⟩,⟨i,lo,hi,target⟩⟩

private theorem mem_cut (table : SpanProbeTable leaves classify) (key : Edge k) {s l r : Nat}
    (fits : s+l+r ≤ slots) :
    key ∈ table.keys s l r ↔ classify key.1 = classify key.2 ∧ ∃ a b,
      endAt leaves key.1 a = true ∧ startAt leaves key.2 b = true ∧
        ((s ≤ a ∧ a < s+l ∧ s+l ≤ b ∧ b < s+l+r) ∨
         (s ≤ b ∧ b < s+l ∧ s+l ≤ a ∧ a < s+l+r)) := by
  rcases key with ⟨x,y⟩
  rw [table.exactKeys s l r fits]
  simp only [spanKeys,List.mem_append,mem_productProbeKeysFrom,
    mem_span_start leaves y (by omega : s+l ≤ slots),mem_span_start leaves y fits,
    mem_span_end leaves x (by omega : s+l ≤ slots),mem_span_end leaves x fits]
  constructor
  · rintro (⟨⟨a,la,ha,pa⟩,⟨b,lb,hb,pb⟩,same⟩ | ⟨⟨a,la,ha,pa⟩,⟨b,lb,hb,pb⟩,same⟩)
    · exact ⟨same,a,b,pa,pb,.inl ⟨la,ha,lb,hb⟩⟩
    · exact ⟨same,a,b,pa,pb,.inr ⟨lb,hb,la,ha⟩⟩
  · rintro ⟨same,a,b,pa,pb,h⟩
    rcases h with ⟨la,ha,lb,hb⟩ | ⟨lb,hb,la,ha⟩
    · exact .inl ⟨⟨a,la,ha,pa⟩,⟨b,lb,hb,pb⟩,same⟩
    · exact .inr ⟨⟨a,la,ha,pa⟩,⟨b,lb,hb,pb⟩,same⟩

theorem SpanProbeTable.cut_width_at_least_two (table : SpanProbeTable leaves classify) (key : Edge k)
    {s l r : Nat} (fits : s+l+r ≤ slots) (hit : key ∈ table.keys s l r) : 2 ≤ l+r := by
  obtain ⟨_,a,b,_,_,cross⟩ := (mem_cut table key fits).mp hit
  rcases cross with ⟨la,ha,lb,hb⟩ | ⟨lb,hb,la,ha⟩ <;> omega

/-- First exclusive right boundary that can expose this ordered key at an
internal cut. Distinct slots are necessary even when both endpoints coincide. -/
def keyEndDirectory (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat) (key : Edge k) :
    Vector Nat slots :=
  if classify key.1 == classify key.2 then
    (IntervalDistinctPair.build (endAt leaves key.1) (startAt leaves key.2) slots).ends
  else Vector.replicate slots (slots+1)

theorem firstKeyEnd_iff (table : SpanProbeTable leaves classify) (key : Edge k)
    (start : Fin slots) (stop : Nat) (fits : stop ≤ slots) :
    (keyEndDirectory leaves classify key).get start.rev ≤ stop ↔
      ∃ s l r, start.val ≤ s ∧ s+l+r ≤ stop ∧ key ∈ table.keys s l r := by
  unfold keyEndDirectory
  split
  · next same =>
    rw [(IntervalDistinctPair.build (endAt leaves key.1) (startAt leaves key.2) slots).exactEnd start stop fits]
    have cls := beq_iff_eq.mp same
    constructor
    · rintro ⟨a,b,la,ha,lb,hb,distinct,pa,pb⟩
      by_cases order : a < b
      · refine ⟨a,b-a,1,la,by omega,(mem_cut table key (by omega)).mpr ?_⟩
        exact ⟨cls,a,b,pa,pb,.inl ⟨by omega,by omega,by omega,by omega⟩⟩
      · refine ⟨b,a-b,1,lb,by omega,(mem_cut table key (by omega)).mpr ?_⟩
        exact ⟨cls,a,b,pa,pb,.inr ⟨by omega,by omega,by omega,by omega⟩⟩
    · rintro ⟨s,l,r,lo,hi,hit⟩
      obtain ⟨_,a,b,pa,pb,order⟩ := (mem_cut table key (by omega)).mp hit
      rcases order with ⟨la,ha,lb,hb⟩ | ⟨lb,hb,la,ha⟩
      · exact ⟨a,b,by omega,by omega,by omega,by omega,by omega,pa,pb⟩
      · exact ⟨a,b,by omega,by omega,by omega,by omega,by omega,pa,pb⟩
  · next different =>
    constructor
    · intro impossible
      change (Vector.replicate slots (slots+1))[start.rev.val] ≤ stop at impossible
      simp only [Vector.getElem_replicate] at impossible
      omega
    · rintro ⟨s,l,r,_,hi,hit⟩
      exact (different (beq_iff_eq.mpr ((mem_cut table key (by omega)).mp hit).1)).elim

/-- If no admissible cached subspan can contain a separating cut for the
key, every legal plan must pay a split premium for it. -/
theorem SpanProbeTable.cost_add_le_of_unhidden_key (table : SpanProbeTable leaves classify) (key : Edge k)
    (tree : IntervalCover allowed start width) (fits : start+width ≤ slots)
    (seen : ∃ s l r, start ≤ s ∧ s+l+r ≤ start+width ∧ key ∈ table.keys s l r)
    (noHidden : ∀ s w, start ≤ s → s+w ≤ start+width →
      (∃ t l r, s ≤ t ∧ t+l+r ≤ s+w ∧ key ∈ table.keys t l r) → ¬ allowed s w)
    (old next : Nat → Nat → Nat → Nat) (gain : Nat)
    (monotone : ∀ s l r, s+l+r ≤ slots → old s l r ≤ next s l r)
    (premium : ∀ s l r, s+l+r ≤ slots → key ∈ table.keys s l r → old s l r+gain ≤ next s l r) :
    tree.cost old+gain ≤ tree.cost next := by
  obtain ⟨s,l,r,lo,hi,visible⟩ := seen
  obtain ⟨same,a,b,pa,pb,cross⟩ := (mem_cut table key (by omega)).mp visible
  have pay (x y : Nat) (order : x < y) (begins : start ≤ x) (ends : y < start+width)
      (onCut : ∀ t p q, t ≤ x → x < t+p → t+p ≤ y → y < t+p+q →
        t+p+q ≤ slots → key ∈ table.keys t p q) : tree.cost old+gain ≤ tree.cost next := by
    apply tree.cost_add_le_of_pair order begins ends fits ?_ old next gain monotone
    · intro cut left right first second third fourth within
      exact premium cut left right within (onCut cut left right first second third fourth within)
    · intro t w inside within first last
      refine noHidden t w inside within ⟨x,y-x,1,first,by omega,?_⟩
      exact onCut x (y-x) 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases cross with ⟨la,ha,lb,hb⟩ | ⟨lb,hb,la,ha⟩
  · exact pay a b (by omega) (by omega) (by omega) fun t p q first second third fourth within =>
      (mem_cut table key within).mpr ⟨same,a,b,pa,pb,.inl ⟨first,second,third,fourth⟩⟩
  · exact pay b a (by omega) (by omega) (by omega) fun t p q first second third fourth within =>
      (mem_cut table key within).mpr ⟨same,a,b,pa,pb,.inr ⟨first,second,third,fourth⟩⟩

/-- Compile the physical key to a sparse chart update. Only intervals
whose internal cuts can contain the key need to be recomputed. -/
def SpanProbeTable.pricePatch (table : SpanProbeTable leaves classify) (key : Edge k)
    (previous next : Edge k → Bool) (unchanged : ∀ other, other ≠ key → previous other = next other) :
    IntervalCover.RightPricePatch (table.price previous) (table.price next) slots :=
  let directory := keyEndDirectory leaves classify key
  ⟨directory,fun start stop fits before s l r begins ends => by
    have count : (table.keys s l r).countP previous = (table.keys s l r).countP next := by
      apply List.countP_congr
      intro other seen
      have distinct : other ≠ key := by
        intro same
        subst other
        have present := (firstKeyEnd_iff table key start stop fits).mpr ⟨s,l,r,begins,ends,seen⟩
        exact (Nat.not_le_of_lt before) present
      exact Bool.eq_iff_iff.mp (unchanged other distinct)
    exact congrArg (fun count => count*count) count⟩

end JoinPlan
end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
