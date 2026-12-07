import CVLab.IntervalCacheMarks
import CVLab.WindowCacheReach

namespace CVLab.IntervalCacheLayout

variable {spans : List (Nat × Nat)} {slots : Nat}

/-- Keep the global representatives, their prefix counts, and the nearest
original mark to the right of every start. -/
structure WindowMarks (layout : IntervalCacheLayout spans slots) (mark : Nat → Bool) where
  picked : Representatives layout mark
  prefixCounts : IntervalMarkCounts.Prefix picked.selected slots
  next : IntervalMarkCounts.Next mark slots

def windowMarks (layout : IntervalCacheLayout spans slots) (mark : Nat → Bool) : WindowMarks layout mark :=
  let picked := layout.representatives mark
  ⟨picked,IntervalMarkCounts.build picked.selected slots,IntervalMarkCounts.Next.build mark slots⟩

variable {layout : IntervalCacheLayout spans slots} {mark : Nat → Bool}

namespace WindowMarks

/-- Relative to the window start, also take the nearest original mark.
Any earlier representative of its group lies outside the window. -/
def selected (index : WindowMarks layout mark) (start : Fin slots) (i : Nat) : Bool :=
  decide (start.val ≤ i ∧ i < slots) && (index.picked.selected i || i == index.next.first start)

private theorem selected_iff (index : WindowMarks layout mark) (start : Fin slots) (i : Nat) :
    index.selected start i = true ↔
      (start.val ≤ i ∧ i < slots) ∧ (index.picked.selected i = true ∨ i = index.next.first start) := by
  simp only [selected,Bool.and_eq_true_iff,decide_eq_true_eq,Bool.or_eq_true_iff,beq_iff_eq]

theorem original (index : WindowMarks layout mark) (start : Fin slots) {i : Nat}
    (picked : index.selected start i = true) : mark i = true := by
  obtain ⟨⟨_,valid⟩,hit | equal⟩ := (index.selected_iff start i).mp picked
  · exact index.picked.original hit
  · rw [equal] at valid ⊢
    exact (index.next.first_marked start valid).2

theorem distinct (index : WindowMarks layout mark) (start : Fin slots) (i j : Fin slots)
    (order : i.val < j.val) (left : index.selected start i.val = true) (right : index.selected start j.val = true) :
    layout.groups.get i ≠ layout.groups.get j := by
  obtain ⟨⟨lo,_⟩,_⟩ := (index.selected_iff start i.val).mp left
  have earlier := index.original start left
  obtain ⟨_,hit | extra⟩ := (index.selected_iff start j.val).mp right
  · exact index.picked.first i j order earlier (by simpa only [Representatives.selected,j.isLt,dif_pos] using hit)
  · have least := index.next.minimal start lo i.isLt earlier
    omega

/-- Every original mark in a window has a selected representative of the
same group within that window, at or before the original mark. -/
theorem covers (index : WindowMarks layout mark) (start : Fin slots) (i : Fin slots)
    (lo : start.val ≤ i.val) (marked : mark i.val = true) :
    ∃ j : Fin slots, start.val ≤ j.val ∧ j.val ≤ i.val ∧
      index.selected start j.val = true ∧ layout.groups.get j = layout.groups.get i := by
  obtain ⟨j,earlier,hit,same⟩ := index.picked.covers i marked
  by_cases inside : start.val ≤ j.val
  · refine ⟨j,inside,earlier,(index.selected_iff start j.val).mpr ⟨⟨inside,j.isLt⟩,.inl ?_⟩,same⟩
    simpa only [Representatives.selected,j.isLt,dif_pos] using hit
  · let first := index.next.first start
    have near : first ≤ i.val := index.next.minimal start lo i.isLt marked
    have valid : first < slots := Nat.lt_of_le_of_lt near i.isLt
    have location := (index.next.first_marked start valid).1
    let k : Fin slots := ⟨first,valid⟩
    have anchor := (layout.anchor j i earlier).mpr same
    have before : j.val ≤ k.val := by dsimp [k]; change start.val ≤ first at location; omega
    have sameGroup := (layout.anchor k i near).mp (Nat.le_trans anchor before)
    exact ⟨k,location,near,(index.selected_iff start k.val).mpr ⟨⟨location,valid⟩,.inr rfl⟩,sameGroup⟩

theorem count_cached (index : WindowMarks layout mark) (start : Fin slots) {a b s w : Nat}
    (listed : (a,b) ∈ spans) (loSpan : a ≤ s) (hiSpan : s+w ≤ b) (fits : s+w ≤ slots) :
    IntervalMarkCounts.count (index.selected start) s w ≤ 1 := by
  apply IntervalMarkCounts.count_le_one
  intro i j lo order hi left right
  let first : Fin slots := ⟨i,by omega⟩
  let last : Fin slots := ⟨j,by omega⟩
  exact index.distinct start first last order left right
    (layout.keepTogether listed first last (Nat.le_trans loSpan lo) (Nat.le_of_lt order) (show j < b by omega))

/-- Count occupied groups with a prefix difference and at most one added
mark. The extra mark is needed only if its global representative is absent. -/
def query (index : WindowMarks layout mark) (s w : Nat) : Nat :=
  if valid : s < slots ∧ s+w ≤ slots then
    let first := index.next.first ⟨s,valid.1⟩
    index.prefixCounts.query s w + (decide (first < s+w) && !index.picked.selected first).toNat
  else 0

theorem query_eq (index : WindowMarks layout mark) (start : Fin slots) {width : Nat}
    (fits : start.val+width ≤ slots) :
    index.query start.val width = IntervalMarkCounts.count (index.selected start) start.val width := by
  let first := index.next.first start
  have valid : start.val < slots ∧ start.val+width ≤ slots := ⟨start.isLt,fits⟩
  rw [query,dif_pos valid,index.prefixCounts.query_eq fits]
  have same : IntervalMarkCounts.count (index.selected start) start.val width =
      IntervalMarkCounts.count (fun i => index.picked.selected i || i == first) start.val width := by
    apply IntervalMarkCounts.count_congr
    intro i lo hi
    have bound : start.val ≤ i ∧ i < slots := ⟨lo,by omega⟩
    have checked := decide_eq_true bound
    simp only [selected,checked,Bool.true_and,first]
  rw [same,IntervalMarkCounts.count_add_point]
  by_cases inside : first < start.val+width
  · have within : first < slots := by omega
    have after := (index.next.first_marked start within).1
    cases picked : index.picked.selected first <;> simp [first,inside,after,picked]
  · simp [first,inside]

/-- The selected slots cover exactly the group IDs with marks in the window.
Together with uniqueness and `query_eq`, this identifies the numeric result. -/
theorem group_iff (index : WindowMarks layout mark) (start : Fin slots) (width id : Nat) :
    (∃ i : Fin slots, start.val ≤ i.val ∧ i.val < start.val+width ∧
      index.selected start i.val = true ∧ layout.groups.get i = id) ↔
    ∃ i : Fin slots, start.val ≤ i.val ∧ i.val < start.val+width ∧ mark i.val = true ∧ layout.groups.get i = id := by
  constructor
  · rintro ⟨i,lo,hi,picked,equal⟩
    exact ⟨i,lo,hi,index.original start picked,equal⟩
  · rintro ⟨i,lo,hi,marked,equal⟩
    obtain ⟨j,begins,earlier,picked,same⟩ := index.covers start i lo marked
    exact ⟨j,begins,Nat.lt_of_le_of_lt earlier hi,picked,same.trans equal⟩

private theorem count_range (p : Nat → Bool) (s w : Nat) :
    ((List.range' s w).filter p).length = IntervalMarkCounts.count p s w := by
  rw [← List.countP_eq_length_filter]
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.range'_1_concat,List.countP_append,List.countP_singleton,ih,IntervalMarkCounts.count]
    cases p (s+w) <;> rfl

/-- The result is the length of a duplicate-free list enumerating exactly
the group IDs occupied by the original marks in the window. -/
theorem query_cardinality (index : WindowMarks layout mark) (start : Fin slots) (width : Nat)
    (fits : start.val+width ≤ slots) :
    ∃ ids : List Nat, ids.Nodup ∧ ids.length = index.query start.val width ∧
      ∀ id, id ∈ ids ↔ ∃ i : Fin slots, start.val ≤ i.val ∧ i.val < start.val+width ∧
        mark i.val = true ∧ layout.groups.get i = id := by
  let selected := (List.range' start.val width).filter (index.selected start)
  let label (i : Nat) := if ok : i < slots then layout.groups.get ⟨i,ok⟩ else 0
  have inSpan (i : Nat) : i ∈ List.range' start.val width ↔ start.val ≤ i ∧ i < start.val+width := by
    simp only [List.mem_range',Nat.one_mul]
    constructor
    · rintro ⟨j,hi,rfl⟩
      omega
    · rintro ⟨lo,hi⟩
      exact ⟨i-start.val,by omega,by omega⟩
  have selectedIff (i : Nat) : i ∈ selected ↔
      (start.val ≤ i ∧ i < start.val+width) ∧ index.selected start i = true := by
    rw [List.mem_filter,inSpan]
  have pairwise : selected.Pairwise (· < ·) := (List.pairwise_lt_range' (s := start.val) (n := width) 1 (by decide)).filter _
  refine ⟨selected.map label,List.pairwise_map.mpr (pairwise.imp_of_mem ?_),
    by rw [List.length_map, count_range, index.query_eq start fits],?_⟩
  · intro a b left right order
    obtain ⟨⟨_,leA⟩,hitA⟩ := (selectedIff a).mp left
    obtain ⟨⟨_,leB⟩,hitB⟩ := (selectedIff b).mp right
    have validA : a < slots := by omega
    have validB : b < slots := by omega
    simpa only [label,validA,validB,dif_pos] using
      index.distinct start ⟨a,validA⟩ ⟨b,validB⟩ order hitA hitB
  · intro id
    rw [← index.group_iff start width id,List.mem_map]
    constructor
    · rintro ⟨i,member,equal⟩
      obtain ⟨⟨lo,hi⟩,hit⟩ := (selectedIff i).mp member
      have valid : i < slots := by omega
      exact ⟨⟨i,valid⟩,lo,hi,hit,by simpa only [label,valid,dif_pos] using equal⟩
    · rintro ⟨i,lo,hi,hit,equal⟩
      exact ⟨i.val,(selectedIff i.val).mpr ⟨⟨lo,hi⟩,hit⟩,by simpa only [label,i.isLt,dif_pos] using equal⟩

/-- Two marked slots that no registered cache span can contain together. -/
structure UnhiddenPair (mark : Nat → Bool) (start width : Nat)
    (admissible : Nat × Nat → Prop := fun _ => True) where
  left : Nat
  right : Nat
  ordered : left < right
  begins : start ≤ left
  ends : right < start+width
  leftMarked : mark left = true
  rightMarked : mark right = true
  separated : ∀ span ∈ spans, admissible span → span.1 ≤ left → span.2 ≤ right

private def findPair (index : WindowMarks layout mark) (s w : Nat) (admissible : Nat × Nat → Prop)
    (reach : Fin slots → Nat)
    (sound : s+w ≤ slots → ∀ (i : Fin slots) stop, reach i ≤ stop ↔
      ∀ span ∈ spans, admissible span → span.1 ≤ i.val → span.2 ≤ stop) :
    Option (UnhiddenPair (spans := spans) mark s w admissible) :=
  if outer : s < slots ∧ s+w ≤ slots then
    let start : Fin slots := ⟨s,outer.1⟩
    let left := index.next.first start
    if inLeft : left < s+w then
      let i : Fin slots := ⟨left,by omega⟩
      let bound := max (left+1) (reach i)
      if inside : bound < slots then
        let after : Fin slots := ⟨bound,inside⟩
        let right := index.next.first after
        if inRight : right < s+w then
          let a := index.next.first_marked start i.isLt
          let b := index.next.first_marked after (by omega : right < slots)
          have lower : bound ≤ right := b.1
          have strict : left < right := by dsimp [bound] at lower; omega
          have boundReaches : reach i ≤ right := by dsimp [bound] at lower; omega
          some ⟨left,right,strict,a.1,inRight,a.2,b.2,(sound outer.2 i right).mp boundReaches⟩
        else none
      else none
    else none
  else none

private theorem findPair_iff (index : WindowMarks layout mark) {s w : Nat} (admissible : Nat × Nat → Prop)
    (reach : Fin slots → Nat)
    (sound : s+w ≤ slots → ∀ (i : Fin slots) stop, reach i ≤ stop ↔
      ∀ span ∈ spans, admissible span → span.1 ≤ i.val → span.2 ≤ stop)
    (fits : s+w ≤ slots) :
    (index.findPair s w admissible reach sound).isSome = true ↔
      ∃ a b, s ≤ a ∧ a < b ∧ b < s+w ∧ mark a = true ∧ mark b = true ∧
        ∀ span ∈ spans, admissible span → span.1 ≤ a → span.2 ≤ b := by
  constructor
  · cases found : index.findPair s w admissible reach sound with
    | none => simp
    | some pair =>
      intro _
      exact ⟨pair.left,pair.right,pair.begins,pair.ordered,pair.ends,pair.leftMarked,pair.rightMarked,pair.separated⟩
  · rintro ⟨a,b,lo,ordered,hi,la,lb,separated⟩
    have valid : s < slots ∧ s+w ≤ slots := ⟨by omega,fits⟩
    let start : Fin slots := ⟨s,valid.1⟩
    let left := index.next.first start
    have least : left ≤ a := index.next.minimal start lo (by omega) la
    have inLeft : left < s+w := by omega
    let i : Fin slots := ⟨left,by omega⟩
    let bound := max (left+1) (reach i)
    have maxEnd : reach i ≤ b :=
      (sound fits i b).mpr (fun span listed eligible begins => separated span listed eligible (Nat.le_trans begins least))
    have below : bound ≤ b := by dsimp [bound]; omega
    have inside : bound < slots := by omega
    let after : Fin slots := ⟨bound,inside⟩
    have reachable : index.next.first after ≤ b := index.next.minimal after below (by omega) lb
    have inRight : index.next.first after < s+w := by omega
    rw [findPair,dif_pos valid,dif_pos inLeft,dif_pos inside,dif_pos inRight]
    rfl


private theorem allReach (layout : IntervalCacheLayout spans slots) (i : Fin slots) (stop : Nat) :
    layout.rightEnds.get i ≤ stop ↔ ∀ span ∈ spans, True → span.1 ≤ i.val → span.2 ≤ stop := by
  simpa only [true_implies] using layout.endsExact i stop

/-- Find a pair that cannot be hidden by any span in the entire log. -/
def unhiddenPair (index : WindowMarks layout mark) (s w : Nat) :
    Option (UnhiddenPair (spans := spans) mark s w) :=
  index.findPair s w (fun _ => True) layout.rightEnds.get (fun _ => allReach layout)

theorem unhiddenPair_iff (index : WindowMarks layout mark) {s w : Nat} (fits : s+w ≤ slots) :
    (index.unhiddenPair s w).isSome = true ↔
      ∃ a b, s ≤ a ∧ a < b ∧ b < s+w ∧ mark a = true ∧ mark b = true ∧
        ∀ span ∈ spans, span.1 ≤ a → span.2 ≤ b := by
  simpa only [unhiddenPair,true_implies] using
    index.findPair_iff (fun _ => True) layout.rightEnds.get (fun _ => allReach layout) fits

private theorem windowReach (reach : WindowCacheReach.Reader spans slots) (s w : Nat)
    (fits : s+w ≤ slots) (i : Fin slots) (stop : Nat) :
    reach.query s i.val (s+w) ≤ stop ↔
      ∀ span ∈ spans, (s ≤ span.1 ∧ span.2 ≤ s+w) → span.1 ≤ i.val → span.2 ≤ stop := by
  rw [reach.query_le s i.val (s+w) stop i.isLt fits]
  constructor
  · intro h span listed admissible upper
    exact h span listed admissible.1 upper admissible.2
  · intro h span listed lo upper hi
    exact h span listed ⟨lo,hi⟩ upper

/-- Find a pair that no logged span within the requested window can hide. -/
def unhiddenPairWithinUsing (index : WindowMarks layout mark) (reach : WindowCacheReach.Reader spans slots) (s w : Nat) :
    Option (UnhiddenPair (spans := spans) mark s w (fun span => s ≤ span.1 ∧ span.2 ≤ s+w)) :=
  index.findPair s w (fun span => s ≤ span.1 ∧ span.2 ≤ s+w)
    (fun i => reach.query s i.val (s+w)) (windowReach reach s w)

def unhiddenPairWithin (index : WindowMarks layout mark) (reach : WindowCacheReach spans slots) (s w : Nat) :
    Option (UnhiddenPair (spans := spans) mark s w (fun span => s ≤ span.1 ∧ span.2 ≤ s+w)) :=
  index.unhiddenPairWithinUsing reach.reader s w

theorem unhiddenPairWithinUsing_iff (index : WindowMarks layout mark) (reach : WindowCacheReach.Reader spans slots)
    {s w : Nat} (fits : s+w ≤ slots) :
    (index.unhiddenPairWithinUsing reach s w).isSome = true ↔
      ∃ a b, s ≤ a ∧ a < b ∧ b < s+w ∧ mark a = true ∧ mark b = true ∧
        ∀ span ∈ spans, (s ≤ span.1 ∧ span.2 ≤ s+w) → span.1 ≤ a → span.2 ≤ b :=
  index.findPair_iff (fun span => s ≤ span.1 ∧ span.2 ≤ s+w)
    (fun i => reach.query s i.val (s+w)) (windowReach reach s w) fits

theorem unhiddenPairWithin_iff (index : WindowMarks layout mark) (reach : WindowCacheReach spans slots)
    {s w : Nat} (fits : s+w ≤ slots) :
    (index.unhiddenPairWithin reach s w).isSome = true ↔
      ∃ a b, s ≤ a ∧ a < b ∧ b < s+w ∧ mark a = true ∧ mark b = true ∧
        ∀ span ∈ spans, (s ≤ span.1 ∧ span.2 ≤ s+w) → span.1 ≤ a → span.2 ≤ b :=
  index.unhiddenPairWithinUsing_iff reach.reader fits

end WindowMarks
end CVLab.IntervalCacheLayout
