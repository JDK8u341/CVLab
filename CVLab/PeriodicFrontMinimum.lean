import CVLab.PeriodicFrontInverse
import CVLab.InteractionExamples

namespace CVLab.PeriodicColumns.FrontInverse

private instance (s : Span) (i : Nat) : Decidable (s.has i) :=
  inferInstanceAs (Decidable (s.lo ≤ i ∧ i < s.hi))

private def uses (q : Reading) (i : Fin (p+1)) : Bool :=
  (q.spans p).any fun span => decide (span.has i.val)

private theorem uses_exact (q : Reading) (i : Fin (p+1)) : uses q i = true ↔ q.Uses p i := by
  simpa [uses,List.any_eq_true] using q.uses_spans i

private def permitted (requests : List Reading) (i : Fin (p+1)) : Bool :=
  requests.all fun q => !q.live || !uses q i

private theorem permitted_exact (requests : List Reading) (i : Fin (p+1)) :
    permitted requests i = true ↔ Permitted p requests i := by
  simp only [permitted,Permitted,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',← uses_exact]
  constructor
  · intro all q listed live input
    have selected := all q listed
    simp [live,input] at selected
  · intro frees q listed
    cases on : q.live
    · exact .inl rfl
    · exact .inr (Bool.eq_false_iff.mpr (frees q listed on))

/-- Only these linear endpoints can change membership in a reading. -/
private def endpoints (p : Nat) (requests : List Reading) : List Nat :=
  0 :: (requests.flatMap (Reading.spans p)).flatMap fun s => [s.lo,s.hi]

private def candidates (p : Nat) (requests : List Reading) : List (Fin (p+1)) :=
  (endpoints p requests).filterMap fun i =>
    if fits : i < p+1 then
      if permitted requests ⟨i,fits⟩ then some ⟨i,fits⟩ else none
    else none

private theorem endpoints_length (p : Nat) (requests : List Reading) :
    (endpoints p requests).length ≤ 4*requests.length+1 := by
  have spanCount : ∀ qs : List Reading, (qs.flatMap (Reading.spans p)).length ≤ 2*qs.length := by
    intro qs
    induction qs with
    | nil => simp
    | cons q rest ih =>
      have two : (q.spans p).length ≤ 2 := by
        simp only [Reading.spans,cyclicSpans]
        split <;> simp
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have pairCount (xs : List Span) : (xs.flatMap fun s => [s.lo,s.hi]).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons s rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  have bound := spanCount requests
  simp only [endpoints,List.length_cons,pairCount]
  omega

private theorem candidates_length (p : Nat) (requests : List Reading) :
    (candidates p requests).length ≤ 4*requests.length+1 :=
  Nat.le_trans (List.length_filterMap_le _ _) (endpoints_length p requests)

private theorem mem_candidates (requests : List Reading) (i : Fin (p+1)) :
    i ∈ candidates p requests ↔ i.val ∈ endpoints p requests ∧ Permitted p requests i := by
  rw [candidates,List.mem_filterMap]
  constructor
  · rintro ⟨j,listed,picked⟩
    split at picked
    · rename_i fits
      split at picked
      · rename_i allowed
        cases Option.some.inj picked
        exact ⟨listed,(permitted_exact ..).mp allowed⟩
      · contradiction
    · contradiction
  · rintro ⟨listed,allowed⟩
    refine ⟨i.val,listed,?_⟩
    rw [dif_pos i.isLt,if_pos ((permitted_exact ..).mpr allowed)]

private def maxBelow (i : Nat) (xs : List Nat) : Nat :=
  (xs.filter fun j => decide (j ≤ i)).foldr max 0

private theorem maxBelow_spec (i : Nat) (xs : List Nat) :
    maxBelow i xs ≤ i ∧ (maxBelow i xs = 0 ∨ maxBelow i xs ∈ xs) ∧
      ∀ j ∈ xs, j ≤ i → j ≤ maxBelow i xs := by
  induction xs with
  | nil => simp [maxBelow]
  | cons first rest ih =>
    obtain ⟨bound,member,largest⟩ := ih
    by_cases fits : first ≤ i
    · have eq : maxBelow i (first::rest) = max first (maxBelow i rest) := by simp [maxBelow,fits]
      rw [eq,Nat.max_le]
      refine ⟨⟨fits,bound⟩,?_,?_⟩
      · by_cases ordered : first ≤ maxBelow i rest
        · rw [Nat.max_eq_right ordered]
          exact member.imp_right (List.mem_cons_of_mem first)
        · rw [Nat.max_eq_left (by omega)]
          exact .inr List.mem_cons_self
      · intro j listed before
        rcases List.mem_cons.mp listed with rfl | later
        · exact Nat.le_max_left ..
        · exact Nat.le_trans (largest j later before) (Nat.le_max_right ..)
    · have eq : maxBelow i (first::rest) = maxBelow i rest := by simp [maxBelow,fits]
      rw [eq]
      refine ⟨bound,member.imp_right (List.mem_cons_of_mem first),?_⟩
      intro j listed before
      rcases List.mem_cons.mp listed with rfl | later
      · exact (fits before).elim
      · exact largest j later before

private def representative (requests : List Reading) (i : Fin (p+1)) : Fin (p+1) :=
  ⟨maxBelow i.val (endpoints p requests),Nat.lt_of_le_of_lt (maxBelow_spec ..).1 i.isLt⟩

private theorem representative_uses (requests : List Reading) (q : Reading) (listed : q ∈ requests)
    (i : Fin (p+1)) : q.Uses p (representative requests i) ↔ q.Uses p i := by
  let k := representative requests i
  obtain ⟨lower,_,dominates⟩ := maxBelow_spec i.val (endpoints p requests)
  have noLater : k.val ≤ i.val := lower
  have endpoint (s : Span) (used : s ∈ q.spans p) (boundary : Nat)
      (which : boundary ∈ [s.lo,s.hi]) : boundary ∈ endpoints p requests :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s,List.mem_flatMap.mpr ⟨q,listed,used⟩,which⟩)
  have same (s : Span) (used : s ∈ q.spans p) : s.has k.val ↔ s.has i.val := by
    constructor
    · rintro ⟨lo,hi⟩
      refine ⟨Nat.le_trans lo noLater,?_⟩
      by_cases before : i.val < s.hi
      · exact before
      · exact (Nat.not_le_of_gt hi (dominates s.hi (endpoint s used _ (by simp)) (by omega))).elim
    · rintro ⟨lo,hi⟩
      exact ⟨dominates s.lo (endpoint s used _ (by simp)) lo,Nat.lt_of_le_of_lt noLater hi⟩
  rw [← q.uses_spans k,← q.uses_spans i]
  exact ⟨fun ⟨s,listed,hit⟩ => ⟨s,listed,(same s listed).mp hit⟩,
    fun ⟨s,listed,hit⟩ => ⟨s,listed,(same s listed).mpr hit⟩⟩

private theorem representative_candidate (requests : List Reading) (i : Fin (p+1))
    (allowed : Permitted p requests i) : representative requests i ∈ candidates p requests := by
  apply (mem_candidates ..).mpr
  obtain ⟨_,member,_⟩ := maxBelow_spec i.val (endpoints p requests)
  refine ⟨member.elim (fun zero => by rw [show (representative requests i).val = 0 from zero]; simp [endpoints]) id,?_⟩
  intro q listed on hit
  exact allowed q listed on ((representative_uses requests q listed i).mp hit)

private def offset (anchor i : Fin (p+1)) : Nat :=
  if anchor.val ≤ i.val then i.val-anchor.val else i.val+(p+1)-anchor.val

private theorem offset_self (i : Fin (p+1)) : offset i i = 0 := by simp [offset]

private theorem offset_rotation (anchor start i : Fin (p+1)) :
    offset start i =
      if offset anchor start ≤ offset anchor i then offset anchor i-offset anchor start
      else offset anchor i+(p+1)-offset anchor start := by
  have ha := anchor.isLt
  have hs := start.isLt
  have hi := i.isLt
  unfold offset
  by_cases x : anchor.val ≤ start.val <;> by_cases y : anchor.val ≤ i.val <;>
    by_cases z : start.val ≤ i.val <;> simp only [x,y,z,if_true,if_false,if_pos,if_neg] <;>
    split <;> omega

private theorem uses_offset (q : Reading) (i : Fin (p+1)) :
    q.Uses p i ↔ offset (residue p (q.column-q.age)) i < min (p+1) (2*q.age+1) := by
  rw [← q.uses_spans i]
  let start := residue p (q.column-q.age)
  let len := min (p+1) (2*q.age+1)
  have hs := start.isLt
  have hi := i.isLt
  have lenBound : len ≤ p+1 := Nat.min_le_left ..
  change (∃ s ∈ cyclicSpans start (2*q.age+1), s.has i.val) ↔ offset start i < len
  unfold cyclicSpans
  change (∃ s : Span, s ∈ (if start.val+len ≤ p+1 then [⟨start.val,start.val+len⟩]
    else [⟨0,start.val+len-(p+1)⟩,⟨start.val,p+1⟩]) ∧ s.has i.val) ↔ _
  by_cases plain : start.val+len ≤ p+1
  · rw [if_pos plain]
    simp only [List.mem_singleton,exists_eq_left,Span.has,offset]
    split <;> omega
  · rw [if_neg plain]
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left,Span.has,offset]
    split <;> omega

private def cutSpan (anchor : Fin (p+1)) (q : Reading) : Span :=
  let lo := offset anchor (residue p (q.column-q.age))
  ⟨lo,lo+min (p+1) (2*q.age+1)⟩

private theorem cutSpan_exact (anchor : Fin (p+1)) (q : Reading) (missed : ¬q.Uses p anchor) (i : Fin (p+1)) :
    (cutSpan anchor q).has (offset anchor i) ↔ q.Uses p i := by
  let start := residue p (q.column-q.age)
  let len := min (p+1) (2*q.age+1)
  rw [uses_offset] at missed ⊢
  change ¬offset start anchor < len at missed
  change (offset anchor start ≤ offset anchor i ∧ offset anchor i < offset anchor start+len) ↔
    offset start i < len
  have anchorSteps := offset_rotation anchor start anchor
  rw [offset_self] at anchorSteps
  rw [offset_rotation anchor start i]
  split <;> split at anchorSteps <;> omega

private def orderedBy (key : α → Nat) (xs : List α) : List α :=
  xs.mergeSort (fun a b => decide (key a ≤ key b))

private theorem orderedBy_sorted (key : α → Nat) (xs : List α) :
    (orderedBy key xs).Pairwise (fun a b => key a ≤ key b) :=
  (List.sorted_mergeSort (le := fun a b => decide (key a ≤ key b))
    (fun _ _ _ => by simp; omega) (fun _ _ => by simp; omega) xs).imp of_decide_eq_true

private theorem mem_orderedBy (key : α → Nat) (xs : List α) (a : α) :
    a ∈ orderedBy key xs ↔ a ∈ xs := List.mem_mergeSort

private theorem takeDropAt (test : α → Bool) (left right : List α)
    (inside : ∀ x ∈ left, test x = true) (outside : ∀ x ∈ right, test x = false) :
    (left++right).takeWhile test = left ∧ (left++right).dropWhile test = right := by
  induction left with
  | nil =>
    cases right with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs => simp [List.takeWhile,List.dropWhile,outside x List.mem_cons_self]
  | cons x xs ih =>
    obtain ⟨take,drop⟩ := ih (fun y mem => inside y (List.mem_cons_of_mem _ mem))
    simp [List.takeWhile,List.dropWhile,inside x List.mem_cons_self,take,drop]

private theorem orderedBy_insert (key : α → Nat) (x : α) (xs : List α) :
    ∃ before after, orderedBy key (x::xs) = before++x::after ∧ orderedBy key xs = before++after ∧
      (∀ y ∈ before, key y < key x) ∧ (∀ y ∈ after, key x ≤ key y) := by
  obtain ⟨before,after,inserted,parts,smaller⟩ := List.mergeSort_cons
    (le := fun a b : α => decide (key a ≤ key b))
    (fun a b c => by simp; omega) (fun a b => by simp; omega) x xs
  have order := orderedBy_sorted key (x::xs)
  change orderedBy key (x::xs) = before++x::after at inserted
  rw [inserted] at order
  exact ⟨before,after,inserted,parts,fun y member => by simpa using smaller y member,
    fun y member => List.rel_of_pairwise_cons (List.pairwise_append.mp order).2.1 member⟩

private theorem orderedBy_filter (key : α → Nat) (keep : α → Bool) (xs : List α) :
    (orderedBy key xs).filter keep = orderedBy key (xs.filter keep) := by
  induction xs with
  | nil => simp [orderedBy]
  | cons x rest ih =>
    obtain ⟨before,after,split,parts,low,high⟩ := orderedBy_insert key x rest
    rw [split]
    by_cases accepted : keep x = true
    · simp only [List.filter_append,List.filter_cons,accepted,if_true]
      obtain ⟨front,back,newSplit,newParts,newLow,newHigh⟩ := orderedBy_insert key x (rest.filter keep)
      rw [newSplit]
      have same : before.filter keep ++ after.filter keep = front ++ back := by
        rw [← List.filter_append,← parts,ih,newParts]
      let test := fun y => decide (key y < key x)
      obtain ⟨take,drop⟩ := takeDropAt test (before.filter keep) (after.filter keep)
        (fun y mem => decide_eq_true (low y (List.mem_filter.mp mem).1))
        (fun y mem => decide_eq_false (Nat.not_lt_of_ge (high y (List.mem_filter.mp mem).1)))
      obtain ⟨takeNew,dropNew⟩ := takeDropAt test front back
        (fun y mem => decide_eq_true (newLow y mem))
        (fun y mem => decide_eq_false (Nat.not_lt_of_ge (newHigh y mem)))
      rw [same,takeNew] at take
      rw [same,dropNew] at drop
      rw [← take,← drop]
    · rw [List.filter_append]
      simp only [List.filter_cons,accepted,if_false,Bool.false_eq_true,← ih,← List.filter_append,← parts]

private def rotateOrder (upper : α → Bool) (xs : List α) : List α :=
  xs.filter upper ++ xs.filter (fun x => !upper x)

private theorem rotateOrder_eq (upper : α → Bool) (xs : List α)
    (grouped : xs.Pairwise (fun a b => upper b = true → upper a = true)) :
    rotateOrder upper xs = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases yes : upper x = true
    · simpa [rotateOrder,yes] using congrArg (x::·) (ih (List.pairwise_cons.mp grouped).2)
    · have empty : rest.filter upper = [] := List.filter_eq_nil_iff.mpr fun y mem keep =>
        yes (List.rel_of_pairwise_cons grouped mem keep)
      have keepRest := ih (List.pairwise_cons.mp grouped).2
      simp [rotateOrder,empty] at keepRest
      simpa [rotateOrder,yes,empty] using keepRest

private theorem orderedBy_rotate (old next : α → Nat) (upper : α → Bool) (xs : List α)
    (within : ∀ x ∈ xs, ∀ y ∈ xs, upper x = upper y → (old x ≤ old y ↔ next x ≤ next y))
    (across : ∀ x ∈ xs, ∀ y ∈ xs, upper x = false → upper y = true → next y < next x) :
    rotateOrder upper (orderedBy old xs) = orderedBy next xs := by
  have same (want : Bool) :
      (orderedBy old xs).filter (fun x => upper x == want) =
        (orderedBy next xs).filter (fun x => upper x == want) := by
    rw [orderedBy_filter,orderedBy_filter]
    unfold orderedBy
    have eq := List.map_mergeSort (f := @id α) (l := xs.filter (fun x => upper x == want))
      (r := fun a b => decide (old a ≤ old b)) (s := fun a b => decide (next a ≤ next b)) (by
        intro a hasA b hasB
        obtain ⟨memA,groupA⟩ := List.mem_filter.mp hasA
        obtain ⟨memB,groupB⟩ := List.mem_filter.mp hasB
        have cmp := within a memA b memB ((beq_iff_eq.mp groupA).trans (beq_iff_eq.mp groupB).symm)
        simp only [id]
        by_cases yes : old a ≤ old b
        · simp [yes,cmp.mp yes]
        · have nextNo : ¬next a ≤ next b := fun bound => yes (cmp.mpr bound)
          rw [decide_eq_false yes,decide_eq_false nextNo])
    simpa using eq
  have one : (orderedBy old xs).filter upper = (orderedBy next xs).filter upper := by
    have eq : (fun x => upper x == true) = upper := by funext x; cases upper x <;> rfl
    simpa only [eq] using same true
  have two : (orderedBy old xs).filter (fun x => !upper x) =
      (orderedBy next xs).filter (fun x => !upper x) := by
    have eq : (fun x => upper x == false) = (fun x => !upper x) := by funext x; cases upper x <;> rfl
    simpa only [eq] using same false
  have groups : (orderedBy next xs).Pairwise (fun a b => upper b = true → upper a = true) :=
    (orderedBy_sorted next xs).imp_of_mem (by
      intro a b hasA hasB ordered atB
      cases aSide : upper a with
      | true => rfl
      | false => exact (Nat.not_lt_of_ge ordered
          (across a ((mem_orderedBy ..).mp hasA) b ((mem_orderedBy ..).mp hasB) aSide atB)).elim)
  calc
    rotateOrder upper (orderedBy old xs) = rotateOrder upper (orderedBy next xs) := by rw [rotateOrder,rotateOrder,one,two]
    _ = _ := rotateOrder_eq upper _ groups

private def rotateCandidates (anchor : Fin (p+1)) (sorted : List (Fin (p+1))) : List (Fin (p+1)) :=
  rotateOrder (fun i => decide (anchor.val ≤ i.val)) sorted

private theorem rotateCandidates_exact (anchor : Fin (p+1)) (xs : List (Fin (p+1))) :
    rotateCandidates anchor (orderedBy Fin.val xs) = orderedBy (offset anchor) xs := by
  apply orderedBy_rotate
  · intro x _ y _ same
    have ax := anchor.isLt
    have xx := x.isLt
    have yy := y.isLt
    by_cases xSide : anchor.val ≤ x.val <;> by_cases ySide : anchor.val ≤ y.val <;>
      simp [offset,xSide,ySide] at same ⊢ <;> omega
  · intro x _ y _ lo hi
    have ax := anchor.isLt
    have xx := x.isLt
    have yy := y.isLt
    have xSide : ¬anchor.val ≤ x.val := of_decide_eq_false lo
    have ySide : anchor.val ≤ y.val := of_decide_eq_true hi
    simp [offset,xSide,ySide]
    omega

private def latest (coord : α → Nat) (pool : List α) (s : Span) : Option α :=
  pool.find? fun x => decide (s.has (coord x))

private theorem latest_sound (coord : α → Nat) (pool : List α) (s : Span) (x : α)
    (found : latest coord pool s = some x) : x ∈ pool ∧ s.has (coord x) :=
  ⟨List.mem_of_find?_eq_some found,of_decide_eq_true
    (List.find?_some (p := fun y => decide (s.has (coord y))) found)⟩

private theorem latest_max (coord : α → Nat) (pool : List α) (s : Span) (x : α)
    (sorted : pool.Pairwise (fun a b => coord b ≤ coord a)) (found : latest coord pool s = some x)
    (y : α) (listed : y ∈ pool) (fits : s.has (coord y)) : coord y ≤ coord x := by
  obtain ⟨_,first,rest,rfl,earlier⟩ := List.find?_eq_some_iff_append.mp found
  rcases List.mem_append.mp listed with inFirst | atOrAfter
  · have impossible := earlier y inFirst
    simp [fits] at impossible
  · rcases List.mem_cons.mp atOrAfter with rfl | later
    · exact Nat.le_refl _
    · exact List.rel_of_pairwise_cons ((List.pairwise_append.mp sorted).2.1) later

private def unhit (coord : α → Nat) (x : α) (spans : List Span) : List Span :=
  spans.filter fun s => !decide (s.has (coord x))

private theorem mem_unhit (coord : α → Nat) (x : α) (spans : List Span) (s : Span) :
    s ∈ unhit coord x spans ↔ s ∈ spans ∧ ¬s.has (coord x) := by
  simp [unhit]

private def Hits (coord : α → Nat) (spans : List Span) (points : List α) : Prop :=
  ∀ s ∈ spans, ∃ x ∈ points, s.has (coord x)

/-- Intervals are sorted by their right endpoints. For the first unhit
interval select the rightmost permitted point, then delete all hits. -/
private def greedy (coord : α → Nat) (pool : List α) : Nat → List Span → Option (List α)
  | _, [] => some []
  | 0, _::_ => none
  | fuel+1, s::rest => do
    let x ← latest coord pool s
    let more ← greedy coord pool fuel (unhit coord x rest)
    pure (x::more)

private theorem greedy_sound (coord : α → Nat) (pool : List α) (fuel : Nat) (spans : List Span)
    (points : List α) (found : greedy coord pool fuel spans = some points) :
    (∀ x ∈ points, x ∈ pool) ∧ Hits coord spans points := by
  induction fuel generalizing spans points with
  | zero =>
    cases spans with
    | nil =>
      cases Option.some.inj found
      simp [Hits]
    | cons s rest => contradiction
  | succ fuel ih =>
    cases spans with
    | nil =>
      cases Option.some.inj found
      simp [Hits]
    | cons s rest =>
      obtain ⟨x,picked,taken⟩ := Option.bind_eq_some.mp found
      obtain ⟨more,done,equal⟩ := Option.bind_eq_some.mp taken
      cases Option.some.inj equal
      obtain ⟨allowed,atFirst⟩ := latest_sound coord pool s x picked
      obtain ⟨inPool,hits⟩ := ih (unhit coord x rest) more done
      constructor
      · intro y member
        rcases List.mem_cons.mp member with rfl | later
        · exact allowed
        · exact inPool y later
      · intro t listed
        rcases List.mem_cons.mp listed with rfl | later
        · exact ⟨x,List.mem_cons_self,atFirst⟩
        · by_cases covers : t.has (coord x)
          · exact ⟨x,List.mem_cons_self,covers⟩
          · obtain ⟨y,member,atY⟩ := hits t ((mem_unhit ..).mpr ⟨later,covers⟩)
            exact ⟨y,List.mem_cons_of_mem _ member,atY⟩

private theorem greedy_min (coord : α → Nat) (pool : List α)
    (rightmost : pool.Pairwise (fun a b => coord b ≤ coord a)) (fuel : Nat)
    (spans : List Span) (within : spans.length ≤ fuel) (sorted : spans.Pairwise (fun a b => a.hi ≤ b.hi))
    (witness : List α) (allowed : ∀ x ∈ witness, x ∈ pool) (hits : Hits coord spans witness) :
    ∃ points, greedy coord pool fuel spans = some points ∧ points.length ≤ witness.length := by
  induction fuel generalizing spans witness with
  | zero =>
    cases spans with
    | nil => exact ⟨[],rfl,Nat.zero_le _⟩
    | cons s rest => simp at within
  | succ fuel ih =>
    cases spans with
    | nil => exact ⟨[],rfl,Nat.zero_le _⟩
    | cons s rest =>
      obtain ⟨y,member,atY⟩ := hits s List.mem_cons_self
      have doable : (latest coord pool s).isSome = true :=
        List.find?_isSome.mpr ⟨y,allowed y member,decide_eq_true atY⟩
      obtain ⟨x,picked⟩ := Option.isSome_iff_exists.mp doable
      obtain ⟨_,atX⟩ := latest_sound coord pool s x picked
      have above := latest_max coord pool s x rightmost picked y (allowed y member) atY
      obtain ⟨before,after,rfl⟩ := List.append_of_mem member
      have smaller : ∀ z ∈ before++after, z ∈ pool := by
        intro z listed
        exact allowed z ((List.mem_append.mp listed).elim (List.mem_append_left _)
          (fun other => List.mem_append_right _ (List.mem_cons_of_mem _ other)))
      have completes : Hits coord (unhit coord x rest) (before++after) := by
        intro t listed
        obtain ⟨inTail,missed⟩ := (mem_unhit ..).mp listed
        have notY : ¬t.has (coord y) := fun inside =>
          missed ⟨Nat.le_trans inside.1 above,Nat.lt_of_lt_of_le atX.2 (List.rel_of_pairwise_cons sorted inTail)⟩
        obtain ⟨z,inWitness,covered⟩ := hits t (List.mem_cons_of_mem _ inTail)
        rcases List.mem_append.mp inWitness with earlier | later
        · exact ⟨z,List.mem_append_left _ earlier,covered⟩
        · rcases List.mem_cons.mp later with rfl | next
          · exact (notY covered).elim
          · exact ⟨z,List.mem_append_right _ next,covered⟩
      have lengthBound : (unhit coord x rest).length ≤ fuel :=
        Nat.le_trans (List.length_filter_le ..) (Nat.le_of_succ_le_succ within)
      obtain ⟨points,done,count⟩ := ih _ lengthBound ((List.pairwise_cons.mp sorted).2.filter _)
        (before++after) smaller completes
      refine ⟨x::points,?_,?_⟩
      · simp [greedy,picked,done,bind,pure,Option.bind]
      · simp only [List.length_cons,List.length_append] at count ⊢
        omega

private def covered (coord : α → Nat) (chosen : Option α) (s : Span) : Bool :=
  chosen.any fun x => decide (s.has (coord x))

/-- Process the spans in right-end order, retaining only the last selected point. -/
private def scan (coord : α → Nat) (choose : Span → Option α) (chosen : Option α) :
    List Span → Option (List α)
  | [] => some []
  | s::rest =>
    if covered coord chosen s then scan coord choose chosen rest
    else do
      let x ← choose s
      let more ← scan coord choose (some x) rest
      pure (x::more)

private theorem scan_filter (coord : α → Nat) (choose : Span → Option α)
    (valid : ∀ s x, choose s = some x → s.has (coord x)) (spans : List Span) (x : α)
    (sorted : spans.Pairwise (fun a b => a.hi ≤ b.hi))
    (early : ∀ s ∈ spans, coord x < s.hi) :
    scan coord choose (some x) spans = scan coord choose none (unhit coord x spans) := by
  generalize length : spans.length = n
  induction n using Nat.strongRecOn generalizing spans x with
  | ind n ih =>
    cases spans with
    | nil => rfl
    | cons s rest =>
      have drop : rest.length < n := by rw [← length]; simp
      have sortedRest := (List.pairwise_cons.mp sorted).2
      have earlyRest (t : Span) (member : t ∈ rest) := early t (List.mem_cons_of_mem _ member)
      by_cases hit : s.has (coord x)
      · have step : unhit coord x (s::rest) = unhit coord x rest := by simp [unhit,hit]
        rw [step]
        simp only [scan,covered,Option.any,decide_eq_true hit,if_true]
        exact ih rest.length drop rest x sortedRest earlyRest rfl
      · have step : unhit coord x (s::rest) = s :: unhit coord x rest := by simp [unhit,hit]
        rw [step]
        simp only [scan,covered,Option.any,decide_eq_false hit,Bool.false_eq_true,if_false]
        cases selected : choose s with
        | none => rfl
        | some y =>
          have inSpan := valid s y selected
          have above : coord x ≤ coord y := by
            have within := early s List.mem_cons_self
            unfold Span.has at hit inSpan
            omega
          have earlyY (t : Span) (member : t ∈ rest) : coord y < t.hi :=
            Nat.lt_of_lt_of_le inSpan.2 (List.rel_of_pairwise_cons sorted member)
          have combine : unhit coord y (unhit coord x rest) = unhit coord y rest := by
            unfold unhit
            rw [List.filter_filter]
            apply List.filter_congr
            intro t member
            by_cases atX : t.has (coord x)
            · have atY : t.has (coord y) := ⟨Nat.le_trans atX.1 above,earlyY t member⟩
              simp [atX,atY]
            · simp [atX]
          have smaller : (unhit coord x rest).length < n := Nat.lt_of_le_of_lt (List.length_filter_le ..) drop
          simp only [bind,pure,Option.bind]
          rw [ih rest.length drop rest y sortedRest earlyY rfl,
            ih _ smaller (unhit coord x rest) y (sortedRest.filter _)
              (fun t member => earlyY t ((mem_unhit ..).mp member).1) rfl,combine]

private theorem scan_eq_greedy (coord : α → Nat) (pool : List α) (fuel : Nat) (spans : List Span)
    (sorted : spans.Pairwise (fun a b => a.hi ≤ b.hi)) (fit : spans.length ≤ fuel) :
    scan coord (latest coord pool) none spans = greedy coord pool fuel spans := by
  induction fuel generalizing spans with
  | zero =>
    have empty : spans = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp fit)
    subst spans
    rfl
  | succ fuel ih =>
    cases spans with
    | nil => rfl
    | cons s rest =>
      simp only [scan,covered,Option.any,Bool.false_eq_true,if_false,greedy]
      cases selected : latest coord pool s with
      | none => rfl
      | some x =>
        have valid (t : Span) (y : α) (found : latest coord pool t = some y) : t.has (coord y) :=
          (latest_sound coord pool t y found).2
        have early (t : Span) (member : t ∈ rest) : coord x < t.hi :=
          Nat.lt_of_lt_of_le (valid s x selected).2 (List.rel_of_pairwise_cons sorted member)
        have ordered := (List.pairwise_cons.mp sorted).2
        have size : (unhit coord x rest).length ≤ fuel :=
          Nat.le_trans (List.length_filter_le ..) (Nat.le_of_succ_le_succ fit)
        simp only [bind,pure,Option.bind]
        rw [scan_filter coord _ valid rest x ordered early,ih (unhit coord x rest) (ordered.filter _) size]

private def advancePool (coord : α → Nat) (limit : Nat) (latest : Option α) :
    List α → Option α × List α
  | [] => (latest,[])
  | x::rest =>
    if coord x < limit then advancePool coord limit (some x) rest else (latest,x::rest)

private theorem advancePool_spec (coord : α → Nat) (limit : Nat) (latest : Option α) (pool : List α)
    (ordered : pool.Pairwise (fun a b => coord a ≤ coord b)) :
    let step := advancePool coord limit latest pool
    ∃ taken, pool = taken ++ step.2 ∧ step.1 = taken.getLast?.or latest ∧
      (∀ x ∈ taken, coord x < limit) ∧ (∀ x ∈ step.2, limit ≤ coord x) := by
  induction pool generalizing latest with
  | nil => exact ⟨[],rfl,rfl,by simp,by simp [advancePool]⟩
  | cons x rest ih =>
    by_cases before : coord x < limit
    · simp only [advancePool,if_pos before]
      obtain ⟨taken,split,atLast,below,above⟩ := ih (some x) (List.pairwise_cons.mp ordered).2
      refine ⟨x::taken,congrArg (x::·) split,atLast.trans ?_,?_,above⟩
      · show taken.getLast?.or (some x) = ([x]++taken).getLast?.or latest
        rw [List.getLast?_append]
        cases taken.getLast? <;> rfl
      · intro y member
        rcases List.mem_cons.mp member with rfl | later
        · exact before
        · exact below y later
    · simp only [advancePool,if_neg before]
      refine ⟨[],rfl,rfl,by simp,?_⟩
      intro y member
      have bound := Nat.le_of_not_gt before
      rcases List.mem_cons.mp member with rfl | later
      · exact bound
      · exact Nat.le_trans bound (List.rel_of_pairwise_cons ordered later)

private def chooseLast (coord : α → Nat) (s : Span) (latest : Option α) : Option α := do
  let x ← latest
  if s.has (coord x) then some x else none

private theorem latest_split (coord : α → Nat) (s : Span) (taken rest : List α)
    (ordered : taken.Pairwise (fun a b => coord a ≤ coord b))
    (below : ∀ x ∈ taken, coord x < s.hi)
    (above : ∀ x ∈ rest, s.hi ≤ coord x) :
    latest coord ((taken++rest).reverse) s = chooseLast coord s taken.getLast? := by
  have noLater : latest coord rest.reverse s = none := List.find?_eq_none.mpr (by
    intro x member fit
    exact Nat.not_lt_of_ge (above x (List.mem_reverse.mp member)) (of_decide_eq_true fit).2)
  unfold latest at noLater ⊢
  rw [List.reverse_append,List.find?_append,noLater,List.getLast?_eq_head?_reverse]
  have descending := List.pairwise_reverse.mpr ordered
  cases shape : taken.reverse with
  | nil => rfl
  | cons x xs =>
    rw [shape] at descending
    by_cases hit : s.has (coord x)
    · simp [List.find?,chooseLast,hit,bind,Option.bind]
    · have before := below x (List.mem_reverse.mp (shape ▸ List.mem_cons_self))
      have low : coord x < s.lo := by unfold Span.has at hit; omega
      have noneTail : xs.find? (fun y => decide (s.has (coord y))) = none := List.find?_eq_none.mpr (by
        intro y member inside
        have earlier := List.rel_of_pairwise_cons descending member
        have needed := (of_decide_eq_true inside).1
        omega)
      simp [List.find?,chooseLast,hit,noneTail,bind,Option.bind]

private def sweep (coord : α → Nat) (seen chosen : Option α) (pending : List α) :
    List Span → Option (List α)
  | [] => some []
  | s::rest =>
    if covered coord chosen s then sweep coord seen chosen pending rest
    else do
      let (last,tail) := advancePool coord s.hi seen pending
      let x ← chooseLast coord s last
      let more ← sweep coord last (some x) tail rest
      pure (x::more)

/-- Count nonempty span visits and cursor iterations. An advance examines
each removed candidate and makes one last check at the stopping position. -/
private def sweepSteps (coord : α → Nat) (seen chosen : Option α) (pending : List α) : List Span → Nat
  | [] => 0
  | s::rest =>
    if covered coord chosen s then 1 + sweepSteps coord seen chosen pending rest
    else
      let (last,tail) := advancePool coord s.hi seen pending
      2 + (pending.length-tail.length) +
        match chooseLast coord s last with
        | none => 0
        | some x => sweepSteps coord last (some x) tail rest

private theorem sweepSteps_bound (coord : α → Nat) (seen chosen : Option α) (pending : List α)
    (ordered : pending.Pairwise (fun a b => coord a ≤ coord b)) (spans : List Span) :
    sweepSteps coord seen chosen pending spans ≤ pending.length + 2*spans.length := by
  induction spans generalizing seen chosen pending with
  | nil => simp [sweepSteps]
  | cons s rest ih =>
    by_cases hit : covered coord chosen s = true
    · have later := ih seen chosen pending ordered
      simp only [sweepSteps,if_pos hit,List.length_cons]
      omega
    · cases shifted : advancePool coord s.hi seen pending with
      | mk last tail =>
        have step := advancePool_spec coord s.hi seen pending ordered
        rw [shifted] at step
        obtain ⟨taken,split,_,_,_⟩ := step
        have size : tail.length ≤ pending.length := by
          simpa only [split,List.length_append] using Nat.le_add_left tail.length taken.length
        have orderedTail : tail.Pairwise (fun a b => coord a ≤ coord b) :=
          (List.pairwise_append.mp (split ▸ ordered)).2.1
        simp only [sweepSteps,if_neg hit,shifted,List.length_cons]
        cases selected : chooseLast coord s last with
        | none => dsimp only; omega
        | some x =>
          have later := ih last (some x) tail orderedTail
          dsimp only
          omega

private theorem sweep_eq_scan (coord : α → Nat) (pool : List α)
    (ordered : pool.Pairwise (fun a b => coord a ≤ coord b)) (spans : List Span)
    (sorted : spans.Pairwise (fun a b => a.hi ≤ b.hi)) (taken pending : List α)
    (partition : pool = taken++pending) (chosen : Option α)
    (earlier : ∀ x ∈ taken, ∀ s ∈ spans, coord x < s.hi) :
    sweep coord taken.getLast? chosen pending spans = scan coord (latest coord pool.reverse) chosen spans := by
  induction spans generalizing taken pending chosen with
  | nil => rfl
  | cons s rest ih =>
    have sortedRest := (List.pairwise_cons.mp sorted).2
    have earlierRest (x : α) (member : x ∈ taken) (t : Span) (listed : t ∈ rest) :=
      earlier x member t (List.mem_cons_of_mem _ listed)
    by_cases hit : covered coord chosen s = true
    · simpa only [sweep,scan,if_pos hit] using ih sortedRest taken pending partition chosen earlierRest
    · have orderedPending : pending.Pairwise (fun a b => coord a ≤ coord b) :=
        (List.pairwise_append.mp (partition ▸ ordered)).2.1
      cases shifted : advancePool coord s.hi taken.getLast? pending with
      | mk last tail =>
        have advance := advancePool_spec coord s.hi taken.getLast? pending orderedPending
        rw [shifted] at advance
        obtain ⟨moved,split,atLast,below,above⟩ := advance
        have newPartition : pool = (taken++moved)++tail := by rw [partition,split,List.append_assoc]
        have newLast : (taken++moved).getLast? = last := by simpa only [List.getLast?_append] using atLast.symm
        have allBelow (x : α) (member : x ∈ taken++moved) : coord x < s.hi :=
          (List.mem_append.mp member).elim (fun old => earlier x old s List.mem_cons_self) (below x)
        have orderedTaken : (taken++moved).Pairwise (fun a b => coord a ≤ coord b) :=
          (List.pairwise_append.mp (newPartition ▸ ordered)).1
        have sameChoice : latest coord pool.reverse s = chooseLast coord s last := by
          rw [newPartition,latest_split coord s _ _ orderedTaken allBelow above,newLast]
        rw [sweep,scan,if_neg hit,if_neg hit,shifted,sameChoice]
        cases selected : chooseLast coord s last with
        | none => simp only [selected,bind,Option.bind]
        | some x =>
          have newEarlier (y : α) (member : y ∈ taken++moved) (t : Span) (listed : t ∈ rest) :
              coord y < t.hi :=
            Nat.lt_of_lt_of_le (allBelow y member) (List.rel_of_pairwise_cons sorted listed)
          have recurse := ih sortedRest (taken++moved) tail newPartition (some x) newEarlier
          rw [newLast] at recurse
          simp only [selected,bind,pure,Option.bind,recurse]

private def solveLineReference (coord : α → Nat) (pool : List α) (spans : List Span) : Option (List α) :=
  greedy coord (orderedBy coord pool).reverse spans.length (orderedBy Span.hi spans)

private def solveLine (coord : α → Nat) (pool : List α) (spans : List Span) : Option (List α) :=
  sweep coord none none (orderedBy coord pool) (orderedBy Span.hi spans)

private theorem solveLine_eq_reference (coord : α → Nat) (pool : List α) (spans : List Span) :
    solveLine coord pool spans = solveLineReference coord pool spans := by
  have scanned := sweep_eq_scan coord (orderedBy coord pool) (orderedBy_sorted coord pool)
    (orderedBy Span.hi spans) (orderedBy_sorted ..) [] (orderedBy coord pool) rfl none (by simp)
  have fits : (orderedBy Span.hi spans).length ≤ spans.length := by simp [orderedBy]
  exact scanned.trans (scan_eq_greedy coord _ _ _ (orderedBy_sorted ..) fits)

private theorem solveLine_sound (coord : α → Nat) (pool : List α) (spans : List Span)
    (points : List α) (found : solveLine coord pool spans = some points) :
    (∀ x ∈ points, x ∈ pool) ∧ Hits coord spans points := by
  rw [solveLine_eq_reference] at found
  obtain ⟨allowed,hits⟩ := greedy_sound coord _ _ _ points found
  constructor
  · intro x member
    exact (mem_orderedBy ..).mp (List.mem_reverse.mp (allowed x member))
  · exact fun s listed => hits s ((mem_orderedBy ..).mpr listed)

private theorem solveLine_min (coord : α → Nat) (pool : List α) (spans : List Span)
    (witness : List α) (allowed : ∀ x ∈ witness, x ∈ pool) (hits : Hits coord spans witness) :
    ∃ points, solveLine coord pool spans = some points ∧ points.length ≤ witness.length := by
  rw [solveLine_eq_reference]
  have sorted : ((orderedBy coord pool).reverse).Pairwise (fun a b => coord b ≤ coord a) :=
    List.pairwise_reverse.mpr (orderedBy_sorted coord pool)
  have fits : (orderedBy Span.hi spans).length ≤ spans.length := by simp [orderedBy]
  exact greedy_min coord _ sorted _ _ fits (orderedBy_sorted ..) witness
    (fun x listed => List.mem_reverse.mpr ((mem_orderedBy ..).mpr (allowed x listed)))
    (fun s listed => hits s ((mem_orderedBy ..).mp listed))

private def deadRequests (requests : List Reading) : List Reading :=
  requests.filter fun q => !q.live

private theorem mem_deadRequests (requests : List Reading) (q : Reading) :
    q ∈ deadRequests requests ↔ q ∈ requests ∧ q.live = false := by
  simp [deadRequests]

private def missedRequests (anchor : Fin (p+1)) (dead : List Reading) : List Reading :=
  dead.filter fun q => !uses q anchor

private theorem mem_missedRequests (anchor : Fin (p+1)) (dead : List Reading) (q : Reading) :
    q ∈ missedRequests anchor dead ↔ q ∈ dead ∧ ¬q.Uses p anchor := by
  simp [missedRequests,← uses_exact]

private def rightResidue (p : Nat) (q : Reading) : Nat :=
  let stop := (residue p (q.column-q.age)).val + min (p+1) (2*q.age+1)
  if stop < p+1 then stop else stop-(p+1)

private theorem rightResidue_lt (p : Nat) (q : Reading) : rightResidue p q < p+1 := by
  have start := (residue p (q.column-q.age)).isLt
  have len : min (p+1) (2*q.age+1) ≤ p+1 := Nat.min_le_left ..
  unfold rightResidue
  dsimp only
  split <;> omega

private def rightAfter (anchor : Fin (p+1)) (r : Nat) : Nat :=
  if anchor.val < r then r-anchor.val else r+(p+1)-anchor.val

private theorem rotateRight_arithmetic (n a start width : Nat) (aBound : a < n) (startBound : start < n)
    (widthBound : width ≤ n) (positive : 0 < width)
    (missed : ¬(if start ≤ a then a-start else a+n-start) < width) :
    let r := if start+width < n then start+width else start+width-n
    (if a ≤ start then start-a else start+n-a)+width = (if a < r then r-a else r+n-a) := by
  dsimp only
  by_cases side : start ≤ a <;> by_cases other : a ≤ start <;> by_cases wraps : start+width < n <;>
    simp only [side,other,wraps,if_true,if_false] at missed ⊢ <;> split <;> omega

private theorem cutSpan_right (anchor : Fin (p+1)) (q : Reading) (missed : ¬q.Uses p anchor) :
    (cutSpan anchor q).hi = rightAfter anchor (rightResidue p q) := by
  rw [uses_offset] at missed
  let start := residue p (q.column-q.age)
  let len := min (p+1) (2*q.age+1)
  have positive : 0 < len := by simp [len,Nat.lt_min]
  exact rotateRight_arithmetic _ _ _ _ anchor.isLt start.isLt (Nat.min_le_left ..) positive missed

private def rotateSpans (anchor : Fin (p+1)) (sorted : List Reading) : List Span :=
  (rotateOrder (fun q => decide (anchor.val < rightResidue p q)) (missedRequests anchor sorted)).map (cutSpan anchor)

private theorem rotateSpans_exact (anchor : Fin (p+1)) (dead : List Reading) :
    rotateSpans anchor (orderedBy (rightResidue p) dead) =
      orderedBy Span.hi ((missedRequests anchor dead).map (cutSpan anchor)) := by
  have plan : rotateOrder (fun q => decide (anchor.val < rightResidue p q))
      (orderedBy (rightResidue p) (missedRequests anchor dead)) =
      orderedBy (fun q => (cutSpan anchor q).hi) (missedRequests anchor dead) := by
    apply orderedBy_rotate
    · intro x hasX y hasY same
      rw [cutSpan_right anchor x ((mem_missedRequests ..).mp hasX).2,
        cutSpan_right anchor y ((mem_missedRequests ..).mp hasY).2]
      have aBound := anchor.isLt
      have xBound := rightResidue_lt p x
      have yBound := rightResidue_lt p y
      by_cases xSide : anchor.val < rightResidue p x <;> by_cases ySide : anchor.val < rightResidue p y <;>
        simp [rightAfter,xSide,ySide] at same ⊢ <;> omega
    · intro x hasX y hasY left right
      rw [cutSpan_right anchor x ((mem_missedRequests ..).mp hasX).2,
        cutSpan_right anchor y ((mem_missedRequests ..).mp hasY).2]
      have aBound := anchor.isLt
      have xBound := rightResidue_lt p x
      have yBound := rightResidue_lt p y
      have xSide : ¬anchor.val < rightResidue p x := of_decide_eq_false left
      have ySide : anchor.val < rightResidue p y := of_decide_eq_true right
      simp [rightAfter,xSide,ySide]
      omega
  unfold rotateSpans
  rw [show missedRequests anchor (orderedBy (rightResidue p) dead) =
      orderedBy (rightResidue p) (missedRequests anchor dead) from orderedBy_filter ..,plan]
  exact List.map_mergeSort (fun _ _ _ _ => rfl)

private def Covers (qs : List Reading) (points : List (Fin (p+1))) : Prop :=
  ∀ q ∈ qs, ∃ i ∈ points, q.Uses p i

private def anchorSolveWith
    (linear : (Fin (p+1) → Nat) → List (Fin (p+1)) → List Span → Option (List (Fin (p+1))))
    (pool : List (Fin (p+1))) (dead : List Reading) (anchor : Fin (p+1)) :
    Option (List (Fin (p+1))) :=
  (linear (offset anchor) pool ((missedRequests anchor dead).map (cutSpan anchor))).map (anchor :: ·)

private def anchorSolve {p : Nat} := @anchorSolveWith p solveLine

private structure CutArc (p : Nat) where
  start : Fin (p+1)
  width : Nat
  right : Nat

private def CutArc.prepare (p : Nat) (q : Reading) : CutArc p :=
  let start := residue p (q.column-q.age)
  let width := min (p+1) (2*q.age+1)
  let stop := start.val+width
  ⟨start,width,if stop < p+1 then stop else stop-(p+1)⟩

private def CutArc.missed (anchor : Fin (p+1)) (arc : CutArc p) : Bool :=
  decide (arc.width ≤ offset arc.start anchor)

private theorem CutArc.missed_exact (anchor : Fin (p+1)) (q : Reading) :
    (CutArc.prepare p q).missed anchor = !uses q anchor := by
  have hit := (uses_exact q anchor).trans (uses_offset q anchor)
  unfold CutArc.missed
  cases bit : uses q anchor with
  | false =>
    exact decide_eq_true (Nat.le_of_not_gt fun inside => Bool.noConfusion (bit.symm.trans (hit.mpr inside)))
  | true =>
    exact decide_eq_false (Nat.not_le_of_lt (hit.mp bit))

private def CutArc.span (anchor : Fin (p+1)) (arc : CutArc p) : Span :=
  let lo := offset anchor arc.start
  ⟨lo,lo+arc.width⟩

private def CutArc.rotate (anchor : Fin (p+1)) (arcs : List (CutArc p)) : List Span :=
  (rotateOrder (fun arc => decide (anchor.val < arc.right)) (arcs.filter (CutArc.missed anchor))).map
    (CutArc.span anchor)

private theorem CutArc.rotate_exact (anchor : Fin (p+1)) (qs : List Reading) :
    CutArc.rotate anchor (qs.map (CutArc.prepare p)) = rotateSpans anchor qs := by
  simp only [CutArc.rotate,rotateSpans,rotateOrder,List.filter_map,Function.comp_def,CutArc.missed_exact,
    missedRequests,List.map_append,List.map_map]
  rfl

private structure CutLayout (p : Nat) where
  points : List (Fin (p+1))
  arcs : List (CutArc p)

private def CutLayout.prepare (pool : List (Fin (p+1))) (dead : List Reading) : CutLayout p :=
  ⟨orderedBy Fin.val pool,orderedBy CutArc.right (dead.map (CutArc.prepare p))⟩

private def CutLayout.solve (layout : CutLayout p) (anchor : Fin (p+1)) : Option (List (Fin (p+1))) :=
  (sweep (offset anchor) none none (rotateCandidates anchor layout.points) (CutArc.rotate anchor layout.arcs)).map
    (anchor :: ·)

private theorem CutLayout.solve_exact (pool : List (Fin (p+1))) (dead : List Reading) (anchor : Fin (p+1)) :
    (CutLayout.prepare pool dead).solve anchor = anchorSolve pool dead anchor := by
  have sorted : (orderedBy (rightResidue p) dead).map (CutArc.prepare p) =
      orderedBy CutArc.right (dead.map (CutArc.prepare p)) := List.map_mergeSort (fun _ _ _ _ => rfl)
  simp only [CutLayout.solve,CutLayout.prepare,← sorted,CutArc.rotate_exact,rotateCandidates_exact,
    rotateSpans_exact,anchorSolve,anchorSolveWith,solveLine]

private theorem anchorSolve_sound (pool : List (Fin (p+1))) (dead : List Reading) (anchor : Fin (p+1))
    (included : anchor ∈ pool) (points : List (Fin (p+1))) (found : anchorSolve pool dead anchor = some points) :
    (∀ i ∈ points, i ∈ pool) ∧ Covers dead points := by
  obtain ⟨tail,hit,rfl⟩ := Option.map_eq_some'.mp found
  obtain ⟨allowed,covers⟩ := solveLine_sound (offset anchor) _ _ tail hit
  constructor
  · intro i member
    rcases List.mem_cons.mp member with rfl | later
    · exact included
    · exact allowed i later
  · intro q listed
    cases passed : uses q anchor with
    | true => exact ⟨anchor,List.mem_cons_self,(uses_exact ..).mp passed⟩
    | false =>
      have missed : ¬q.Uses p anchor := fun h => Bool.noConfusion (((uses_exact ..).mpr h).symm.trans passed)
      have used := (mem_missedRequests anchor dead q).mpr ⟨listed,missed⟩
      obtain ⟨i,member,within⟩ := covers _ (List.mem_map_of_mem used)
      exact ⟨i,List.mem_cons_of_mem _ member,(cutSpan_exact anchor q missed i).mp within⟩

private theorem anchorSolve_min (pool : List (Fin (p+1))) (dead : List Reading) (witness : List (Fin (p+1)))
    (allowed : ∀ i ∈ witness, i ∈ pool) (covers : Covers dead witness) (anchor : Fin (p+1))
    (inWitness : anchor ∈ witness) :
    ∃ points, anchorSolve pool dead anchor = some points ∧ points.length ≤ witness.length := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem inWitness
  have allowedRest (i : Fin (p+1)) (used : i ∈ before++after) : i ∈ pool :=
    allowed i ((List.mem_append.mp used).elim (List.mem_append_left _)
      (fun later => List.mem_append_right _ (List.mem_cons_of_mem _ later)))
  have hits : Hits (offset anchor) ((missedRequests anchor dead).map (cutSpan anchor)) (before++after) := by
    intro span listed
    obtain ⟨q,used,rfl⟩ := List.mem_map.mp listed
    obtain ⟨inDead,missed⟩ := (mem_missedRequests anchor dead q).mp used
    obtain ⟨i,inInput,hit⟩ := covers q inDead
    refine ⟨i,?_,(cutSpan_exact anchor q missed i).mpr hit⟩
    rcases List.mem_append.mp inInput with earlier | later
    · exact List.mem_append_left _ earlier
    · rcases List.mem_cons.mp later with rfl | next
      · exact (missed hit).elim
      · exact List.mem_append_right _ next
  obtain ⟨tail,found,bound⟩ := solveLine_min (offset anchor) pool _ (before++after) allowedRest hits
  refine ⟨anchor::tail,by simp [anchorSolve,anchorSolveWith,found],?_⟩
  simp only [List.length_cons,List.length_append] at bound ⊢
  omega

private def shorter (a b : Option (List α)) : Option (List α) :=
  match a,b with
  | none, _ => b
  | some _, none => a
  | some x, some y => if x.length ≤ y.length then a else b

private theorem shorter_origin (a b : Option (List α)) (points : List α)
    (found : shorter a b = some points) : a = some points ∨ b = some points := by
  cases a with
  | none => exact .inr found
  | some x =>
    cases b with
    | none => exact .inl found
    | some y =>
      by_cases ordered : x.length ≤ y.length
      · exact .inl (by simpa only [shorter,if_pos ordered] using found)
      · exact .inr (by simpa only [shorter,if_neg ordered] using found)

private theorem shorter_left (a b : Option (List α)) (left : List α) (found : a = some left) :
    ∃ points, shorter a b = some points ∧ points.length ≤ left.length := by
  subst a
  cases b with
  | none => exact ⟨left,rfl,Nat.le_refl _⟩
  | some right =>
    by_cases ordered : left.length ≤ right.length
    · exact ⟨left,by simp [shorter,ordered],Nat.le_refl _⟩
    · exact ⟨right,by simp [shorter,ordered],by omega⟩

private theorem shorter_right (a b : Option (List α)) (right : List α) (found : b = some right) :
    ∃ points, shorter a b = some points ∧ points.length ≤ right.length := by
  subst b
  cases a with
  | none => exact ⟨right,rfl,Nat.le_refl _⟩
  | some left =>
    by_cases ordered : left.length ≤ right.length
    · exact ⟨left,by simp [shorter,ordered],ordered⟩
    · exact ⟨right,by simp [shorter,ordered],Nat.le_refl _⟩

private def shortest (trial : α → Option (List β)) : List α → Option (List β)
  | [] => none
  | a::rest => shorter (trial a) (shortest trial rest)

private theorem shortest_origin (trial : α → Option (List β)) (candidates : List α) (points : List β)
    (found : shortest trial candidates = some points) : ∃ a ∈ candidates, trial a = some points := by
  induction candidates with
  | nil => contradiction
  | cons a rest ih =>
    rcases shorter_origin _ _ points found with here | later
    · exact ⟨a,List.mem_cons_self,here⟩
    · obtain ⟨b,member,hit⟩ := ih later
      exact ⟨b,List.mem_cons_of_mem _ member,hit⟩

private theorem shortest_le (trial : α → Option (List β)) (candidates : List α) (a : α) (member : a ∈ candidates)
    (witness : List β) (found : trial a = some witness) :
    ∃ points, shortest trial candidates = some points ∧ points.length ≤ witness.length := by
  induction candidates with
  | nil => contradiction
  | cons head rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact shorter_left _ _ witness found
    · obtain ⟨current,hit,length⟩ := ih later
      obtain ⟨points,answer,short⟩ := shorter_right (trial head) _ current hit
      exact ⟨points,answer,Nat.le_trans short length⟩

private def solveMinWith (p : Nat)
    (trial : List (Fin (p+1)) → List Reading → Fin (p+1) → Option (List (Fin (p+1))))
    (requests : List Reading) : Option (List (Fin (p+1))) :=
  match deadRequests requests with
  | [] => some []
  | q::rest =>
    let pool := candidates p requests
    shortest (trial pool (q::rest)) (pool.filter (uses q))

/-- The endpoint-sweep solver with independently sorted cuts. -/
def solveMinSorted (p : Nat) (requests : List Reading) : Option (List (Fin (p+1))) :=
  solveMinWith p anchorSolve requests

/-- Minimize the number of dead residues with one shared sort of each circular order. -/
def solveMin (p : Nat) (requests : List Reading) : Option (List (Fin (p+1))) :=
  match deadRequests requests with
  | [] => some []
  | q::rest =>
    let pool := candidates p requests
    let layout := CutLayout.prepare pool (q::rest)
    shortest layout.solve (pool.filter (uses q))

theorem solveMin_eq_sorted (p : Nat) (requests : List Reading) :
    solveMin p requests = solveMinSorted p requests := by
  cases dead : deadRequests requests with
  | nil => simp [solveMin,solveMinSorted,solveMinWith,dead]
  | cons q rest =>
    simp only [solveMin,solveMinSorted,solveMinWith,dead]
    congr 1
    funext anchor
    exact CutLayout.solve_exact _ _ anchor

/-- The filtering version of the minimum solver, retained for comparison. -/
def solveMinReference (p : Nat) (requests : List Reading) : Option (List (Fin (p+1))) :=
  solveMinWith p (anchorSolveWith solveLineReference) requests

theorem solveMin_eq_reference (p : Nat) (requests : List Reading) :
    solveMin p requests = solveMinReference p requests := by
  have same : @anchorSolve p = anchorSolveWith solveLineReference := by
    funext pool dead anchor
    simp only [anchorSolve,anchorSolveWith,solveLine_eq_reference]
  rw [solveMin_eq_sorted,solveMinSorted,solveMinReference,same]

private theorem witness_iff (requests : List Reading) (points : List (Fin (p+1))) :
    Fits requests (SparseRow.ofZeros p points).alive ↔
      (∀ i ∈ points, Permitted p requests i) ∧ Covers (deadRequests requests) points := by
  rw [fits_constraints]
  constructor
  · rintro ⟨alive,dead⟩
    constructor
    · intro i present q listed live used
      exact (SparseRow.ofZeros_alive p points i).mp (alive q listed live i used) present
    · intro q listed
      obtain ⟨seen,off⟩ := (mem_deadRequests ..).mp listed
      obtain ⟨i,used,value⟩ := dead q seen off
      refine ⟨i,?_,used⟩
      apply Classical.byContradiction
      intro absent
      exact Bool.noConfusion (((SparseRow.ofZeros_alive p points i).mpr absent).symm.trans value)
  · rintro ⟨allowed,covers⟩
    constructor
    · intro q listed live i used
      exact (SparseRow.ofZeros_alive p points i).mpr (fun found => allowed i found q listed live used)
    · intro q listed dead
      obtain ⟨i,present,used⟩ := covers q ((mem_deadRequests ..).mpr ⟨listed,dead⟩)
      exact ⟨i,used,Bool.eq_false_iff.mpr (fun on => (SparseRow.ofZeros_alive p points i).mp on present)⟩

theorem solveMin_sound {p : Nat} {requests : List Reading} {points : List (Fin (p+1))}
    (found : solveMin p requests = some points) : Fits requests (SparseRow.ofZeros p points).alive := by
  apply (witness_iff ..).mpr
  cases dead : deadRequests requests with
  | nil =>
    have empty : [] = points := by simpa [solveMin_eq_sorted,solveMinSorted,solveMinWith,dead] using found
    subst points
    simp [dead,Covers]
  | cons q rest =>
    have hit : shortest (anchorSolve (candidates p requests) (q::rest))
        ((candidates p requests).filter (uses q)) = some points := by
      simpa [solveMin_eq_sorted,solveMinSorted,solveMinWith,dead] using found
    obtain ⟨a,member,chosen⟩ := shortest_origin _ _ _ hit
    obtain ⟨allowed,covers⟩ := anchorSolve_sound _ _ a (List.mem_filter.mp member).1 points chosen
    exact ⟨fun i used => ((mem_candidates ..).mp (allowed i used)).2,by simpa [dead] using covers⟩

private theorem solveMin_le {p : Nat} (requests : List Reading) (witness : List (Fin (p+1)))
    (feasible : Fits requests (SparseRow.ofZeros p witness).alive) :
    ∃ points, solveMin p requests = some points ∧ points.length ≤ witness.length := by
  let projected := witness.map (representative requests)
  let pool := candidates p requests
  obtain ⟨allowed,covers⟩ := (witness_iff ..).mp feasible
  have reprAllowed (i : Fin (p+1)) (inList : i ∈ projected) : i ∈ pool := by
    obtain ⟨src,member,rfl⟩ := List.mem_map.mp inList
    exact representative_candidate requests src (allowed src member)
  have reprCovers : Covers (deadRequests requests) projected := by
    intro q listed
    obtain ⟨src,member,hit⟩ := covers q listed
    exact ⟨representative requests src,List.mem_map_of_mem member,
      (representative_uses requests q ((mem_deadRequests ..).mp listed).1 src).mpr hit⟩
  cases dead : deadRequests requests with
  | nil => exact ⟨[],by simp [solveMin_eq_sorted,solveMinSorted,solveMinWith,dead],Nat.zero_le _⟩
  | cons q rest =>
    have projectedCovers : Covers (q::rest) projected := dead ▸ reprCovers
    obtain ⟨a,member,usesAnchor⟩ := projectedCovers q List.mem_cons_self
    obtain ⟨trial,hit,bound⟩ := anchorSolve_min pool (q::rest) projected reprAllowed projectedCovers a member
    have included : a ∈ pool.filter (uses q) :=
      List.mem_filter.mpr ⟨reprAllowed a member,(uses_exact ..).mpr usesAnchor⟩
    obtain ⟨points,found,short⟩ := shortest_le (anchorSolve pool (q::rest)) _ a included trial hit
    refine ⟨points,?_,Nat.le_trans short ?_⟩
    · simpa [solveMin_eq_sorted,solveMinSorted,solveMinWith,dead,pool] using found
    · simpa [projected] using bound

/-- The number of distinct dead sites in one period of a row. This
reference count is used in the specification of the endpoint solver. -/
def zeroCount (row : Row p) : Nat := ((List.finRange (p+1)).filter fun i => !row i).length

private theorem encode_fit {row : Row p} {requests : List Reading} (fit : Fits requests row) :
    Fits requests (SparseRow.encode p row).alive := by
  have same : (SparseRow.encode p row).alive = row := funext (SparseRow.alive_encode p row)
  rwa [same]

theorem solveMin_complete (p : Nat) (requests : List Reading) :
    (solveMin p requests).isSome = true ↔ ∃ row : Row p, Fits requests row := by
  constructor
  · intro chosen
    obtain ⟨points,found⟩ := Option.isSome_iff_exists.mp chosen
    exact ⟨_,solveMin_sound found⟩
  · rintro ⟨row,fit⟩
    obtain ⟨answer,found,_⟩ := solveMin_le requests _ (encode_fit fit)
    exact Option.isSome_iff_exists.mpr ⟨answer,found⟩

theorem solveMin_conflict (p : Nat) (requests : List Reading) :
    solveMin p requests = none ↔ ∃ q ∈ requests, q.live = false ∧
      ∀ i, q.Uses p i → ∃ r ∈ requests, r.live = true ∧ r.Uses p i := by
  rw [← solve_conflict]
  have same := (solveMin_complete p requests).trans (solve_complete p requests).symm
  cases a : solveMin p requests <;> cases b : solve p requests <;> simp_all

/-- No fitting row of this period has fewer distinct dead residues. -/
theorem solveMin_optimal {requests : List Reading} {points : List (Fin (p+1))}
    (found : solveMin p requests = some points) (row : Row p) (fit : Fits requests row) :
    points.length ≤ zeroCount row := by
  obtain ⟨answer,hit,bound⟩ := solveMin_le requests _ (encode_fit fit)
  cases Option.some.inj (found.symm.trans hit)
  exact bound

theorem solveMin_count {requests : List Reading} {points : List (Fin (p+1))}
    (found : solveMin p requests = some points) :
    zeroCount (SparseRow.ofZeros p points).alive = points.length := by
  apply Nat.le_antisymm
  · apply nodup_length_of_subset _ _ ((finRange_distinct _).filter _)
    intro i member
    have dead := (List.mem_filter.mp member).2
    apply Classical.byContradiction
    intro absent
    simp [(SparseRow.ofZeros_alive p points i).mpr absent] at dead
  · exact solveMin_optimal found _ (solveMin_sound found)

theorem solveMin_size {requests : List Reading} {points : List (Fin (p+1))}
    (found : solveMin p requests = some points) : points.length ≤ (requests.filter fun q => !q.live).length := by
  have feasible := (solve_complete p requests).mpr ⟨_,solveMin_sound found⟩
  obtain ⟨baseline,hit⟩ := Option.isSome_iff_exists.mp feasible
  obtain ⟨answer,chosen,bound⟩ := solveMin_le requests baseline (solve_sound hit)
  cases Option.some.inj (found.symm.trans chosen)
  exact (solve_size hit) ▸ bound

def compileMin (p : Nat) (origin : Int) (requests : List Reading) : Option (FrontProgram p) :=
  (solveMin p requests).map fun points => ⟨SparseRow.ofZeros p points,origin,0⟩

theorem compileMin_optimal (rule : Rule) (supported : rule = life ∨ rule = highLife) {origin : Int}
    {requests : List Reading} {program : FrontProgram p} (found : compileMin p origin requests = some program) :
    program.origin = origin ∧ program.time = 0 ∧ Holds rule origin requests program.initial ∧
      ∀ row : Row p, Holds rule origin requests (rowSeed origin (fun x => row (residue p x))) →
        zeroCount program.row.alive ≤ zeroCount row := by
  obtain ⟨points,hit,rfl⟩ := Option.map_eq_some'.mp found
  refine ⟨rfl,rfl,(fits_physical rule supported origin requests _).mp (solveMin_sound hit),?_⟩
  intro row feasible
  rw [show zeroCount (SparseRow.ofZeros p points).alive = points.length from solveMin_count hit]
  exact solveMin_optimal hit row ((fits_physical rule supported origin requests row).mpr feasible)

theorem compileMin_complete (rule : Rule) (supported : rule = life ∨ rule = highLife) (p : Nat) (origin : Int)
    (requests : List Reading) : (compileMin p origin requests).isSome = true ↔
      ∃ row : Row p, Holds rule origin requests (rowSeed origin (fun x => row (residue p x))) := by
  simp only [compileMin,Option.isSome_map',solveMin_complete,fits_physical rule supported origin]

end CVLab.PeriodicColumns.FrontInverse
