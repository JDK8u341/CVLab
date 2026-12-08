import CVLab.PeriodicFrontInverse
import CVLab.BoundedOrdinalJump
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

/-- Reference preparation checking every observation at each endpoint. -/
def candidatesByCheck (p : Nat) (requests : List Reading) : List (Fin (p+1)) :=
  (endpoints p requests).filterMap fun i =>
    if fits : i < p+1 then
      if permitted requests ⟨i,fits⟩ then some ⟨i,fits⟩ else none
    else none

private def freeAt (frontier : Nat) (pending : List Span) (x : Nat) : Bool :=
  decide (frontier ≤ x) && !(pending.any fun span => decide (span.has x))

private theorem freeAt_exact (frontier : Nat) (pending : List Span) (x : Nat) :
    freeAt frontier pending x = true ↔ frontier ≤ x ∧ ∀ s ∈ pending, ¬s.has x := by
  simp [freeAt,List.any_eq_false]

private def consumeBlocked (position frontier : Nat) : List Span → Nat × List Span
  | [] => (frontier,[])
  | span::rest =>
    if span.lo ≤ position then consumeBlocked position (max frontier span.hi) rest
    else (frontier,span::rest)

private theorem consumeBlocked_exact (position frontier : Nat) (pending : List Span)
    (ordered : pending.Pairwise (fun a b => a.lo ≤ b.lo)) :
    let after := consumeBlocked position frontier pending
    after.2.Pairwise (fun a b => a.lo ≤ b.lo) ∧
      (∀ s ∈ after.2, position < s.lo) ∧
      ∀ x, position ≤ x → freeAt after.1 after.2 x = freeAt frontier pending x := by
  induction pending generalizing frontier with
  | nil => exact ⟨.nil,by simp [consumeBlocked],fun _ _ => rfl⟩
  | cons span rest ih =>
    by_cases reached : span.lo ≤ position
    · rw [consumeBlocked,if_pos reached]
      obtain ⟨sorted,behind,known⟩ := ih (max frontier span.hi) (List.pairwise_cons.mp ordered).2
      refine ⟨sorted,behind,fun x grows => (known x grows).trans ?_⟩
      have starts : span.lo ≤ x := Nat.le_trans reached grows
      apply Bool.eq_iff_iff.mpr
      simp only [freeAt_exact,Nat.max_le,List.forall_mem_cons,Span.has,starts,true_and,Nat.not_lt,and_assoc]
    · rw [consumeBlocked,if_neg reached]
      refine ⟨ordered,?_,fun _ _ => rfl⟩
      intro s member
      rcases List.mem_cons.mp member with rfl | later
      · exact Nat.lt_of_not_ge reached
      · exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge reached) (List.rel_of_pairwise_cons ordered later)

private def scanFree (frontier : Nat) (pending : List Span) : List Nat → List Nat
  | [] => []
  | position::rest =>
    let (right,unstarted) := consumeBlocked position frontier pending
    if right ≤ position then position :: scanFree right unstarted rest else scanFree right unstarted rest

private theorem consumeBlocked_length (position frontier : Nat) (pending : List Span) :
    (consumeBlocked position frontier pending).2.length ≤ pending.length := by
  induction pending generalizing frontier with
  | nil => simp [consumeBlocked]
  | cons span rest ih =>
    by_cases reached : span.lo ≤ position
    · rw [consumeBlocked,if_pos reached]
      exact Nat.le_trans (ih _) (Nat.le_succ _)
    · simp [consumeBlocked,reached]

/-- Count each endpoint visit and each cursor iteration over the live pieces. -/
private def scanFreeSteps (frontier : Nat) (pending : List Span) : List Nat → Nat
  | [] => 0
  | position::rest =>
    let (right,unstarted) := consumeBlocked position frontier pending
    2 + (pending.length-unstarted.length) + scanFreeSteps right unstarted rest

private theorem scanFreeSteps_bound (frontier : Nat) (pending : List Span) (positions : List Nat) :
    scanFreeSteps frontier pending positions ≤ pending.length + 2*positions.length := by
  induction positions generalizing frontier pending with
  | nil => simp [scanFreeSteps]
  | cons position rest ih =>
    cases shifted : consumeBlocked position frontier pending with
    | mk right unstarted =>
      have size := consumeBlocked_length position frontier pending
      rw [shifted] at size
      change unstarted.length ≤ pending.length at size
      have later := ih right unstarted
      simp only [scanFreeSteps,shifted,List.length_cons]
      omega

private theorem scanFree_exact (frontier : Nat) (pending : List Span) (positions : List Nat)
    (sorted : positions.Pairwise (· ≤ ·)) (ordered : pending.Pairwise (fun a b => a.lo ≤ b.lo)) :
    scanFree frontier pending positions = positions.filter (freeAt frontier pending) := by
  induction positions generalizing frontier pending with
  | nil => rfl
  | cons position rest ih =>
    cases step : consumeBlocked position frontier pending with
    | mk right unstarted =>
      obtain ⟨stillSorted,behind,equivalent⟩ := consumeBlocked_exact position frontier pending ordered
      rw [step] at stillSorted behind equivalent
      have restEq : rest.filter (freeAt right unstarted) = rest.filter (freeAt frontier pending) :=
        List.filter_congr (fun x member => equivalent x (List.rel_of_pairwise_cons sorted member))
      have now : freeAt frontier pending position = decide (right ≤ position) := by
        rw [← equivalent position (Nat.le_refl _)]
        apply Bool.eq_iff_iff.mpr
        simp only [freeAt_exact,decide_eq_true_eq]
        exact ⟨And.left,fun clears => ⟨clears,fun s member used => Nat.not_lt_of_ge used.1 (behind s member)⟩⟩
      rw [scanFree,step,List.filter_cons,now]
      simp only [decide_eq_true_eq,ih right unstarted (List.pairwise_cons.mp sorted).2 stillSorted,restEq]

private structure EndpointLayout where
  points : List Nat
  forbidden : List Span

private def EndpointLayout.prepare (p : Nat) (requests : List Reading) : EndpointLayout :=
  let expanded := requests.map fun q => (q.live,q.spans p)
  let points := 0 :: (expanded.flatMap Prod.snd).flatMap fun s => [s.lo,s.hi]
  let live := (expanded.filter Prod.fst).flatMap Prod.snd
  ⟨points,live.mergeSort fun a b => decide (a.lo ≤ b.lo)⟩

private theorem EndpointLayout.points_exact (p : Nat) (requests : List Reading) :
    (EndpointLayout.prepare p requests).points = endpoints p requests := by
  simp [EndpointLayout.prepare,endpoints,List.flatMap_map,Function.comp_def]

private theorem EndpointLayout.forbidden_exact (p : Nat) (requests : List Reading) :
    (EndpointLayout.prepare p requests).forbidden = blocked p requests := by
  simp [EndpointLayout.prepare,blocked,List.filter_map,List.flatMap_map,Function.comp_def]

private def EndpointLayout.directory (layout : EndpointLayout) : Std.TreeSet Nat :=
  let points := layout.points.mergeSort (fun a b => decide (a ≤ b))
  Std.TreeSet.ofList (scanFree 0 layout.forbidden points)

private theorem candidateDirectory_exact (p : Nat) (requests : List Reading) (i : Fin (p+1)) :
    (EndpointLayout.prepare p requests).directory.contains i.val = true ↔
      i.val ∈ endpoints p requests ∧ Permitted p requests i := by
  simp only [EndpointLayout.directory,EndpointLayout.points_exact,EndpointLayout.forbidden_exact]
  rw [scanFree_exact _ _ _
    ((List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (fun _ _ _ => by simp; omega) (fun _ _ => by simp; omega) _).imp of_decide_eq_true)
    (blocked_ordered p requests)]
  simp only [Std.TreeSet.contains_ofList,List.contains_iff_mem,List.mem_filter,List.mem_mergeSort,
    freeAt_exact,Nat.zero_le,true_and,not_blocked]

/-- Prepare allowed endpoints by one ordered sweep and restore the source order. -/
def candidates (p : Nat) (requests : List Reading) : List (Fin (p+1)) :=
  let layout := EndpointLayout.prepare p requests
  let directory := layout.directory
  layout.points.filterMap fun i =>
    if fits : i < p+1 then
      if directory.contains i then some ⟨i,fits⟩ else none
    else none

theorem candidates_exact (p : Nat) (requests : List Reading) :
    candidates p requests = candidatesByCheck p requests := by
  have sameFilterMap {α β : Type} (xs : List α) (f g : α → Option β) (same : ∀ a ∈ xs, f a = g a) :
      xs.filterMap f = xs.filterMap g := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      rw [List.filterMap_cons,List.filterMap_cons,same a List.mem_cons_self,
        ih (fun b mem => same b (List.mem_cons_of_mem _ mem))]
  simp only [candidates,candidatesByCheck,EndpointLayout.points_exact]
  apply sameFilterMap
  intro i listed
  by_cases fits : i < p+1
  · have same : (EndpointLayout.prepare p requests).directory.contains i = permitted requests ⟨i,fits⟩ := by
      apply Bool.eq_iff_iff.mpr
      have identified : (EndpointLayout.prepare p requests).directory.contains i = true ↔ Permitted p requests ⟨i,fits⟩ := by
        simpa only [listed,true_and] using candidateDirectory_exact p requests ⟨i,fits⟩
      exact identified.trans (permitted_exact requests ⟨i,fits⟩).symm
    rw [dif_pos fits,dif_pos fits,same]
  · simp [fits]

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
    (candidates p requests).length ≤ 4*requests.length+1 := by
  rw [candidates_exact]
  exact Nat.le_trans (List.length_filterMap_le _ _) (endpoints_length p requests)

private theorem mem_candidates (requests : List Reading) (i : Fin (p+1)) :
    i ∈ candidates p requests ↔ i.val ∈ endpoints p requests ∧ Permitted p requests i := by
  rw [candidates_exact,candidatesByCheck,List.mem_filterMap]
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

/-- Greatest listed endpoint at most `i`, using zero when there is none. -/
def maxBelow (i : Nat) (xs : List Nat) : Nat :=
  (xs.filter fun j => decide (j ≤ i)).foldr max 0

theorem maxBelow_spec (i : Nat) (xs : List Nat) :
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

private def rightDistance (right : Nat) (i : Fin (p+1)) : Nat :=
  if i.val < right then right-i.val else right+(p+1)-i.val

private theorem arcDistance_arithmetic (n start width i : Nat) (startBound : start < n)
    (iBound : i < n) (widthBound : width ≤ n) (positive : 0 < width) :
    let r := if start+width < n then start+width else start+width-n
    let fromStart := if start ≤ i then i-start else i+n-start
    let fromRight := if i < r then r-i else r+n-i
    (fromRight ≤ width ↔ fromStart < width) ∧
      (fromStart < width → fromRight + fromStart = width) := by
  dsimp only
  by_cases wraps : start+width < n <;> by_cases forward : start ≤ i <;>
    simp only [wraps,forward,if_true,if_false] <;> split <;> omega

private theorem arcDistance_exact (q : Reading) (i : Fin (p+1)) :
    let arc := CutArc.prepare p q
    (rightDistance arc.right i ≤ arc.width ↔ q.Uses p i) ∧
      (q.Uses p i → rightDistance arc.right i + offset arc.start i = arc.width) := by
  rw [uses_offset]
  have positive : 0 < min (p+1) (2*q.age+1) := by simp [Nat.lt_min]
  exact arcDistance_arithmetic _ _ _ _ (residue p (q.column-q.age)).isLt i.isLt (Nat.min_le_left ..) positive

private theorem arcOffset_order (anchor : Fin (p+1)) (q : Reading) (missed : ¬q.Uses p anchor)
    (x y : Fin (p+1)) (atX : q.Uses p x) (atY : q.Uses p y)
    (near : rightDistance (rightResidue p q) x ≤ rightDistance (rightResidue p q) y) :
    offset anchor y ≤ offset anchor x := by
  let arc := CutArc.prepare p q
  have xDistance := (arcDistance_exact q x).2 atX
  have yDistance := (arcDistance_exact q y).2 atY
  have order (i : Fin (p+1)) (inside : q.Uses p i) :
      offset arc.start i = offset anchor i - offset anchor arc.start := by
    have lo := ((cutSpan_exact anchor q missed i).mpr inside).1
    exact (offset_rotation anchor arc.start i).trans (if_pos lo)
  have xLo := ((cutSpan_exact anchor q missed x).mpr atX).1
  have yLo := ((cutSpan_exact anchor q missed y).mpr atY).1
  change offset anchor arc.start ≤ offset anchor x at xLo
  change offset anchor arc.start ≤ offset anchor y at yLo
  change rightDistance arc.right x ≤ rightDistance arc.right y at near
  change rightDistance arc.right x + offset arc.start x = arc.width at xDistance
  change rightDistance arc.right y + offset arc.start y = arc.width at yDistance
  rw [order x atX] at xDistance
  rw [order y atY] at yDistance
  omega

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

private def Nearest (pool : List (Fin (p+1))) (right : Nat) : Option (Fin (p+1)) → Prop
  | none => pool = []
  | some i => i ∈ pool ∧ ∀ j ∈ pool, rightDistance right i ≤ rightDistance right j

private theorem last_greatest (xs : List (Fin (p+1))) (sorted : xs.Pairwise (fun a b => a.val ≤ b.val))
    (x : Fin (p+1)) (last : xs.getLast? = some x) : x ∈ xs ∧ ∀ y ∈ xs, y.val ≤ x.val := by
  obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp (List.head?_reverse.trans last)
  have descending := List.pairwise_reverse.mpr sorted
  rw [eq] at descending
  refine ⟨List.mem_reverse.mp (eq ▸ List.mem_cons_self),?_⟩
  intro y mem
  have inList := List.mem_reverse.mpr mem
  rw [eq] at inList
  rcases List.mem_cons.mp inList with rfl | later
  · exact Nat.le_refl _
  · exact List.rel_of_pairwise_cons descending later

private theorem nearest_split (taken pending : List (Fin (p+1))) (right : Nat)
    (sorted : (taken++pending).Pairwise (fun a b => a.val ≤ b.val))
    (before : ∀ x ∈ taken, x.val < right) (after : ∀ x ∈ pending, right ≤ x.val) :
    Nearest (taken++pending) right (taken.getLast?.or (taken++pending).getLast?) := by
  cases head : taken.getLast? with
  | none =>
    have empty : taken = [] := List.getLast?_eq_none_iff.mp head
    subst taken
    simp only [List.nil_append,List.getLast?_nil,Option.or]
    cases last : pending.getLast? with
    | none => exact List.getLast?_eq_none_iff.mp last
    | some x =>
      obtain ⟨member,maximal⟩ := last_greatest pending sorted x last
      refine ⟨member,fun y listed => ?_⟩
      have higher := maximal y listed
      simp [rightDistance,Nat.not_lt_of_ge (after x member),Nat.not_lt_of_ge (after y listed)]
      omega
  | some x =>
    obtain ⟨member,maximal⟩ := last_greatest taken (List.pairwise_append.mp sorted).1 x head
    refine ⟨List.mem_append_left _ member,fun y listed => ?_⟩
    have xBefore := before x member
    rcases List.mem_append.mp listed with earlier | later
    · have higher := maximal y earlier
      simp [rightDistance,xBefore,before y earlier]
      omega
    · have yAfter := after y later
      have fits := y.isLt
      simp [rightDistance,xBefore,Nat.not_lt_of_ge yAfter]
      omega

private def attachNearest (fallback seen : Option (Fin (p+1))) (pending : List (Fin (p+1))) :
    List (CutArc p) → List (CutArc p × Option (Fin (p+1)))
  | [] => []
  | arc::rest =>
    let (last,tail) := advancePool Fin.val arc.right seen pending
    (arc,last.or fallback) :: attachNearest fallback last tail rest

/-- Count one arc visit and the cursor checks it triggers. -/
private def attachNearestSteps (seen : Option (Fin (p+1))) (pending : List (Fin (p+1))) :
    List (CutArc p) → Nat
  | [] => 0
  | arc::rest =>
    let (last,tail) := advancePool Fin.val arc.right seen pending
    2 + (pending.length-tail.length) + attachNearestSteps last tail rest

private theorem attachNearestSteps_bound (seen : Option (Fin (p+1))) (pending : List (Fin (p+1)))
    (ordered : pending.Pairwise (fun a b => a.val ≤ b.val)) (arcs : List (CutArc p)) :
    attachNearestSteps seen pending arcs ≤ pending.length + 2*arcs.length := by
  induction arcs generalizing seen pending with
  | nil => simp [attachNearestSteps]
  | cons arc rest ih =>
    cases shifted : advancePool Fin.val arc.right seen pending with
    | mk last tail =>
      have advance := advancePool_spec Fin.val arc.right seen pending ordered
      rw [shifted] at advance
      obtain ⟨moved,split,_,_,_⟩ := advance
      have size : tail.length ≤ pending.length := by
        simpa only [split,List.length_append] using Nat.le_add_left tail.length moved.length
      have orderedTail : tail.Pairwise (fun a b => a.val ≤ b.val) :=
        (List.pairwise_append.mp (split ▸ ordered)).2.1
      have next := ih last tail orderedTail
      simp only [attachNearestSteps,shifted,List.length_cons]
      omega

private theorem attachNearest_arcs (fallback seen : Option (Fin (p+1))) (pending : List (Fin (p+1)))
    (arcs : List (CutArc p)) : (attachNearest fallback seen pending arcs).map Prod.fst = arcs := by
  induction arcs generalizing seen pending with
  | nil => rfl
  | cons arc rest ih =>
    cases step : advancePool Fin.val arc.right seen pending
    simp [attachNearest,step,ih]

private theorem attachNearest_exact (pool : List (Fin (p+1))) (arcs : List (CutArc p))
    (sorted : arcs.Pairwise (fun a b => a.right ≤ b.right))
    (taken pending : List (Fin (p+1))) (part : pool = taken++pending)
    (ordered : pool.Pairwise (fun a b => a.val ≤ b.val))
    (earlier : ∀ x ∈ taken, ∀ arc ∈ arcs, x.val < arc.right) :
    ∀ entry ∈ attachNearest pool.getLast? taken.getLast? pending arcs, Nearest pool entry.1.right entry.2 := by
  induction arcs generalizing taken pending with
  | nil => simp [attachNearest]
  | cons arc rest ih =>
    have pendingOrder := (List.pairwise_append.mp (part ▸ ordered)).2.1
    cases shifted : advancePool Fin.val arc.right taken.getLast? pending with
    | mk last tail =>
      have advance := advancePool_spec Fin.val arc.right taken.getLast? pending pendingOrder
      rw [shifted] at advance
      obtain ⟨moved,split,atLast,below,above⟩ := advance
      have partition : pool = (taken++moved)++tail := by rw [part,split,List.append_assoc]
      have latest : (taken++moved).getLast? = last := by simpa only [List.getLast?_append] using atLast.symm
      have allBelow (i : Fin (p+1)) (mem : i ∈ taken++moved) : i.val < arc.right :=
        (List.mem_append.mp mem).elim (fun old => earlier i old arc List.mem_cons_self) (below i)
      intro entry listed
      simp only [attachNearest,shifted,List.mem_cons] at listed
      rcases listed with rfl | later
      · rw [← latest,partition]
        exact nearest_split _ _ _ (partition ▸ ordered) allBelow above
      · rw [← latest] at later
        exact ih (List.pairwise_cons.mp sorted).2 _ _ partition (fun i mem t there => Nat.lt_of_lt_of_le (allBelow i mem)
            (List.rel_of_pairwise_cons sorted there)) entry later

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

private theorem offset_injective (anchor x y : Fin (p+1)) (equal : offset anchor x = offset anchor y) : x = y := by
  apply Fin.ext
  have ax := anchor.isLt
  have xx := x.isLt
  have yy := y.isLt
  unfold offset at equal
  split at equal <;> split at equal <;> omega

private def nearestPick (arc : CutArc p) (near : Option (Fin (p+1))) : Option (Fin (p+1)) :=
  near.filter fun i => decide (rightDistance arc.right i ≤ arc.width)

private theorem nearestPick_exact (q : Reading) (anchor : Fin (p+1)) (missed : ¬q.Uses p anchor)
    (pool : List (Fin (p+1))) (sorted : pool.Pairwise (fun a b => offset anchor b ≤ offset anchor a))
    (near : Option (Fin (p+1))) (nearest : Nearest pool (rightResidue p q) near) :
    nearestPick (CutArc.prepare p q) near = latest (offset anchor) pool (cutSpan anchor q) := by
  cases near with
  | none =>
    have empty : pool = [] := nearest
    subst pool
    rfl
  | some x =>
    obtain ⟨member,closest⟩ := nearest
    let arc := CutArc.prepare p q
    by_cases fits : rightDistance arc.right x ≤ arc.width
    · have hit := (arcDistance_exact q x).1.mp fits
      have inside := (cutSpan_exact anchor q missed x).mpr hit
      have doable : (latest (offset anchor) pool (cutSpan anchor q)).isSome = true :=
        List.find?_isSome.mpr ⟨x,member,decide_eq_true inside⟩
      obtain ⟨y,selected⟩ := Option.isSome_iff_exists.mp doable
      have atY := (latest_sound (offset anchor) pool (cutSpan anchor q) y selected)
      have lower := latest_max (offset anchor) pool (cutSpan anchor q) y sorted selected x member inside
      have upper := arcOffset_order anchor q missed x y hit
        ((cutSpan_exact anchor q missed y).mp atY.2) (closest y atY.1)
      have same := offset_injective anchor x y (Nat.le_antisymm lower upper)
      rw [selected,← same]
      change (if decide (rightDistance arc.right x ≤ arc.width) then some x else none) = some x
      simp only [decide_eq_true fits,if_true]
    · have noPick : latest (offset anchor) pool (cutSpan anchor q) = none := List.find?_eq_none.mpr (by
        intro y listed covered
        have nearY := (arcDistance_exact q y).1.mpr
          ((cutSpan_exact anchor q missed y).mp (of_decide_eq_true covered))
        exact fits (Nat.le_trans (closest y listed) nearY))
      rw [noPick]
      change (if decide (rightDistance arc.right x ≤ arc.width) then some x else none) = none
      simp only [decide_eq_false fits,Bool.false_eq_true,if_false]

private def scanNearest (anchor : Fin (p+1)) (chosen : Option (Fin (p+1))) :
    List (CutArc p × Option (Fin (p+1))) → Option (List (Fin (p+1)))
  | [] => some []
  | (arc,near)::rest =>
    if covered (offset anchor) chosen (arc.span anchor) then scanNearest anchor chosen rest
    else do
      let x ← nearestPick arc near
      let more ← scanNearest anchor (some x) rest
      pure (x::more)

private theorem scanNearest_exact (anchor : Fin (p+1)) (chosen : Option (Fin (p+1)))
    (arcs : List (CutArc p × Option (Fin (p+1)))) (choose : Span → Option (Fin (p+1)))
    (exactAt : ∀ e ∈ arcs, nearestPick e.1 e.2 = choose (e.1.span anchor)) :
    scanNearest anchor chosen arcs = scan (offset anchor) choose chosen (arcs.map (CutArc.span anchor ∘ Prod.fst)) := by
  induction arcs generalizing chosen with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨arc,near⟩ := entry
    have exactRest (e : CutArc p × Option (Fin (p+1))) (inRest : e ∈ rest) :=
      exactAt e (List.mem_cons_of_mem _ inRest)
    simp only [scanNearest,scan,List.map_cons,Function.comp_def]
    split
    · exact ih chosen exactRest
    · rw [exactAt (arc,near) List.mem_cons_self]
      cases solved : choose (arc.span anchor) with
      | none => rfl
      | some x => simp only [bind,Option.bind,solved,ih (some x) exactRest,Function.comp_def]

private def rotateNearest (anchor : Fin (p+1))
    (arcs : List (CutArc p × Option (Fin (p+1)))) : List (CutArc p × Option (Fin (p+1))) :=
  rotateOrder (fun entry => decide (anchor.val < entry.1.right)) (arcs.filter fun entry => entry.1.missed anchor)

private theorem rotateNearest_exact (anchor : Fin (p+1)) (arcs : List (CutArc p × Option (Fin (p+1)))) :
    (rotateNearest anchor arcs).map (CutArc.span anchor ∘ Prod.fst) = CutArc.rotate anchor (arcs.map Prod.fst) := by
  simp only [rotateNearest,CutArc.rotate,rotateOrder,List.filter_map,Function.comp_def,List.map_append,List.map_map]

private theorem mem_rotateNearest (anchor : Fin (p+1)) (arcs : List (CutArc p × Option (Fin (p+1))))
    (entry : CutArc p × Option (Fin (p+1))) (listed : entry ∈ rotateNearest anchor arcs) :
    entry ∈ arcs ∧ entry.1.missed anchor = true := by
  rcases List.mem_append.mp listed with high | low
  · exact List.mem_filter.mp (List.mem_filter.mp high).1
  · exact List.mem_filter.mp (List.mem_filter.mp low).1

private def CutLayout.nearest (layout : CutLayout p) : List (CutArc p × Option (Fin (p+1))) :=
  attachNearest layout.points.getLast? none layout.points layout.arcs

private def solveNearest (arcs : List (CutArc p × Option (Fin (p+1)))) (anchor : Fin (p+1)) :
    Option (List (Fin (p+1))) :=
  (scanNearest anchor none (rotateNearest anchor arcs)).map (anchor :: ·)

private theorem CutLayout.nearest_exact (pool : List (Fin (p+1))) (dead : List Reading) (anchor : Fin (p+1)) :
    solveNearest (CutLayout.prepare pool dead).nearest anchor = anchorSolve pool dead anchor := by
  let layout := CutLayout.prepare pool dead
  let arcs := layout.nearest
  let coord := offset anchor
  let points := orderedBy coord pool
  let spans := orderedBy Span.hi ((missedRequests anchor dead).map (cutSpan anchor))
  have pointsOrdered := orderedBy_sorted coord pool
  have descending := List.pairwise_reverse.mpr pointsOrdered
  have spansOrdered := orderedBy_sorted Span.hi ((missedRequests anchor dead).map (cutSpan anchor))
  have sorted : (orderedBy (rightResidue p) dead).map (CutArc.prepare p) = layout.arcs :=
    List.map_mergeSort (fun _ _ _ _ => rfl)
  have valid : ∀ e ∈ arcs, Nearest layout.points e.1.right e.2 :=
    attachNearest_exact _ _ (orderedBy_sorted ..) [] _ rfl (orderedBy_sorted ..) (by simp)
  have arcList : arcs.map Prod.fst = layout.arcs := attachNearest_arcs ..
  have sameSpans : (rotateNearest anchor arcs).map (CutArc.span anchor ∘ Prod.fst) = spans := by
    rw [rotateNearest_exact,arcList,← sorted,CutArc.rotate_exact,rotateSpans_exact]
  have sameChoice (e : CutArc p × Option (Fin (p+1))) (mem : e ∈ rotateNearest anchor arcs) :
      nearestPick e.1 e.2 = latest coord points.reverse (e.1.span anchor) := by
    obtain ⟨listed,missed⟩ := mem_rotateNearest anchor arcs e mem
    have physical : e.1 ∈ (orderedBy (rightResidue p) dead).map (CutArc.prepare p) := by
      rw [sorted,← arcList]
      exact List.mem_map_of_mem listed
    obtain ⟨q,_,made⟩ := List.mem_map.mp physical
    have outside : ¬q.Uses p anchor := by
      rw [← made,CutArc.missed_exact] at missed
      exact fun used => by simp [(uses_exact ..).mpr used] at missed
    have before := valid e listed
    rw [← made] at before ⊢
    have circular : Nearest points.reverse (rightResidue p q) e.2 := by
      cases answer : e.2 with
      | none =>
        rw [answer] at before
        have emptyPool : layout.points = [] := before
        have count : layout.points.length = pool.length := List.length_mergeSort _
        have empty : pool = [] := List.length_eq_zero_iff.mp (count.symm.trans (congrArg List.length emptyPool))
        simp [Nearest,points,orderedBy,empty]
      | some x =>
        rw [answer] at before
        obtain ⟨member,closest⟩ := before
        refine ⟨List.mem_reverse.mpr ((mem_orderedBy ..).mpr ((mem_orderedBy ..).mp member)),?_⟩
        intro y inside
        exact closest y ((mem_orderedBy ..).mpr ((mem_orderedBy ..).mp (List.mem_reverse.mp inside)))
    exact nearestPick_exact q anchor outside points.reverse descending e.2 circular
  have scanEq := scanNearest_exact anchor none _ (latest coord points.reverse) sameChoice
  rw [sameSpans] at scanEq
  have swept := sweep_eq_scan coord points pointsOrdered spans spansOrdered [] points rfl none (by simp)
  exact congrArg (Option.map (anchor :: ·)) (scanEq.trans swept.symm)

private abbrev SelectedArc (p : Nat) := CutArc p × Option (Fin (p+1))

private structure LiftedArc (p : Nat) where
  hi : Nat
  entry : SelectedArc p

private def LiftedArc.lo (row : LiftedArc p) : Nat := row.hi-row.entry.1.width

private def liftArc (add : Nat) (entry : SelectedArc p) : LiftedArc p := ⟨entry.1.right+add,entry⟩

private def twice (arcs : List (SelectedArc p)) : List (LiftedArc p) :=
  arcs.map (liftArc 0) ++ arcs.map (liftArc (p+1))

private def inCut (anchor : Fin (p+1)) (arcs : List (LiftedArc p)) : List (LiftedArc p) :=
  arcs.filter fun arc => decide (anchor.val < arc.lo ∧ arc.hi ≤ anchor.val+(p+1))

private def liftAt (anchor : Fin (p+1)) (entry : SelectedArc p) : LiftedArc p :=
  liftArc (if anchor.val < entry.1.right then 0 else p+1) entry

private theorem liftAt_hi (anchor : Fin (p+1)) (entry : SelectedArc p) :
    (liftAt anchor entry).hi = anchor.val + rightDistance entry.1.right anchor := by
  unfold liftAt liftArc rightDistance
  dsimp only
  have bound := anchor.isLt
  split <;> omega

private theorem liftAt_misses (anchor : Fin (p+1)) (entry : SelectedArc p)
    (physical : ∃ q : Reading, CutArc.prepare p q = entry.1) :
    anchor.val < (liftAt anchor entry).lo ↔ entry.1.missed anchor = true := by
  obtain ⟨q,found⟩ := physical
  have hit := (arcDistance_exact q anchor).1
  change rightDistance (CutArc.prepare p q).right anchor ≤ (CutArc.prepare p q).width ↔ q.Uses p anchor at hit
  rw [found] at hit
  have hi := liftAt_hi anchor entry
  have missed := CutArc.missed_exact anchor q
  rw [found] at missed
  have arithmetic : anchor.val < (liftAt anchor entry).lo ↔
      ¬rightDistance entry.1.right anchor ≤ entry.1.width := by
    unfold LiftedArc.lo
    change anchor.val < (liftAt anchor entry).hi-entry.1.width ↔ _
    rw [hi]
    omega
  rw [arithmetic,hit,← uses_exact,missed]
  cases uses q anchor <;> decide

private theorem liftAt_bounds (anchor : Fin (p+1)) (entry : SelectedArc p) (right : entry.1.right < p+1) :
    anchor.val < (liftAt anchor entry).hi ∧ (liftAt anchor entry).hi ≤ anchor.val+(p+1) := by
  unfold liftAt liftArc
  dsimp only
  have anchorBound := anchor.isLt
  split <;> omega

private theorem inCut_twice (anchor : Fin (p+1)) (arcs : List (SelectedArc p))
    (physical : ∀ e ∈ arcs, ∃ q : Reading, CutArc.prepare p q = e.1) :
    inCut anchor (twice arcs) = (rotateNearest anchor arcs).map (liftAt anchor) := by
  let upper := fun e : SelectedArc p => decide (anchor.val < e.1.right)
  let missed := fun e : SelectedArc p => e.1.missed anchor
  have range (e : SelectedArc p) (mem : e ∈ arcs) : e.1.right < p+1 := by
    obtain ⟨q,same⟩ := physical e mem
    rw [← same]
    exact rightResidue_lt p q
  have highEq : (arcs.filter missed |>.filter upper).map (liftAt anchor) =
      (arcs.filter missed |>.filter upper).map (liftArc 0) := by
    apply List.map_congr_left
    intro e mem
    have before := of_decide_eq_true (List.mem_filter.mp mem).2
    simp [liftAt,before]
  have lowEq : (arcs.filter missed |>.filter (fun e => !upper e)).map (liftAt anchor) =
      (arcs.filter missed |>.filter (fun e => !upper e)).map (liftArc (p+1)) := by
    apply List.map_congr_left
    intro e mem
    have after : ¬anchor.val < e.1.right := fun h => by
      have eq := (List.mem_filter.mp mem).2
      simp [upper,h] at eq
    simp [liftAt,after]
  change inCut anchor (twice arcs) =
    ((arcs.filter missed |>.filter upper) ++ (arcs.filter missed |>.filter (fun e => !upper e))).map (liftAt anchor)
  rw [List.map_append,highEq,lowEq]
  simp only [inCut,twice,List.filter_append,List.filter_map,List.filter_filter]
  congr 2
  · apply List.filter_congr
    intro e mem
    by_cases before : anchor.val < e.1.right
    · have same : liftAt anchor e = liftArc 0 e := by simp [liftAt,before]
      have endFits := (liftAt_bounds anchor e (range e mem)).2
      rw [same] at endFits
      have misses := liftAt_misses anchor e (physical e mem)
      rw [same] at misses
      simp [Function.comp_def,upper,missed,before,endFits,misses]
    · have absent : ¬anchor.val < (liftArc 0 e).lo := by
        have le : (liftArc 0 e).lo ≤ e.1.right := by simp [LiftedArc.lo,liftArc]
        omega
      simp [Function.comp_def,upper,before,absent]
  · apply List.filter_congr
    intro e mem
    by_cases before : anchor.val < e.1.right
    · have out : ¬(liftArc (p+1) e).hi ≤ anchor.val+(p+1) := by
        change ¬e.1.right+(p+1) ≤ anchor.val+(p+1)
        omega
      simp [Function.comp_def,upper,before,out]
    · have same : liftAt anchor e = liftArc (p+1) e := by simp [liftAt,before]
      have endFits := (liftAt_bounds anchor e (range e mem)).2
      rw [same] at endFits
      have misses := liftAt_misses anchor e (physical e mem)
      rw [same] at misses
      simp [Function.comp_def,upper,missed,before,endFits,misses]

private theorem twice_ordered (arcs : List (SelectedArc p))
    (ordered : arcs.Pairwise (fun a b => a.1.right ≤ b.1.right))
    (ranged : ∀ e ∈ arcs, e.1.right < p+1) :
    (twice arcs).Pairwise (fun a b => a.hi ≤ b.hi) := by
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_map.mpr (ordered.imp (fun le => by simpa [liftArc] using le)),
    List.pairwise_map.mpr (ordered.imp (fun le => Nat.add_le_add_right le (p+1))),?_⟩
  intro x left y right
  obtain ⟨a,atA,rfl⟩ := List.mem_map.mp left
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp right
  have bound := ranged a atA
  change a.1.right+0 ≤ b.1.right+(p+1)
  omega

private theorem find_cut (anchor : Fin (p+1)) (position : Nat) (after : anchor.val ≤ position)
    (arcs : List (LiftedArc p)) (ordered : arcs.Pairwise (fun a b => a.hi ≤ b.hi)) :
    (arcs.find? (fun row => decide (position < row.lo))).filter (fun row => decide (row.hi ≤ anchor.val+(p+1))) =
      (inCut anchor arcs).find? (fun row => decide (position < row.lo)) := by
  induction arcs with
  | nil => rfl
  | cons head rest ih =>
    have tail := ih (List.pairwise_cons.mp ordered).2
    by_cases hit : position < head.lo
    · have later : anchor.val < head.lo := Nat.lt_of_le_of_lt after hit
      by_cases within : head.hi ≤ anchor.val+(p+1)
      · simp [inCut,List.find?,Option.filter,hit,later,within]
      · have none : inCut anchor rest = [] := List.filter_eq_nil_iff.mpr (by
          intro e mem keep
          exact within (Nat.le_trans (List.rel_of_pairwise_cons ordered mem) (of_decide_eq_true keep).2))
        have empty : inCut anchor (head::rest) = [] := by
          unfold inCut at none ⊢
          simpa [within] using none
        simp [empty,List.find?,Option.filter,hit,within]
    · by_cases kept : anchor.val < head.lo ∧ head.hi ≤ anchor.val+(p+1) <;>
        simpa [inCut,List.find?,hit,kept] using tail

private def prepareNext (arcs : List (SelectedArc p)) : PersistentRangeMaximum.OrderedThreshold (LiftedArc p) :=
  PersistentRangeMaximum.OrderedThreshold.prepare LiftedArc.lo (twice arcs)

private def nextLift (index : PersistentRangeMaximum.OrderedThreshold (LiftedArc p))
    (anchor : Fin (p+1)) (position : Nat) : Option (LiftedArc p) :=
  (index.find position).filter fun row => decide (row.hi ≤ anchor.val+(p+1))

private theorem nextLift_exact (arcs : List (SelectedArc p))
    (ordered : arcs.Pairwise (fun a b => a.1.right ≤ b.1.right))
    (physical : ∀ e ∈ arcs, ∃ q : Reading, CutArc.prepare p q = e.1)
    (anchor : Fin (p+1)) (position : Nat) (after : anchor.val ≤ position) :
    nextLift (prepareNext arcs) anchor position =
      ((rotateNearest anchor arcs).map (liftAt anchor)).find? (fun row => decide (position < row.lo)) := by
  unfold nextLift prepareNext
  rw [PersistentRangeMaximum.OrderedThreshold.find_prepare,
    find_cut anchor position after _ (twice_ordered arcs ordered (by
      intro e mem
      obtain ⟨q,same⟩ := physical e mem
      rw [← same]
      exact rightResidue_lt p q)),inCut_twice anchor arcs physical]

/-- A larger position can only move the next required arc forward in right-end order. -/
private theorem nextEnd_mono (rows : List (LiftedArc p))
    (ordered : rows.Pairwise (fun a b => a.hi ≤ b.hi)) (x y : Nat) (grows : x ≤ y)
    (a b : LiftedArc p)
    (foundA : rows.find? (fun row => decide (x < row.lo)) = some a)
    (foundB : rows.find? (fun row => decide (y < row.lo)) = some b) : a.hi ≤ b.hi := by
  have needed : y < b.lo :=
    of_decide_eq_true (List.find?_some (p := fun row : LiftedArc p => decide (y < row.lo)) foundB)
  have inRows := List.mem_of_find?_eq_some foundB
  obtain ⟨_,before,after,split,skipped⟩ := List.find?_eq_some_iff_append.mp foundA
  rw [split] at inRows ordered
  rcases List.mem_append.mp inRows with early | later
  · have missed := skipped b early
    simp [Nat.lt_of_le_of_lt grows needed] at missed
  · rcases List.mem_cons.mp later with rfl | inside
    · exact Nat.le_refl _
    · exact List.rel_of_pairwise_cons (List.pairwise_append.mp ordered).2.1 inside

private def absolutePoint (anchor i : Fin (p+1)) : Nat := anchor.val + offset anchor i

private def LiftedArc.pick (row : LiftedArc p) : Option (Fin (p+1)) := nearestPick row.entry.1 row.entry.2

private theorem liftAt_span (anchor : Fin (p+1)) (entry : SelectedArc p)
    (missed : entry.1.missed anchor = true) (physical : ∃ q : Reading, CutArc.prepare p q = entry.1) :
    let row := liftAt anchor entry
    row.lo = anchor.val+(entry.1.span anchor).lo ∧ row.hi = anchor.val+(entry.1.span anchor).hi := by
  obtain ⟨q,made⟩ := physical
  have notUsed : ¬q.Uses p anchor := by
    rw [← made,CutArc.missed_exact] at missed
    intro h
    simp [(uses_exact ..).mpr h] at missed
  have endpoint := cutSpan_right anchor q notUsed
  have exactRight : (entry.1.span anchor).hi = rightDistance entry.1.right anchor := by
    rw [← made]
    exact endpoint
  have exactLeft : (entry.1.span anchor).hi = (entry.1.span anchor).lo + entry.1.width := rfl
  have hi := liftAt_hi anchor entry
  rw [← exactRight] at hi
  refine ⟨?_,hi⟩
  change (liftAt anchor entry).hi-entry.1.width = anchor.val+(entry.1.span anchor).lo
  omega

private theorem pickedWithin (anchor : Fin (p+1)) (entry : SelectedArc p)
    (missed : entry.1.missed anchor = true) (physical : ∃ q : Reading, CutArc.prepare p q = entry.1)
    (i : Fin (p+1)) (picked : (liftAt anchor entry).pick = some i) :
    (liftAt anchor entry).lo ≤ absolutePoint anchor i ∧ absolutePoint anchor i < (liftAt anchor entry).hi := by
  obtain ⟨q,made⟩ := physical
  have notUsed : ¬q.Uses p anchor := by
    rw [← made,CutArc.missed_exact] at missed
    intro h
    simp [(uses_exact ..).mpr h] at missed
  have fits : rightDistance entry.1.right i ≤ entry.1.width := by
    change nearestPick entry.1 entry.2 = some i at picked
    cases option : entry.2 with
    | none => simp [nearestPick,option] at picked
    | some x =>
      have selected : x = i ∧ rightDistance entry.1.right i ≤ entry.1.width := by
        simpa [nearestPick,option] using picked
      exact selected.2
  rw [← made] at fits
  have inside := (cutSpan_exact anchor q notUsed i).mpr ((arcDistance_exact q i).1.mp fits)
  have sameSpan : entry.1.span anchor = cutSpan anchor q := by rw [← made]; rfl
  rw [← sameSpan] at inside
  obtain ⟨lo,hi⟩ := liftAt_span anchor entry missed ⟨q,made⟩
  unfold absolutePoint
  rw [lo,hi]
  exact ⟨Nat.add_le_add_left inside.1 _,Nat.add_lt_add_left inside.2 _⟩

private def LiftedArc.position (row : LiftedArc p) (point : Fin (p+1)) : Nat :=
  row.hi-rightDistance row.entry.1.right point

private theorem liftAt_position (anchor : Fin (p+1)) (entry : SelectedArc p)
    (i : Fin (p+1)) (rightBound : entry.1.right < p+1) (fits : absolutePoint anchor i < (liftAt anchor entry).hi) :
    (liftAt anchor entry).position i = absolutePoint anchor i := by
  have anchorBound := anchor.isLt
  have pointBound := i.isLt
  change (liftAt anchor entry).hi-rightDistance entry.1.right i = absolutePoint anchor i
  simp only [liftAt,liftArc,absolutePoint,offset,rightDistance] at fits ⊢
  by_cases first : anchor.val < entry.1.right <;> by_cases second : anchor.val ≤ i.val <;>
    by_cases third : i.val < entry.1.right <;> simp only [first,second,third,if_true,if_false] at fits ⊢ <;> omega

private def scanLifted (anchor : Fin (p+1)) (position : Nat) : List (LiftedArc p) → Option (List (Fin (p+1)))
  | [] => some []
  | row::rest =>
    if position < row.lo then do
      let i ← row.pick
      let tail ← scanLifted anchor (absolutePoint anchor i) rest
      pure (i::tail)
    else scanLifted anchor position rest

private def followLifted (anchor : Fin (p+1)) (next : Nat → Option (LiftedArc p)) :
    Nat → Nat → Option (List (Fin (p+1)))
  | 0, _ => some []
  | fuel+1, position =>
    match next position with
    | none => some []
    | some row => do
      let i ← row.pick
      let tail ← followLifted anchor next fuel (absolutePoint anchor i)
      pure (i::tail)

private def boundedLength (bound used : Nat) (result : Option (List α)) : Option Nat := do
  let points ← result
  if points.length < bound then some (used+points.length) else none

/-- Return the remaining budget after a strictly improving continuation. -/
private def countLifted (anchor : Fin (p+1)) (next : Nat → Option (LiftedArc p)) :
    Nat → Nat → Nat → Option Nat
  | _, 0, _ => none
  | 0, budget+1, _ => some (budget+1)
  | fuel+1, budget+1, position =>
    match next position with
    | none => some (budget+1)
    | some row =>
      match row.pick with
      | none => none
      | some point => countLifted anchor next fuel budget (absolutePoint anchor point)

private def remainingLength (budget : Nat) (result : Option (List α)) : Option Nat := do
  let points ← result
  if points.length < budget then some (budget-points.length) else none

private theorem countLifted_exact (anchor : Fin (p+1)) (next : Nat → Option (LiftedArc p))
    (fuel budget position : Nat) :
    countLifted anchor next fuel budget position = remainingLength budget (followLifted anchor next fuel position) := by
  induction fuel generalizing budget position with
  | zero => cases budget <;> simp [countLifted,followLifted,remainingLength,bind,Option.bind]
  | succ fuel ih =>
    cases budget with
    | zero => cases followLifted anchor next (fuel+1) position <;>
        simp [countLifted,remainingLength,bind,Option.bind]
    | succ budget =>
      cases seek : next position with
      | none => simp [countLifted,followLifted,remainingLength,seek,bind,Option.bind]
      | some row =>
        cases selected : row.pick with
        | none => simp [countLifted,followLifted,remainingLength,seek,selected,bind,Option.bind]
        | some point =>
          simp only [countLifted,followLifted,seek,selected,ih,bind,Option.bind]
          cases continuation : followLifted anchor next fuel (absolutePoint anchor point) with
          | none => rfl
          | some rest =>
            have equal : budget+1-(rest.length+1) = budget-rest.length := by omega
            by_cases fits : rest.length < budget
            · have more : rest.length+1 < budget+1 := by omega
              simp [remainingLength,bind,Option.bind,pure,equal,fits,more]
            · have full : ¬rest.length+1 < budget+1 := by omega
              simp [remainingLength,bind,Option.bind,pure,equal,fits,full]

private theorem followLifted_size (anchor : Fin (p+1)) (next : Nat → Option (LiftedArc p))
    (fuel position : Nat) (points : List (Fin (p+1)))
    (found : followLifted anchor next fuel position = some points) : points.length ≤ fuel := by
  induction fuel generalizing position points with
  | zero => cases Option.some.inj found; exact Nat.zero_le _
  | succ fuel ih =>
    cases seek : next position with
    | none =>
      have empty : [] = points := Option.some.inj (by simpa only [followLifted,seek] using found)
      simp [← empty]
    | some row =>
      simp only [followLifted,seek] at found
      obtain ⟨i,_,more⟩ := Option.bind_eq_some.mp found
      obtain ⟨rest,walk,equal⟩ := Option.bind_eq_some.mp more
      cases Option.some.inj equal
      exact Nat.succ_le_succ (ih _ _ walk)

private theorem followLifted_exact (anchor : Fin (p+1)) (next : Nat → Option (LiftedArc p))
    (rows : List (LiftedArc p)) (position fuel : Nat) (fits : rows.length ≤ fuel)
    (find : ∀ x, position ≤ x → next x = rows.find? (fun row => decide (x < row.lo)))
    (pick : ∀ row ∈ rows, ∀ i, row.pick = some i → row.lo ≤ absolutePoint anchor i) :
    followLifted anchor next fuel position = scanLifted anchor position rows := by
  induction rows generalizing position fuel with
  | nil => cases fuel <;> simp [followLifted,scanLifted,find _ (Nat.le_refl _)]
  | cons row rest ih =>
    have tailPick (t : LiftedArc p) (mem : t ∈ rest) := pick t (List.mem_cons_of_mem _ mem)
    by_cases hit : position < row.lo
    · cases fuel with
      | zero => simp at fits
      | succ steps =>
        have current : next position = some row := by simpa [List.find?,hit] using find position (Nat.le_refl _)
        simp only [followLifted,current,scanLifted,if_pos hit]
        cases answer : row.pick with
        | none => rfl
        | some i =>
          have bound := pick row List.mem_cons_self i answer
          have lookup (x : Nat) (after : absolutePoint anchor i ≤ x) :
              next x = rest.find? (fun t => decide (x < t.lo)) := by
            have skip : ¬x < row.lo := by omega
            simpa [List.find?,skip] using find x (by omega)
          simp only [bind,Option.bind,ih _ steps (Nat.le_of_succ_le_succ fits) lookup tailPick]
    · have lookup (x : Nat) (after : position ≤ x) : next x = rest.find? (fun t => decide (x < t.lo)) := by
        have skip : ¬x < row.lo := by omega
        simpa [List.find?,skip] using find x after
      have enough : rest.length ≤ fuel := by simp only [List.length_cons] at fits; omega
      simpa only [scanLifted,if_neg hit] using ih position fuel enough lookup tailPick

private def currentPosition (anchor : Fin (p+1)) (chosen : Option (Fin (p+1))) : Nat :=
  (chosen.map (absolutePoint anchor)).getD anchor.val

private theorem scanLifted_exact (anchor : Fin (p+1)) (arcs : List (SelectedArc p)) (chosen : Option (Fin (p+1)))
    (physical : ∀ e ∈ arcs, ∃ q : Reading, CutArc.prepare p q = e.1)
    (missed : ∀ e ∈ arcs, e.1.missed anchor = true)
    (ordered : (arcs.map (liftAt anchor)).Pairwise (fun a b => a.hi ≤ b.hi))
    (early : ∀ e ∈ arcs, currentPosition anchor chosen < (liftAt anchor e).hi) :
    scanLifted anchor (currentPosition anchor chosen) (arcs.map (liftAt anchor)) = scanNearest anchor chosen arcs := by
  induction arcs generalizing chosen with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨arc,near⟩ := entry
    let entry : SelectedArc p := (arc,near)
    have present : entry ∈ entry::rest := List.mem_cons_self
    have fromReading := physical entry present
    have missedHere := missed entry present
    have ⟨lo,_⟩ := liftAt_span anchor entry missedHere fromReading
    have beforeRight := early entry present
    have step : currentPosition anchor chosen < (liftAt anchor entry).lo ↔
        ¬covered (offset anchor) chosen (arc.span anchor) = true := by
      cases chosen with
      | none =>
        have first := (liftAt_misses anchor entry fromReading).mpr missedHere
        exact ⟨fun _ impossible => Bool.noConfusion impossible,fun _ => first⟩
      | some old =>
        have ends := (liftAt_span anchor entry missedHere fromReading).2
        change absolutePoint anchor old < (liftAt anchor entry).hi at beforeRight
        rw [ends] at beforeRight
        change anchor.val+offset anchor old < anchor.val+(arc.span anchor).hi at beforeRight
        change anchor.val+offset anchor old < (liftAt anchor entry).lo ↔ _
        rw [lo]
        simp only [covered,Option.any,decide_eq_true_eq,Span.has]
        change anchor.val+offset anchor old < anchor.val+(arc.span anchor).lo ↔
          ¬((arc.span anchor).lo ≤ offset anchor old ∧ offset anchor old < (arc.span anchor).hi)
        omega
    have orderedTail := (List.pairwise_cons.mp ordered).2
    have restPhysical (e : SelectedArc p) (mem : e ∈ rest) := physical e (List.mem_cons_of_mem _ mem)
    have restMissed (e : SelectedArc p) (mem : e ∈ rest) := missed e (List.mem_cons_of_mem _ mem)
    by_cases skip : covered (offset anchor) chosen (arc.span anchor) = true
    · have noStep : ¬currentPosition anchor chosen < (liftAt anchor entry).lo := fun h => step.mp h skip
      change ¬currentPosition anchor chosen < (liftAt anchor (arc,near)).lo at noStep
      simp only [List.map_cons,scanLifted,scanNearest,if_neg noStep,if_pos skip]
      exact ih chosen restPhysical restMissed orderedTail (fun e mem => early e (List.mem_cons_of_mem _ mem))
    · have starts := step.mpr skip
      change currentPosition anchor chosen < (liftAt anchor (arc,near)).lo at starts
      simp only [List.map_cons,scanLifted,scanNearest,if_pos starts,if_neg skip]
      change (do
        let i ← nearestPick arc near
        let tail ← scanLifted anchor (absolutePoint anchor i) (rest.map (liftAt anchor))
        pure (i::tail)) = _
      cases chosenPoint : nearestPick arc near with
      | none => rfl
      | some i =>
        have within := (pickedWithin anchor entry missedHere fromReading i chosenPoint).2
        have earlyRest (e : SelectedArc p) (mem : e ∈ rest) :
            currentPosition anchor (some i) < (liftAt anchor e).hi :=
          Nat.lt_of_lt_of_le within (List.rel_of_pairwise_cons ordered (List.mem_map_of_mem mem))
        have continued := ih (some i) restPhysical restMissed orderedTail earlyRest
        change scanLifted anchor (absolutePoint anchor i) (rest.map (liftAt anchor)) =
          scanNearest anchor (some i) rest at continued
        simp only [bind,Option.bind,continued]

private structure JumpLayout (p : Nat) where
  index : PersistentRangeMaximum.OrderedThreshold (LiftedArc p)
  fuel : Nat

private def JumpLayout.prepare (arcs : List (SelectedArc p)) : JumpLayout p :=
  ⟨prepareNext arcs,2*arcs.length⟩

private def JumpLayout.solve (layout : JumpLayout p) (anchor : Fin (p+1)) : Option (List (Fin (p+1))) :=
  (followLifted anchor (nextLift layout.index anchor) layout.fuel anchor.val).map (anchor :: ·)

private def JumpLayout.countBelow (layout : JumpLayout p) (anchor : Fin (p+1)) (bound : Nat) : Option Nat :=
  (countLifted anchor (nextLift layout.index anchor) layout.fuel (bound-1) anchor.val).map (bound-·)

private theorem JumpLayout.countBelow_exact (layout : JumpLayout p) (anchor : Fin (p+1)) (bound : Nat) :
    layout.countBelow anchor bound = boundedLength bound 0 (layout.solve anchor) := by
  rw [JumpLayout.countBelow,countLifted_exact]
  unfold JumpLayout.solve
  cases jumped : followLifted anchor (nextLift layout.index anchor) layout.fuel anchor.val with
  | none => rfl
  | some points =>
    have fits : points.length < bound-1 ↔ points.length+1 < bound := by omega
    by_cases below : points.length+1 < bound
    · have used : bound-(bound-1-points.length) = points.length+1 := by omega
      simp [boundedLength,remainingLength,bind,Option.bind,Option.map,fits,below,used]
    · simp [boundedLength,remainingLength,bind,Option.bind,Option.map,fits,below]

private theorem JumpLayout.solve_size (layout : JumpLayout p) (anchor : Fin (p+1)) (points : List (Fin (p+1)))
    (found : layout.solve anchor = some points) : points.length < layout.fuel+2 := by
  obtain ⟨tail,hit,rfl⟩ := Option.map_eq_some'.mp found
  have size := followLifted_size anchor (nextLift layout.index anchor) _ _ _ hit
  simp only [List.length_cons]
  omega

private structure ArcEdge (p : Nat) where
  last : Nat
  advance : Option (Option Nat)

private def ArcEdge.prepare (index : PersistentRangeMaximum.OrderedThreshold (LiftedArc p))
    (row : LiftedArc p) : ArcEdge p :=
  ⟨row.hi,row.pick.map fun point => index.findIndex (row.position point)⟩

private abbrev ArcBlock := BoundedOrdinalJump.Block

private def paired (edges : Array (ArcEdge p)) (first : ArcEdge p) : Option ArcBlock := do
  let some middle ← first.advance | none
  let second ← edges[middle]?
  let target ← second.advance
  pure ((BoundedOrdinalJump.Block.mk first.last (some middle)).join ⟨second.last,target⟩)

private structure JumpGraph (p : Nat) where
  edges : Array (ArcEdge p)
  pairs : Array (Option ArcBlock)
  start : Nat → Option Nat
  pairs_exact : pairs = edges.map (paired edges)

private def JumpGraph.prepare (index : PersistentRangeMaximum.OrderedThreshold (LiftedArc p)) : JumpGraph p :=
  let edges := index.mapRows (ArcEdge.prepare index)
  ⟨edges,edges.map (paired edges),index.findIndex,rfl⟩

private def JumpGraph.next (graph : JumpGraph p) (limit : Nat) (cursor : Option Nat) : Option (ArcEdge p) :=
  (cursor.bind fun i => graph.edges[i]?).filter fun edge => decide (edge.last ≤ limit)

private theorem JumpGraph.next_exact (index : PersistentRangeMaximum.OrderedThreshold (LiftedArc p))
    (anchor : Fin (p+1)) (position : Nat) :
    let graph := prepare index
    graph.next (anchor.val+(p+1)) (graph.start position) =
      (nextLift index anchor position).map (ArcEdge.prepare index) := by
  simp only [JumpGraph.prepare,JumpGraph.next,PersistentRangeMaximum.OrderedThreshold.getElem?_mapRows,nextLift,
    PersistentRangeMaximum.OrderedThreshold.find]
  generalize index.findIndex position = result
  cases result with
  | none => rfl
  | some i =>
    cases record : index.atIndex i with
    | none => simp [record,Option.bind,Option.filter,Option.map]
    | some row =>
      by_cases fits : row.hi ≤ anchor.val+(p+1) <;> simp [record,Option.bind,Option.filter,Option.map,ArcEdge.prepare,
        fits]

private def JumpGraph.remaining (graph : JumpGraph p) (limit : Nat) : Nat → Nat → Option Nat → Option Nat
  | _, 0, _ => none
  | 0, budget+1, _ => some (budget+1)
  | fuel+1, budget+1, cursor =>
    match graph.next limit cursor with
    | none => some (budget+1)
    | some edge =>
      match edge.advance with
      | none => none
      | some target => remaining graph limit fuel budget target

private def JumpGraph.pair (graph : JumpGraph p) (limit : Nat) (cursor : Option Nat) : Option ArcBlock :=
  (cursor.bind fun i => graph.pairs[i]?.join).filter fun block => decide (block.last ≤ limit)

private theorem JumpGraph.pair_sound (graph : JumpGraph p) (limit : Nat) (cursor : Option Nat) (block : ArcBlock)
    (found : graph.pair limit cursor = some block) :
    ∃ first middle second, graph.next limit cursor = some first ∧ first.advance = some (some middle) ∧
      graph.next limit (some middle) = some second ∧ second.advance = some block.target := by
  cases cursor with
  | none => contradiction
  | some cursor =>
    have joinMap (edge : Option (ArcEdge p)) :
        (edge.map (paired graph.edges)).join = edge.bind (paired graph.edges) := by cases edge <;> rfl
    have raw : (graph.edges[cursor]?.bind (paired graph.edges)).filter
        (fun b => decide (b.last ≤ limit)) = some block := by
      simpa only [pair,Option.bind_some,graph.pairs_exact,Array.getElem?_map,joinMap] using found
    obtain ⟨returned,inRange⟩ := Option.filter_eq_some.mp raw
    obtain ⟨first,firstRow,build⟩ := Option.bind_eq_some.mp (Option.mem_iff.mp returned)
    unfold paired at build
    obtain ⟨choice,firstAdvance,middleStep⟩ := Option.bind_eq_some.mp build
    cases choice with
    | none => contradiction
    | some middle =>
      obtain ⟨second,secondRow,secondStep⟩ := Option.bind_eq_some.mp middleStep
      obtain ⟨target,secondAdvance,equal⟩ := Option.bind_eq_some.mp secondStep
      have same : (⟨max first.last second.last,target⟩ : ArcBlock) = block := Option.some.inj equal
      subst block
      obtain ⟨firstFits,secondFits⟩ := Nat.max_le.mp (of_decide_eq_true inRange)
      exact ⟨first,middle,second,by simp [JumpGraph.next,firstRow,Option.filter,firstFits],firstAdvance,
        by simp [JumpGraph.next,secondRow,Option.filter,secondFits],secondAdvance⟩

/-- Take two compiled advances when both fit, with a single-edge fallback. -/
private def JumpGraph.remainingPaired (graph : JumpGraph p) (limit : Nat) : Nat → Nat → Option Nat → Option Nat
  | _, 0, _ => none
  | 0, budget+1, _ => some (budget+1)
  | fuel+1, budget+1, cursor =>
    let batch := if 0 < fuel ∧ 0 < budget then graph.pair limit cursor else none
    match batch with
    | some block => remainingPaired graph limit (fuel-1) (budget-1) block.target
    | none =>
      match graph.next limit cursor with
      | none => some (budget+1)
      | some edge =>
        match edge.advance with
        | none => none
        | some target => remainingPaired graph limit fuel budget target
termination_by fuel _ _ => fuel
decreasing_by all_goals omega

private theorem JumpGraph.remainingPaired_exact (graph : JumpGraph p) (limit fuel budget : Nat) (cursor : Option Nat) :
    graph.remainingPaired limit fuel budget cursor = graph.remaining limit fuel budget cursor := by
  induction fuel using Nat.strongRecOn generalizing budget cursor with
  | ind fuel ih =>
    cases budget with
    | zero => rw [remainingPaired,remaining]
    | succ budget =>
      cases fuel with
      | zero => rw [remainingPaired,remaining]
      | succ fuel =>
        have fallback :
            (match graph.next limit cursor with
              | none => some (budget+1)
              | some edge => match edge.advance with
                | none => none
                | some target => graph.remainingPaired limit fuel budget target) =
            (match graph.next limit cursor with
              | none => some (budget+1)
              | some edge => match edge.advance with
                | none => none
                | some target => graph.remaining limit fuel budget target) := by
          cases graph.next limit cursor with
          | none => rfl
          | some edge =>
            cases advance : edge.advance with
            | none => simp only [advance]
            | some target => simpa only [advance] using ih fuel (Nat.lt_succ_self _) budget target
        rw [remainingPaired,remaining]
        by_cases enough : 0 < fuel ∧ 0 < budget
        · rw [if_pos enough]
          cases batch : graph.pair limit cursor with
          | none => exact fallback
          | some block =>
            obtain ⟨first,middle,second,entered,tookFirst,continued,tookSecond⟩ := graph.pair_sound limit cursor block batch
            have f : fuel = (fuel-1)+1 := by omega
            have b : budget = (budget-1)+1 := by omega
            have hop : graph.remaining limit ((fuel-1)+1) ((budget-1)+1) (some middle) =
                graph.remaining limit (fuel-1) (budget-1) block.target := by
              rw [remaining,continued]
              simp only [tookSecond]
            rw [← f,← b] at hop
            rw [entered]
            simp only [tookFirst,hop]
            exact ih (fuel-1) (by omega) (budget-1) block.target
        · rw [if_neg enough]
          exact fallback

private def JumpGraph.blocks (graph : JumpGraph p) : BoundedOrdinalJump.Table :=
  graph.edges.map fun edge => edge.advance.map fun target => ⟨edge.last,target⟩

private theorem JumpGraph.blocks_read (graph : JumpGraph p) (limit : Nat) (cursor : Option Nat) :
    graph.blocks.read limit cursor = (graph.next limit cursor).bind ArcEdge.advance := by
  cases cursor with
  | none => rfl
  | some i =>
    simp only [BoundedOrdinalJump.Table.read,BoundedOrdinalJump.Table.raw,JumpGraph.blocks,JumpGraph.next,
      Array.getElem?_map]
    cases listed : graph.edges[i]? with
    | none => simp [listed,Option.map,Option.join,Option.filter,Option.bind]
    | some edge =>
      by_cases inRange : edge.last ≤ limit <;> cases advanced : edge.advance <;>
        simp [listed,advanced,inRange,Option.map,Option.join,Option.filter,Option.bind]

private theorem JumpGraph.remaining_after (graph : JumpGraph p) (limit fuel budget n : Nat)
    (start dest : Option Nat) (fitsFuel : n ≤ fuel) (fitsBudget : n ≤ budget)
    (advance : BoundedOrdinalJump.advance (graph.blocks.read limit) n start = some dest) :
    graph.remaining limit fuel budget start = graph.remaining limit (fuel-n) (budget-n) dest := by
  induction n generalizing fuel budget start with
  | zero =>
    have same : start = dest := Option.some.inj advance
    simp [same]
  | succ n ih =>
    cases fuel with
    | zero => simp at fitsFuel
    | succ fuel =>
      cases budget with
      | zero => simp at fitsBudget
      | succ budget =>
        rw [BoundedOrdinalJump.advance,blocks_read] at advance
        obtain ⟨middle,read,more⟩ := Option.bind_eq_some.mp advance
        obtain ⟨edge,seen,picked⟩ := Option.bind_eq_some.mp read
        rw [remaining,seen]
        have next := ih fuel budget middle (Nat.le_of_succ_le_succ fitsFuel)
          (Nat.le_of_succ_le_succ fitsBudget) more
        simpa only [picked,Nat.succ_sub_succ_eq_sub] using next

private structure JumpPowers (p : Nat) where
  graph : JumpGraph p
  fuel : Nat
  base : BoundedOrdinalJump.Table
  index : BoundedOrdinalJump.Index base.read
  base_exact : base = graph.blocks
  fits : fuel < index.capacity

private def JumpPowers.prepare (graph : JumpGraph p) (fuel : Nat) : JumpPowers p :=
  let base := graph.blocks
  ⟨graph,fuel,base,BoundedOrdinalJump.Index.prepare base (fuel.log2+1),rfl,by
    rw [BoundedOrdinalJump.Index.prepare_capacity]
    exact Nat.lt_log2_self⟩

private def JumpPowers.longest (powers : JumpPowers p) (limit budget : Nat) (cursor : Option Nat) :
    BoundedOrdinalJump.Longest (powers.base.read limit) (min powers.fuel budget) cursor :=
  powers.index.longest limit (min powers.fuel budget) (Nat.lt_of_le_of_lt (Nat.min_le_left ..) powers.fits) cursor

private def JumpPowers.remaining (powers : JumpPowers p) (limit budget : Nat) (cursor : Option Nat) : Option Nat :=
  let chosen := powers.longest limit budget cursor
  let left := budget-chosen.count
  if left = 0 then none
  else if chosen.count = powers.fuel then some left
  else if (powers.graph.next limit chosen.target).isNone then some left else none

private theorem JumpPowers.remaining_exact (powers : JumpPowers p) (limit budget : Nat) (cursor : Option Nat) :
    powers.remaining limit budget cursor = powers.graph.remaining limit powers.fuel budget cursor := by
  let chosen := powers.longest limit budget cursor
  have fuelBound := Nat.le_trans chosen.bounded (Nat.min_le_left ..)
  have budgetBound := Nat.le_trans chosen.bounded (Nat.min_le_right ..)
  have taken : BoundedOrdinalJump.advance (powers.graph.blocks.read limit) chosen.count cursor = some chosen.target := by
    rw [← powers.base_exact]
    exact chosen.exactAt
  rw [powers.graph.remaining_after limit powers.fuel budget chosen.count cursor chosen.target fuelBound budgetBound taken]
  change (if budget-chosen.count = 0 then none
    else if chosen.count = powers.fuel then some (budget-chosen.count)
    else if (powers.graph.next limit chosen.target).isNone then some (budget-chosen.count) else none) = _
  by_cases empty : budget-chosen.count = 0
  · rw [if_pos empty,empty,JumpGraph.remaining]
  · rw [if_neg empty]
    by_cases exhausted : chosen.count = powers.fuel
    · have fuelGone : powers.fuel-chosen.count = 0 := by omega
      rw [if_pos exhausted,fuelGone]
      cases b : budget-chosen.count with
      | zero => contradiction
      | succ b => rfl
    · rw [if_neg exhausted]
      have left : 0 < min powers.fuel budget-chosen.count := by omega
      have noNext : powers.base.read limit chosen.target = none := by
        cases step : powers.base.read limit chosen.target with
        | none => rfl
        | some target =>
          have appended : BoundedOrdinalJump.advance (powers.base.read limit)
              (chosen.count+1) cursor = some target := by
            rw [BoundedOrdinalJump.advance_add,chosen.exactAt]
            simp [BoundedOrdinalJump.advance,step,Option.bind]
          have impossible := chosen.maximal (chosen.count+1) (by omega) (by simp [appended])
          omega
      cases f : powers.fuel-chosen.count with
      | zero => omega
      | succ f =>
        cases b : budget-chosen.count with
        | zero => contradiction
        | succ b =>
          rw [JumpGraph.remaining]
          have noAdvance : (powers.graph.next limit chosen.target).bind ArcEdge.advance = none := by
            rw [← JumpGraph.blocks_read]
            exact (congrArg (fun table : BoundedOrdinalJump.Table => table.read limit chosen.target) powers.base_exact).symm.trans noNext
          cases next : powers.graph.next limit chosen.target with
          | none => rfl
          | some edge =>
            have conflict : edge.advance = none := by simpa [next,Option.bind] using noAdvance
            simp [conflict]

private def JumpPowers.countBelow (powers : JumpPowers p) (anchor : Fin (p+1)) (bound : Nat) : Option Nat :=
  if bound ≤ 1 then none
  else (powers.remaining (anchor.val+(p+1)) (bound-1) (powers.graph.start anchor.val)).map (bound-·)

private theorem JumpGraph.remaining_exact (arcs : List (SelectedArc p))
    (ordered : arcs.Pairwise (fun a b => a.1.right ≤ b.1.right))
    (physical : ∀ e ∈ arcs, ∃ q : Reading, CutArc.prepare p q = e.1) (anchor : Fin (p+1))
    (fuel budget position : Nat) (after : anchor.val ≤ position) :
    let graph := prepare (prepareNext arcs)
    graph.remaining (anchor.val+(p+1)) fuel budget (graph.start position) =
      countLifted anchor (nextLift (prepareNext arcs) anchor) fuel budget position := by
  dsimp only
  induction fuel generalizing budget position with
  | zero => cases budget <;> rfl
  | succ fuel ih =>
    cases budget with
    | zero => rfl
    | succ budget =>
      rw [remaining,next_exact,countLifted]
      cases hit : nextLift (prepareNext arcs) anchor position with
      | none => rfl
      | some row =>
        cases picked : row.pick with
        | none => simp [ArcEdge.prepare,picked]
        | some point =>
          have listed := List.mem_of_find?_eq_some ((nextLift_exact arcs ordered physical anchor position after).symm.trans hit)
          obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp listed
          obtain ⟨original,missed⟩ := mem_rotateNearest anchor arcs entry mem
          obtain ⟨q,made⟩ := physical entry original
          have inside := (pickedWithin anchor entry missed ⟨q,made⟩ point picked).2
          have rightBound : entry.1.right < p+1 := by rw [← made]; exact rightResidue_lt p q
          have address := liftAt_position anchor entry point rightBound inside
          have edge : (ArcEdge.prepare (prepareNext arcs) (liftAt anchor entry)).advance =
              some ((prepareNext arcs).findIndex (absolutePoint anchor point)) := by
            unfold ArcEdge.prepare
            rw [picked]
            change some ((prepareNext arcs).findIndex ((liftAt anchor entry).position point)) = _
            rw [address]
          change (match (ArcEdge.prepare (prepareNext arcs) (liftAt anchor entry)).advance with
            | none => none
            | some target => (prepare (prepareNext arcs)).remaining (anchor.val+(p+1)) fuel budget target) = _
          rw [edge]
          have continued := ih budget (absolutePoint anchor point) (Nat.le_add_right _ _)
          simpa only [picked] using continued

private def JumpGraph.countBelow (graph : JumpGraph p) (fuel : Nat) (anchor : Fin (p+1)) (bound : Nat) : Option Nat :=
  (graph.remainingPaired (anchor.val+(p+1)) fuel (bound-1) (graph.start anchor.val)).map (bound-·)

private theorem JumpGraph.countBelow_exact (arcs : List (SelectedArc p))
    (ordered : arcs.Pairwise (fun a b => a.1.right ≤ b.1.right))
    (physical : ∀ e ∈ arcs, ∃ q : Reading, CutArc.prepare p q = e.1) (anchor : Fin (p+1)) (bound : Nat) :
    (prepare (prepareNext arcs)).countBelow (2*arcs.length) anchor bound = (JumpLayout.prepare arcs).countBelow anchor bound := by
  unfold countBelow JumpLayout.countBelow JumpLayout.prepare
  rw [remainingPaired_exact]
  exact congrArg (Option.map (bound-·)) (remaining_exact arcs ordered physical anchor _ _ _ (Nat.le_refl _))

private theorem JumpPowers.countBelow_exact (graph : JumpGraph p) (fuel : Nat) (anchor : Fin (p+1)) (bound : Nat) :
    (JumpPowers.prepare graph fuel).countBelow anchor bound = graph.countBelow fuel anchor bound := by
  unfold countBelow JumpGraph.countBelow
  by_cases noRoom : bound ≤ 1
  · have zero : bound-1 = 0 := by omega
    simp only [if_pos noRoom,zero,JumpGraph.remainingPaired_exact,JumpGraph.remaining,Option.map_none]
    rfl
  · rw [if_neg noRoom,remaining_exact,JumpGraph.remainingPaired_exact]
    rfl

private theorem JumpLayout.solve_exact (arcs : List (SelectedArc p))
    (ordered : arcs.Pairwise (fun a b => a.1.right ≤ b.1.right))
    (physical : ∀ e ∈ arcs, ∃ q : Reading, CutArc.prepare p q = e.1) (anchor : Fin (p+1)) :
    (prepare arcs).solve anchor = solveNearest arcs anchor := by
  let rotated := rotateNearest anchor arcs
  let rows := rotated.map (liftAt anchor)
  have fits : rows.length ≤ 2*arcs.length := by
    rw [show rows = inCut anchor (twice arcs) from (inCut_twice anchor arcs physical).symm]
    exact Nat.le_trans (List.length_filter_le ..) (by simp [twice]; omega)
  have original (e : SelectedArc p) (mem : e ∈ rotated) := physical e (mem_rotateNearest anchor arcs e mem).1
  have misses (e : SelectedArc p) (mem : e ∈ rotated) := (mem_rotateNearest anchor arcs e mem).2
  have listedOrder : rows.Pairwise (fun a b => a.hi ≤ b.hi) := by
    rw [show rows = inCut anchor (twice arcs) from (inCut_twice anchor arcs physical).symm]
    exact (twice_ordered arcs ordered (fun e mem => by
      obtain ⟨q,same⟩ := physical e mem
      rw [← same]
      exact rightResidue_lt p q)).filter _
  have valid (row : LiftedArc p) (listed : row ∈ rows) (i : Fin (p+1))
      (selected : row.pick = some i) : row.lo ≤ absolutePoint anchor i := by
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp listed
    exact (pickedWithin anchor e (misses e mem) (original e mem) i selected).1
  have indexed := followLifted_exact anchor (nextLift (prepareNext arcs) anchor) rows anchor.val
    (2*arcs.length) fits (nextLift_exact arcs ordered physical anchor) valid
  have starts (e : SelectedArc p) (mem : e ∈ rotated) : currentPosition anchor none < (liftAt anchor e).hi := by
    obtain ⟨q,same⟩ := original e mem
    exact (liftAt_bounds anchor e (by rw [← same]; exact rightResidue_lt p q)).1
  have scanEq := scanLifted_exact anchor rotated none original misses listedOrder starts
  exact congrArg (Option.map (anchor :: ·)) (indexed.trans scanEq)

private theorem CutLayout.nearest_ordered (pool : List (Fin (p+1))) (dead : List Reading) :
    let arcs := (CutLayout.prepare pool dead).nearest
    arcs.Pairwise (fun a b => a.1.right ≤ b.1.right) ∧
      ∀ e ∈ arcs, ∃ q : Reading, CutArc.prepare p q = e.1 := by
  let layout := CutLayout.prepare pool dead
  let arcs := layout.nearest
  have arcList : arcs.map Prod.fst = layout.arcs := attachNearest_arcs ..
  have ordered : arcs.Pairwise (fun a b => a.1.right ≤ b.1.right) := by
    have sorted : (arcs.map Prod.fst).Pairwise (fun a b => a.right ≤ b.right) := by
      rw [arcList]
      exact orderedBy_sorted ..
    exact (List.pairwise_map (f := Prod.fst) (R := fun a b : CutArc p => a.right ≤ b.right)).mp sorted
  have physical (e : SelectedArc p) (mem : e ∈ arcs) : ∃ q : Reading, CutArc.prepare p q = e.1 := by
    have listed : e.1 ∈ layout.arcs := arcList ▸ List.mem_map_of_mem mem
    have mapped := (mem_orderedBy ..).mp listed
    obtain ⟨q,_,same⟩ := List.mem_map.mp mapped
    exact ⟨q,same⟩
  exact ⟨ordered,physical⟩

private theorem CutLayout.jump_exact (pool : List (Fin (p+1))) (dead : List Reading) (anchor : Fin (p+1)) :
    (JumpLayout.prepare (CutLayout.prepare pool dead).nearest).solve anchor = anchorSolve pool dead anchor := by
  obtain ⟨ordered,physical⟩ := CutLayout.nearest_ordered pool dead
  exact (JumpLayout.solve_exact _ ordered physical anchor).trans (CutLayout.nearest_exact pool dead anchor)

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

private theorem shorter_assoc (a b c : Option (List α)) :
    shorter (shorter a b) c = shorter a (shorter b c) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      cases c with
      | none =>
        by_cases ab : a.length ≤ b.length <;> simp [shorter,ab]
      | some c =>
        by_cases ab : a.length ≤ b.length <;> by_cases bc : b.length ≤ c.length <;>
          by_cases ac : a.length ≤ c.length <;> simp [shorter,ab,bc,ac] <;> omega

private def improveScore (count : α → Nat → Option Nat) (limit : Nat)
    (best : Option (α × Nat)) (candidate : α) : Option (α × Nat) :=
  let bound := (best.map Prod.snd).getD limit
  match count candidate bound with
  | none => best
  | some cost => some (candidate,cost)

private def ActualScore (trial : α → Option (List β)) : Option (α × Nat) → Prop
  | none => True
  | some (candidate,cost) => ∃ points, trial candidate = some points ∧ cost = points.length

private theorem improveScore_exact (trial : α → Option (List β)) (count : α → Nat → Option Nat)
    (counts : ∀ cut bound, count cut bound = boundedLength bound 0 (trial cut))
    (limit : Nat) (best : Option (α × Nat)) (candidate : α)
    (valid : ActualScore trial best) (fits : ∀ xs, trial candidate = some xs → xs.length < limit) :
    let updated := improveScore count limit best candidate
    ActualScore trial updated ∧
      updated.bind (trial ∘ Prod.fst) = shorter (best.bind (trial ∘ Prod.fst)) (trial candidate) := by
  cases answer : trial candidate with
  | none =>
    have unchanged : improveScore count limit best candidate = best := by
      simp [improveScore,counts,answer,boundedLength,bind,Option.bind]
    rw [unchanged]
    refine ⟨valid,?_⟩
    cases best.bind (trial ∘ Prod.fst) <;> rfl
  | some points =>
    cases best with
    | none =>
      have accepted : improveScore count limit none candidate = some (candidate,points.length) := by
        simp [improveScore,counts,answer,boundedLength,fits points answer,bind,Option.bind]
      rw [accepted]
      exact ⟨⟨points,answer,rfl⟩,answer⟩
    | some record =>
      obtain ⟨earlier,cost⟩ := record
      obtain ⟨incumbent,found,rfl⟩ := valid
      by_cases wins : points.length < incumbent.length
      · have accepted : improveScore count limit (some (earlier,incumbent.length)) candidate =
            some (candidate,points.length) := by simp [improveScore,counts,answer,boundedLength,wins,bind,Option.bind]
        rw [accepted]
        refine ⟨⟨points,answer,rfl⟩,?_⟩
        simp [Function.comp_def,found,answer,shorter,Nat.not_le_of_gt wins]
      · have retained : improveScore count limit (some (earlier,incumbent.length)) candidate =
            some (earlier,incumbent.length) := by simp [improveScore,counts,answer,boundedLength,wins,bind,Option.bind]
        rw [retained]
        refine ⟨⟨incumbent,found,rfl⟩,?_⟩
        simp [Function.comp_def,found,answer,shorter,Nat.le_of_not_gt wins]

private theorem chooseScore_exact (trial : α → Option (List β)) (count : α → Nat → Option Nat)
    (counts : ∀ cut bound, count cut bound = boundedLength bound 0 (trial cut))
    (limit : Nat) (fits : ∀ cut xs, trial cut = some xs → xs.length < limit)
    (candidates : List α) (best : Option (α × Nat)) (valid : ActualScore trial best) :
    let selected := candidates.foldl (improveScore count limit) best
    ActualScore trial selected ∧
      selected.bind (trial ∘ Prod.fst) = shorter (best.bind (trial ∘ Prod.fst)) (shortest trial candidates) := by
  induction candidates generalizing best with
  | nil =>
    refine ⟨valid,?_⟩
    simp only [List.foldl_nil,shortest]
    cases best.bind (trial ∘ Prod.fst) <;> rfl
  | cons cut rest ih =>
    have ⟨validUpdate,equalUpdate⟩ := improveScore_exact trial count counts limit best cut valid (fits cut)
    have ⟨validWinner,equalWinner⟩ := ih _ validUpdate
    simp only [List.foldl_cons,shortest]
    exact ⟨validWinner,equalWinner.trans (by rw [equalUpdate,shorter_assoc])⟩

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

/-- The circular sweep using shared ordering and a new point cursor for each cut. -/
def solveMinCircular (p : Nat) (requests : List Reading) : Option (List (Fin (p+1))) :=
  match deadRequests requests with
  | [] => some []
  | q::rest =>
    let pool := candidates p requests
    let layout := CutLayout.prepare pool (q::rest)
    shortest layout.solve (pool.filter (uses q))

/-- Minimize dead residues by sharing both the circular orders and their predecessors. -/
def solveMin (p : Nat) (requests : List Reading) : Option (List (Fin (p+1))) :=
  match deadRequests requests with
  | [] => some []
  | q::rest =>
    let pool := candidates p requests
    let entries := (CutLayout.prepare pool (q::rest)).nearest
    shortest (solveNearest entries) (pool.filter (uses q))

/-- The jump solver that materializes a witness for each candidate cut. -/
def solveMinJumpAll (p : Nat) (requests : List Reading) : Option (List (Fin (p+1))) :=
  match deadRequests requests with
  | [] => some []
  | q::rest =>
    let pool := candidates p requests
    let layout := JumpLayout.prepare (CutLayout.prepare pool (q::rest)).nearest
    shortest layout.solve (pool.filter (uses q))

theorem solveMinJumpAll_exact (p : Nat) (requests : List Reading) :
    solveMinJumpAll p requests = solveMin p requests := by
  cases dead : deadRequests requests with
  | nil => simp [solveMinJumpAll,solveMin,dead]
  | cons q rest =>
    simp only [solveMinJumpAll,solveMin,dead]
    congr 1
    funext anchor
    exact (CutLayout.jump_exact _ _ anchor).trans (CutLayout.nearest_exact _ _ anchor).symm

private inductive JumpSelection (p : Nat) where
  | allLive
  | cut (layout : JumpLayout p) (anchor : Fin (p+1)) (count : Nat)

private def JumpSelection.witness : JumpSelection p → Option (List (Fin (p+1)))
  | .allLive => some []
  | .cut layout anchor _ => layout.solve anchor

private def JumpSelection.count : JumpSelection p → Nat
  | .allLive => 0
  | .cut _ _ count => count

private inductive CountMethod where
  | threshold
  | paired
  | doubling

private inductive CutCounter (p : Nat) where
  | threshold
  | paired (graph : JumpGraph p)
  | doubling (powers : JumpPowers p)

private def CutCounter.prepare (method : CountMethod) (layout : JumpLayout p) : CutCounter p :=
  match method with
  | .threshold => .threshold
  | .paired => .paired (JumpGraph.prepare layout.index)
  | .doubling => .doubling (JumpPowers.prepare (JumpGraph.prepare layout.index) layout.fuel)

private def countCut (layout : JumpLayout p) (counter : CutCounter p) : Fin (p+1) → Nat → Option Nat :=
  match counter with
  | .threshold => layout.countBelow
  | .paired graph => graph.countBelow layout.fuel
  | .doubling powers => powers.countBelow

private theorem countCut_exact (method : CountMethod) (pool : List (Fin (p+1))) (dead : List Reading)
    (anchor : Fin (p+1)) (bound : Nat) :
    let arcs := (CutLayout.prepare pool dead).nearest
    let layout := JumpLayout.prepare arcs
    countCut layout (CutCounter.prepare method layout) anchor bound = boundedLength bound 0 (layout.solve anchor) := by
  cases method with
  | threshold => exact JumpLayout.countBelow_exact _ _ _
  | paired =>
    obtain ⟨ordered,physical⟩ := CutLayout.nearest_ordered pool dead
    exact (JumpGraph.countBelow_exact _ ordered physical anchor bound).trans (JumpLayout.countBelow_exact _ _ _)
  | doubling =>
    obtain ⟨ordered,physical⟩ := CutLayout.nearest_ordered pool dead
    exact (JumpPowers.countBelow_exact _ _ anchor bound).trans
      ((JumpGraph.countBelow_exact _ ordered physical anchor bound).trans (JumpLayout.countBelow_exact _ _ _))

private def chooseJumpWith (prepare : (p : Nat) → List Reading → List (Fin (p+1)))
    (p : Nat) (method : CountMethod) (requests : List Reading) : Option (JumpSelection p) :=
  match deadRequests requests with
  | [] => some .allLive
  | q::rest =>
    let pool := prepare p requests
    let arcs := (CutLayout.prepare pool (q::rest)).nearest
    let layout := JumpLayout.prepare arcs
    let counter := CutCounter.prepare method layout
    let best := (pool.filter (uses q)).foldl (improveScore (countCut layout counter) (layout.fuel+2)) none
    best.map fun (anchor,count) => .cut layout anchor count

private def chooseJump := chooseJumpWith candidates

private theorem chooseJump_exact (p : Nat) (method : CountMethod) (requests : List Reading) :
    (chooseJump p method requests).bind JumpSelection.witness = solveMinJumpAll p requests ∧
      (chooseJump p method requests).map JumpSelection.count = (solveMinJumpAll p requests).map List.length := by
  cases dead : deadRequests requests with
  | nil => simp [chooseJump,chooseJumpWith,solveMinJumpAll,dead,JumpSelection.witness,JumpSelection.count]
  | cons q rest =>
    let pool := candidates p requests
    let arcs := (CutLayout.prepare pool (q::rest)).nearest
    let layout := JumpLayout.prepare arcs
    let counter := CutCounter.prepare method layout
    let anchors := pool.filter (uses q)
    let best := anchors.foldl (improveScore (countCut layout counter) (layout.fuel+2)) none
    obtain ⟨accurate,chosen⟩ := chooseScore_exact layout.solve (countCut layout counter) (countCut_exact method pool (q::rest))
      (layout.fuel+2) layout.solve_size anchors none trivial
    change ActualScore layout.solve best at accurate
    change best.bind (layout.solve ∘ Prod.fst) = shortest layout.solve anchors at chosen
    have selected : chooseJump p method requests = best.map (fun (anchor,n) => .cut layout anchor n) := by
      simp only [chooseJump,chooseJumpWith,dead,best,anchors,pool,layout,arcs,counter]
    rw [selected,solveMinJumpAll,dead]
    change _ = shortest layout.solve anchors ∧ _ = (shortest layout.solve anchors).map List.length
    rw [← chosen]
    cases outcome : best with
    | none => exact ⟨rfl,rfl⟩
    | some score =>
      obtain ⟨anchor,n⟩ := score
      rw [outcome] at accurate
      obtain ⟨points,found,equal⟩ := accurate
      exact ⟨rfl,by simp [Function.comp_def,JumpSelection.count,found,equal]⟩

/-- Count with a strict incumbent bound, then reconstruct only the winning cut. -/
def solveMinJump (p : Nat) (requests : List Reading) : Option (List (Fin (p+1))) :=
  (chooseJump p .threshold requests).bind JumpSelection.witness

/-- Return the optimal number of dead residues, without reconstructing a witness. -/
def minimumDeadCount (p : Nat) (requests : List Reading) : Option Nat :=
  (chooseJump p .threshold requests).map JumpSelection.count

/-- Compare cuts with shared ordinal transitions, then reconstruct the winning witness. -/
def solveMinGraph (p : Nat) (requests : List Reading) : Option (List (Fin (p+1))) :=
  (chooseJump p .paired requests).bind JumpSelection.witness

def minimumDeadCountGraph (p : Nat) (requests : List Reading) : Option Nat :=
  (chooseJump p .paired requests).map JumpSelection.count

/-- Compare cuts with shared power-of-two advances, then reconstruct the winning witness. -/
def solveMinDoubling (p : Nat) (requests : List Reading) : Option (List (Fin (p+1))) :=
  (chooseJump p .doubling requests).bind JumpSelection.witness

def minimumDeadCountDoubling (p : Nat) (requests : List Reading) : Option Nat :=
  (chooseJump p .doubling requests).map JumpSelection.count

/-- The doubling counter with point-by-point endpoint preparation for comparison. -/
def minimumDeadCountDoublingByCheck (p : Nat) (requests : List Reading) : Option Nat :=
  (chooseJumpWith candidatesByCheck p .doubling requests).map JumpSelection.count

theorem minimumDeadCountDoublingByCheck_exact (p : Nat) (requests : List Reading) :
    minimumDeadCountDoublingByCheck p requests = minimumDeadCountDoubling p requests := by
  have same : candidates = candidatesByCheck := funext fun p => funext (candidates_exact p)
  simp only [minimumDeadCountDoublingByCheck,minimumDeadCountDoubling,chooseJump,same]

theorem solveMinJump_exact (p : Nat) (requests : List Reading) :
    solveMinJump p requests = solveMin p requests :=
  (chooseJump_exact p .threshold requests).1.trans (solveMinJumpAll_exact p requests)

theorem minimumDeadCount_exact (p : Nat) (requests : List Reading) :
    minimumDeadCount p requests = (solveMin p requests).map List.length := by
  rw [minimumDeadCount,(chooseJump_exact p .threshold requests).2,solveMinJumpAll_exact]

theorem solveMinGraph_exact (p : Nat) (requests : List Reading) :
    solveMinGraph p requests = solveMinJump p requests :=
  (chooseJump_exact p .paired requests).1.trans (chooseJump_exact p .threshold requests).1.symm

theorem minimumDeadCountGraph_exact (p : Nat) (requests : List Reading) :
    minimumDeadCountGraph p requests = minimumDeadCount p requests :=
  (chooseJump_exact p .paired requests).2.trans (chooseJump_exact p .threshold requests).2.symm

theorem solveMinDoubling_exact (p : Nat) (requests : List Reading) :
    solveMinDoubling p requests = solveMinGraph p requests :=
  (chooseJump_exact p .doubling requests).1.trans (chooseJump_exact p .paired requests).1.symm

theorem minimumDeadCountDoubling_exact (p : Nat) (requests : List Reading) :
    minimumDeadCountDoubling p requests = minimumDeadCountGraph p requests :=
  (chooseJump_exact p .doubling requests).2.trans (chooseJump_exact p .paired requests).2.symm

theorem solveMin_eq_circular (p : Nat) (requests : List Reading) :
    solveMin p requests = solveMinCircular p requests := by
  cases dead : deadRequests requests with
  | nil => simp [solveMin,solveMinCircular,dead]
  | cons q rest =>
    simp only [solveMin,solveMinCircular,dead]
    congr 1
    funext anchor
    exact (CutLayout.nearest_exact _ _ anchor).trans (CutLayout.solve_exact _ _ anchor).symm

theorem solveMin_eq_sorted (p : Nat) (requests : List Reading) :
    solveMin p requests = solveMinSorted p requests := by
  rw [solveMin_eq_circular]
  cases dead : deadRequests requests with
  | nil => simp [solveMinCircular,solveMinSorted,solveMinWith,dead]
  | cons q rest =>
    simp only [solveMinCircular,solveMinSorted,solveMinWith,dead]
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

theorem minimumDeadCount_spec (p : Nat) (requests : List Reading) (n : Nat) :
    minimumDeadCount p requests = some n ↔
      (∃ row : Row p, Fits requests row ∧ zeroCount row = n) ∧
      (∀ row : Row p, Fits requests row → n ≤ zeroCount row) := by
  rw [minimumDeadCount_exact]
  constructor
  · intro chosen
    obtain ⟨points,found,rfl⟩ := Option.map_eq_some'.mp chosen
    exact ⟨⟨_,solveMin_sound found,solveMin_count found⟩,solveMin_optimal found⟩
  · rintro ⟨⟨row,fit,count⟩,optimal⟩
    obtain ⟨points,found⟩ := Option.isSome_iff_exists.mp ((solveMin_complete p requests).mpr ⟨row,fit⟩)
    have upper := solveMin_optimal found row fit
    rw [count] at upper
    have lower := optimal _ (solveMin_sound found)
    rw [solveMin_count found] at lower
    simp [found,Nat.le_antisymm upper lower]

theorem minimumDeadCount_physical (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (p : Nat) (origin : Int) (requests : List Reading) (n : Nat) :
    minimumDeadCount p requests = some n ↔
      (∃ row : Row p, Holds rule origin requests (rowSeed origin (fun x => row (residue p x))) ∧ zeroCount row = n) ∧
      (∀ row : Row p, Holds rule origin requests (rowSeed origin (fun x => row (residue p x))) → n ≤ zeroCount row) := by
  simp only [minimumDeadCount_spec,fits_physical rule supported origin requests]

theorem solveMin_size {requests : List Reading} {points : List (Fin (p+1))}
    (found : solveMin p requests = some points) : points.length ≤ (requests.filter fun q => !q.live).length := by
  have feasible := (solve_complete p requests).mpr ⟨_,solveMin_sound found⟩
  obtain ⟨baseline,hit⟩ := Option.isSome_iff_exists.mp feasible
  obtain ⟨answer,chosen,bound⟩ := solveMin_le requests baseline (solve_sound hit)
  cases Option.some.inj (found.symm.trans chosen)
  exact (solve_size hit) ▸ bound

def compileMin (p : Nat) (origin : Int) (requests : List Reading) : Option (FrontProgram p) :=
  (solveMin p requests).map fun points => ⟨SparseRow.ofZeros p points,origin,0⟩

def compileMinJump (p : Nat) (origin : Int) (requests : List Reading) : Option (FrontProgram p) :=
  (solveMinJump p requests).map fun points => ⟨SparseRow.ofZeros p points,origin,0⟩

def compileMinGraph (p : Nat) (origin : Int) (requests : List Reading) : Option (FrontProgram p) :=
  (solveMinGraph p requests).map fun points => ⟨SparseRow.ofZeros p points,origin,0⟩

def compileMinDoubling (p : Nat) (origin : Int) (requests : List Reading) : Option (FrontProgram p) :=
  (solveMinDoubling p requests).map fun points => ⟨SparseRow.ofZeros p points,origin,0⟩

theorem compileMinDoubling_exact (p : Nat) (origin : Int) (requests : List Reading) :
    compileMinDoubling p origin requests = compileMinGraph p origin requests := by
  rw [compileMinDoubling,solveMinDoubling_exact,compileMinGraph]

theorem compileMinGraph_exact (p : Nat) (origin : Int) (requests : List Reading) :
    compileMinGraph p origin requests = compileMinJump p origin requests := by
  rw [compileMinGraph,solveMinGraph_exact,compileMinJump]

theorem compileMinJump_exact (p : Nat) (origin : Int) (requests : List Reading) :
    compileMinJump p origin requests = compileMin p origin requests := by
  rw [compileMinJump,compileMin,solveMinJump_exact]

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
