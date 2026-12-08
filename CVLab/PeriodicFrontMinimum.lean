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

private def solveLine (coord : α → Nat) (pool : List α) (spans : List Span) : Option (List α) :=
  greedy coord (orderedBy (fun x => coord x) pool |>.reverse) spans.length (orderedBy Span.hi spans)

private theorem solveLine_sound (coord : α → Nat) (pool : List α) (spans : List Span)
    (points : List α) (found : solveLine coord pool spans = some points) :
    (∀ x ∈ points, x ∈ pool) ∧ Hits coord spans points := by
  obtain ⟨allowed,hits⟩ := greedy_sound coord _ _ _ points found
  constructor
  · intro x member
    exact (mem_orderedBy ..).mp (List.mem_reverse.mp (allowed x member))
  · exact fun s listed => hits s ((mem_orderedBy ..).mpr listed)

private theorem solveLine_min (coord : α → Nat) (pool : List α) (spans : List Span)
    (witness : List α) (allowed : ∀ x ∈ witness, x ∈ pool) (hits : Hits coord spans witness) :
    ∃ points, solveLine coord pool spans = some points ∧ points.length ≤ witness.length := by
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

private def Covers (qs : List Reading) (points : List (Fin (p+1))) : Prop :=
  ∀ q ∈ qs, ∃ i ∈ points, q.Uses p i

private def anchorSolve (pool : List (Fin (p+1))) (dead : List Reading) (anchor : Fin (p+1)) :
    Option (List (Fin (p+1))) :=
  (solveLine (offset anchor) pool ((missedRequests anchor dead).map (cutSpan anchor))).map (anchor :: ·)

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
  refine ⟨anchor::tail,by simp [anchorSolve,found],?_⟩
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

/-- Minimize the number of dead residues. Each trial cuts the circle at
an allowed endpoint in the first requested dead arc. -/
def solveMin (p : Nat) (requests : List Reading) : Option (List (Fin (p+1))) :=
  match deadRequests requests with
  | [] => some []
  | q::rest =>
    let pool := candidates p requests
    shortest (anchorSolve pool (q::rest)) (pool.filter (uses q))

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
    have empty : [] = points := by simpa [solveMin,dead] using found
    subst points
    simp [dead,Covers]
  | cons q rest =>
    have hit : shortest (anchorSolve (candidates p requests) (q::rest))
        ((candidates p requests).filter (uses q)) = some points := by
      simpa [solveMin,dead] using found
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
  | nil => exact ⟨[],by simp [solveMin,dead],Nat.zero_le _⟩
  | cons q rest =>
    have projectedCovers : Covers (q::rest) projected := dead ▸ reprCovers
    obtain ⟨a,member,usesAnchor⟩ := projectedCovers q List.mem_cons_self
    obtain ⟨trial,hit,bound⟩ := anchorSolve_min pool (q::rest) projected reprAllowed projectedCovers a member
    have included : a ∈ pool.filter (uses q) :=
      List.mem_filter.mpr ⟨reprAllowed a member,(uses_exact ..).mpr usesAnchor⟩
    obtain ⟨points,found,short⟩ := shortest_le (anchorSolve pool (q::rest)) _ a included trial hit
    refine ⟨points,?_,Nat.le_trans short ?_⟩
    · simpa [solveMin,dead,pool] using found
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
