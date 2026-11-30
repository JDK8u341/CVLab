import CVLab.RectangularCausalCut

namespace CVLab.RectangularCausalCut

open CausalStrip (Action)

/-- A closed cut with the last included anchor ordered by column, time, then row. -/
def BeforeAt (cut site : SpacetimeSite) : Prop :=
  site.2.1 < cut.2.1 ∨ site.2.1 = cut.2.1 ∧
    (site.1 < cut.1 ∨ site.1 = cut.1 ∧ site.2.2 ≤ cut.2.2)

instance (cut site : SpacetimeSite) : Decidable (BeforeAt cut site) :=
  inferInstanceAs (Decidable (_ ∨ _ ∧ (_ ∨ _ ∧ _)))

def SharedAt (span h time : Nat) (cut p : SpacetimeSite) : Prop :=
  (∃ l, BeforeAt cut l ∧ Access span h time l p) ∧
  (∃ r, ¬ BeforeAt cut r ∧ Access span h time r p)

private theorem access_bounds (span h time : Nat) (a p : SpacetimeSite)
    (visit : Access span h time a p) :
    p.1 ≤ time ∧ -((time-p.1 : Nat) : Int) ≤ p.2.2 ∧
      p.2.2 < (h : Int)+((time-p.1 : Nat) : Int) ∧
      a.2.1-1 ≤ p.2.1 ∧ p.2.1 ≤ a.2.1+1 := by
  rcases a with ⟨ta,xa,ya⟩
  rcases p with ⟨t,x,y⟩
  simp only [Access,Active,Prod.fst,Prod.snd,Prod.mk.injEq] at *
  rcases visit with ⟨active,same,reads⟩ | ⟨active,eq⟩ | observation <;> omega

theorem shared_bounds (span h time : Nat) (cut p : SpacetimeSite)
    (inside : SharedAt span h time cut p) :
    p.1 ≤ time ∧ -((time-p.1 : Nat) : Int) ≤ p.2.2 ∧
      p.2.2 < (h : Int)+((time-p.1 : Nat) : Int) ∧
      cut.2.1-1 ≤ p.2.1 ∧ p.2.1 ≤ cut.2.1+1 := by
  obtain ⟨⟨l,early,readsL⟩,⟨r,late,readsR⟩⟩ := inside
  have left := access_bounds _ _ _ _ _ readsL
  have right := access_bounds _ _ _ _ _ readsR
  unfold BeforeAt at early late
  omega

/-- Two different flank columns can occupy the same time and row only
    when both halves read from the cut column in that layer. -/
private theorem right_flank (span h time : Nat) (k t : Nat) (c z y : Int)
    (inside : SharedAt span h time (k,(c,z)) (t,(c+1,y))) :
    ∃ u : Int, Active span h time (t,(c,u)) ∧
      u-1 ≤ y ∧ y ≤ u+1 ∧ (t < k ∨ t = k ∧ u ≤ z) := by
  obtain ⟨⟨⟨ta,xa,ya⟩,early,reads⟩,_⟩ := inside
  simp only [Access,Active,BeforeAt,Prod.fst,Prod.snd,Prod.mk.injEq] at *
  rcases reads with ⟨active,same,near⟩ | ⟨active,atSite⟩ | observation
  · have column : xa = c := by omega
    subst xa
    subst ta
    exact ⟨ya,active,by omega,by omega,by omega⟩
  · omega
  · omega

private theorem left_flank (span h time : Nat) (k t : Nat) (c z y : Int)
    (inside : SharedAt span h time (k,(c,z)) (t,(c-1,y))) :
    ∃ u : Int, Active span h time (t,(c,u)) ∧
      u-1 ≤ y ∧ y ≤ u+1 ∧ (k < t ∨ t = k ∧ z < u) := by
  obtain ⟨_,⟨⟨ta,xa,ya⟩,late,reads⟩⟩ := inside
  simp only [Access,Active,BeforeAt,Prod.fst,Prod.snd,Prod.mk.injEq] at *
  rcases reads with ⟨active,same,near⟩ | ⟨active,atSite⟩ | observation
  · have column : xa = c := by omega
    subst xa
    subst ta
    exact ⟨ya,active,by omega,by omega,by omega⟩
  · omega
  · omega

private def CanOverlap (h time : Nat) (cut : SpacetimeSite) : Prop :=
  cut.1 < time-1 ∨ cut.1 = time-1 ∧ 0 ≤ cut.2.2 ∧ cut.2.2 < (h : Int)-1

private instance (h time : Nat) (cut : SpacetimeSite) : Decidable (CanOverlap h time cut) :=
  inferInstanceAs (Decidable (_ ∨ _ ∧ _ ∧ _))

private theorem overlap (span h time : Nat) (k t : Nat) (c z y : Int)
    (left : SharedAt span h time (k,(c,z)) (t,(c-1,y)))
    (right : SharedAt span h time (k,(c,z)) (t,(c+1,y))) :
    CanOverlap h time (k,(c,z)) ∧ t = k ∧ z ≤ y ∧ y ≤ z+1 := by
  obtain ⟨l,validL,lowL,highL,late⟩ := left_flank _ _ _ _ _ _ _ _ left
  obtain ⟨r,validR,lowR,highR,early⟩ := right_flank _ _ _ _ _ _ _ _ right
  simp only [Active,CanOverlap,Prod.fst,Prod.snd] at *
  omega

private theorem terminal (span h time : Nat) (cut : SpacetimeSite) (x y : Int)
    (inside : SharedAt span h time cut (time,(x,y))) :
    x = cut.2.1 ∧ 0 ≤ y ∧ y < (h : Int) ∧
      (CanOverlap h time cut → y < (((h-1 : Nat)) : Int)) := by
  obtain ⟨⟨⟨tl,xl,yl⟩,early,left⟩,⟨⟨tr,xr,yr⟩,late,right⟩⟩ := inside
  rcases cut with ⟨k,c,z⟩
  simp only [Access,Active,BeforeAt,CanOverlap,Prod.fst,Prod.snd,Prod.mk.injEq] at *
  rcases left with ⟨active,same,near⟩ | ⟨active,eq⟩ | observation <;>
    rcases right with ⟨active',same',near'⟩ | ⟨active',eq'⟩ | observation' <;> omega

private def Extra (h time : Nat) (cut p : SpacetimeSite) : Prop :=
  CanOverlap h time cut ∧ p.1 = cut.1 ∧ cut.2.2 ≤ p.2.2 ∧ p.2.2 ≤ cut.2.2+1

private instance (h time : Nat) (cut p : SpacetimeSite) : Decidable (Extra h time cut p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def pack (h time : Nat) (cut p : SpacetimeSite) : SpacetimeSite :=
  let col := if p.2.1 = cut.2.1 then 0
    else if p.2.1 = cut.2.1+1 ∧ Extra h time cut p then 2 else 1
  (p.1,(col,p.2.2))

private theorem pack_separates (span h time : Nat) (cut p q : SpacetimeSite)
    (hp : SharedAt span h time cut p) (hq : SharedAt span h time cut q)
    (same : pack h time cut p = pack h time cut q) : p = q := by
  rcases cut with ⟨k,c,z⟩
  rcases p with ⟨t,x,y⟩
  rcases q with ⟨u,w,v⟩
  have layers := congrArg Prod.fst same
  have rows := congrArg (fun s => s.2.2) same
  change t = u at layers
  change y = v at rows
  subst u
  subst v
  have hpBounds := shared_bounds _ _ _ _ _ hp
  have hqBounds := shared_bounds _ _ _ _ _ hq
  simp only [Prod.fst,Prod.snd] at hpBounds hqBounds
  have hpColumn : x = c-1 ∨ x = c ∨ x = c+1 := by omega
  have hqColumn : w = c-1 ∨ w = c ∨ w = c+1 := by omega
  have noLeftCenter : c-1 ≠ c := by omega
  have noRightCenter : c+1 ≠ c := by omega
  have flanks : c-1 ≠ c+1 := by omega
  have tagCenter : (pack h time (k,(c,z)) (t,(c,y))).2.1 = 0 := by simp [pack]
  have tagLeft : (pack h time (k,(c,z)) (t,(c-1,y))).2.1 = 1 := by
    simp [pack,noLeftCenter,flanks]
  have tagRight : (pack h time (k,(c,z)) (t,(c+1,y))).2.1 =
      if Extra h time (k,(c,z)) (t,(c+1,y)) then 2 else 1 := by simp [pack,noRightCenter]
  rcases hpColumn with colX | colX | colX <;> rcases hqColumn with colW | colW | colW <;> subst x <;> subst w
  all_goals try rfl
  all_goals
    have tag := congrArg (fun s => s.2.1) same
    rw [show (fun s : SpacetimeSite => s.2.1) = Prod.fst ∘ Prod.snd from rfl,Function.comp_apply,
      Function.comp_apply] at tag
    simp only [tagCenter,tagLeft,tagRight] at tag
  all_goals
    first
    | contradiction
    | omega
    | split at tag <;> omega
    | have zone : Extra h time (k,(c,z)) (t,(c+1,y)) := by
        first
        | exact overlap span h time k t c z y hp hq
        | exact overlap span h time k t c z y hq hp
      simp [zone] at tag

private def terminalHeight (h time : Nat) (cut : SpacetimeSite) : Nat :=
  if CanOverlap h time cut then h-1 else h

private def extras (h time : Nat) (cut : SpacetimeSite) : List SpacetimeSite :=
  if CanOverlap h time cut then sectionCells cut.1 2 cut.2.2 2 else []

private def packedSites (h time : Nat) (cut : SpacetimeSite) : List SpacetimeSite :=
  CausalStrip.column (-1) 0 (h+2) (time-1) ++ CausalStrip.column (-1) 1 (h+2) (time-1) ++
    sectionCells time 0 0 (terminalHeight h time cut) ++ extras h time cut

private theorem pack_included (span h time : Nat) (next : 0 < time) (cut p : SpacetimeSite)
    (inside : SharedAt span h time cut p) : pack h time cut p ∈ packedSites h time cut := by
  rcases p with ⟨t,x,y⟩
  obtain ⟨atMost,lower,upper,_,_⟩ := shared_bounds _ _ _ _ _ inside
  simp only [Prod.fst,Prod.snd] at atMost lower upper
  by_cases last : t = time
  · subst t
    obtain ⟨same,lo,hi,limited⟩ := terminal _ _ _ _ _ _ inside
    have inEnd : (time,(0,y)) ∈ sectionCells time 0 0 (terminalHeight h time cut) := by
      apply (section_mem ..).mpr
      refine ⟨rfl,rfl,lo,?_⟩
      simp only [Prod.snd,Int.zero_add,terminalHeight]
      split
      · exact limited (by assumption)
      · exact hi
    simp only [pack,Prod.fst,Prod.snd,same,if_true,packedSites,List.mem_append]
    exact Or.inl (Or.inr inEnd)
  · have inColumn (c : Int) : (t,(c,y)) ∈ CausalStrip.column (-1) c (h+2) (time-1) := by
      apply CausalStrip.mem_column_of_bounds (p := (t,(c,y))) <;>
        simp only [Prod.fst,Prod.snd] <;> omega
    by_cases center : x = cut.2.1
    · simp only [pack,Prod.fst,Prod.snd,center,if_true,packedSites,List.mem_append]
      exact Or.inl (Or.inl (Or.inl (inColumn 0)))
    · by_cases special : x = cut.2.1+1 ∧ Extra h time cut (t,(x,y))
      · obtain ⟨atCut,sameTime,lo,hi⟩ := special.2
        change cut.2.2 ≤ y at lo
        change y ≤ cut.2.2+1 at hi
        have tag : pack h time cut (t,(x,y)) = (t,(2,y)) := by
          unfold pack
          rw [if_neg center,if_pos special]
        simp only [tag,packedSites,List.mem_append,extras,if_pos atCut]
        exact Or.inr ((section_mem ..).mpr ⟨sameTime,rfl,lo,by simpa using (show y < cut.2.2+2 by omega)⟩)
      · simp only [pack,Prod.fst,Prod.snd,center,special,if_false,packedSites,List.mem_append]
        exact Or.inl (Or.inl (Or.inr (inColumn 1)))

def widthBound (h time : Nat) : Nat :=
  if h = 1 ∧ time = 1 then 7 else 2*((time+1)*(h+time))-h+1

/-- Uniform bound for every lexicographic cut of any positive-height rectangle. -/
theorem shared_width_upper (span h time : Nat) (tall : 1 ≤ h) (next : 0 < time)
    (cut : SpacetimeSite) (sites : List SpacetimeSite) (unique : sites.Nodup)
    (shared : ∀ p ∈ sites, SharedAt span h time cut p) :
    sites.length ≤ widthBound h time := by
  have uniquePacked : (sites.map (pack h time cut)).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_iff_getElem).mpr
    intro i j hi hj order eq
    have same := pack_separates _ _ _ _ _ _
      (shared _ (List.getElem_mem hi)) (shared _ (List.getElem_mem hj)) eq
    exact (List.pairwise_iff_getElem.mp unique i j hi hj order) same
  have bound := nodup_length_of_subset _ (packedSites h time cut) uniquePacked (fun p hp => by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact pack_included _ _ _ next _ _ (shared q hq))
  simp only [packedSites,List.length_map,List.length_append,CausalStrip.column_length,sectionCells,
    List.length_range,terminalHeight,extras] at bound
  by_cases singleton : h = 1 ∧ time = 1
  · obtain ⟨rfl,rfl⟩ := singleton
    have impossible : ¬ CanOverlap 1 1 cut := by simp [CanOverlap]
    simpa [widthBound,impossible] using bound
  have shape : (time-1+1)*(h+2+(time-1)) = time*(h+time)+time := by
    rw [show time-1+1 = time by omega,show h+2+(time-1) = h+time+1 by omega,Nat.mul_add,Nat.mul_one]
  rw [shape] at bound
  rw [widthBound,if_neg singleton,Nat.add_mul,Nat.one_mul]
  split at bound <;> simp only [List.length_nil,List.length_map,List.length_range] at bound <;> omega

private def sweepPrecedes (a b : Action) : Bool := decide (BeforeAt (anchor b) (anchor a))

def ordered (span h time : Nat) : List Action :=
  (CausalStrip.raw (pins span h time)).mergeSort sweepPrecedes

theorem ordered_perm (span h time : Nat) : (ordered span h time).Perm (CausalStrip.raw (pins span h time)) :=
  List.mergeSort_perm ..

private theorem before_trans (a b c : SpacetimeSite) (ab : BeforeAt b a) (bc : BeforeAt c b) :
    BeforeAt c a := by
  simp only [BeforeAt] at *
  omega

private theorem before_total (a b : SpacetimeSite) : BeforeAt a b ∨ BeforeAt b a := by
  simp only [BeforeAt]
  omega

private theorem before_antisymm (a b : SpacetimeSite) (ab : BeforeAt b a) (ba : BeforeAt a b) : a = b := by
  rcases a with ⟨ta,xa,ya⟩
  rcases b with ⟨tb,xb,yb⟩
  simp only [BeforeAt,Prod.fst,Prod.snd,Prod.mk.injEq] at *
  omega

private theorem before_refl (a : SpacetimeSite) : BeforeAt a a := by
  simp [BeforeAt]

theorem ordered_sorted (span h time : Nat) :
    (ordered span h time).Pairwise (fun a b => BeforeAt (anchor b) (anchor a)) := by
  apply (List.sorted_mergeSort (le := sweepPrecedes) ?_ ?_ _).imp
  · intro a b
    exact of_decide_eq_true
  · intro a b c ab bc
    exact decide_eq_true (before_trans _ _ _ (of_decide_eq_true ab) (of_decide_eq_true bc))
  · intro a b
    rw [Bool.or_eq_true]
    rcases before_total (anchor a) (anchor b) with ba | ab
    · exact Or.inr (decide_eq_true ba)
    · exact Or.inl (decide_eq_true ab)

private theorem pin_anchors (span h time : Nat) : ((pins span h time).map Prod.fst).Nodup := by
  have shape : (pins span h time).map Prod.fst =
      (List.range span).flatMap (fun (x : Nat) => sectionCells time (x : Int) 0 h) := by
    simp [pins,sectionCells,List.map_flatMap,List.map_map,Function.comp_def]
  rw [shape]
  apply flatten_distinct
  · intro x _
    exact section_distinct time (x : Int) 0 h
  · apply (List.nodup_range).imp
    intro x y different p first second
    have a := ((section_mem ..).mp first).2.1
    have b := ((section_mem ..).mp second).2.1
    omega

private theorem raw_anchors (span h time : Nat) (wide : 0 < span) (tall : 0 < h) :
    ((CausalStrip.raw (pins span h time)).map anchor).Nodup := by
  have shape : (CausalStrip.raw (pins span h time)).map anchor =
      distinctPlanarChecks ((pins span h time).map Prod.fst) ++ (pins span h time).map Prod.fst := by
    simp [CausalStrip.raw,List.map_map,Function.comp_def,anchor]
  rw [shape]
  apply List.pairwise_append.mpr
  refine ⟨?_,pin_anchors span h time,?_⟩
  · unfold distinctPlanarChecks
    exact Std.TreeSet.distinct_toList.imp (fun different same => different (Std.compare_eq_iff_eq.mpr same))
  · intro a update b observed same
    have early := ((active_iff _ _ _ wide tall a).mp update).1
    obtain ⟨pin,listed,fromPin⟩ := List.mem_map.mp observed
    have last := ((pins_iff _ _ _ pin).mp listed).1
    rw [fromPin,← same] at last
    omega

private theorem cut_width_upper (r : Rule) (span h time : Nat) (wide : 0 < span)
    (tall : 1 ≤ h) (next : 0 < time) (cut : SpacetimeSite) (earlier later : List Action)
    (allActions : (earlier++later).Perm (CausalStrip.raw (pins span h time)))
    (before : ∀ a ∈ earlier, BeforeAt cut (anchor a)) (after : ∀ a ∈ later, ¬ BeforeAt cut (anchor a)) :
    (ColumnSweep.suffixBoundary (Action.clause r) earlier later []).length ≤ widthBound h time := by
  apply shared_width_upper span h time tall next cut _ (suffix_distinct _ _ _ _ List.nodup_nil)
  intro p listed
  obtain ⟨left,right⟩ := (ColumnSweep.closedCut_iff ..).mp listed
  obtain ⟨a,ha,usesA⟩ := (ColumnSweep.mem_scope ..).mp left
  obtain ⟨b,hb,usesB⟩ := (ColumnSweep.mem_scope ..).mp right
  have goodA := (action_good _ _ _ wide tall a).mp (allActions.mem_iff.mp (List.mem_append_left _ ha))
  have goodB := (action_good _ _ _ wide tall b).mp (allActions.mem_iff.mp (List.mem_append_right _ hb))
  exact ⟨⟨anchor a,before a ha,access _ _ _ a p goodA ((supports_clause ..).mp usesA)⟩,
    ⟨anchor b,after b hb,access _ _ _ b p goodB ((supports_clause ..).mp usesB)⟩⟩

theorem sweep_width_upper (r : Rule) (span h time : Nat) (wide : 0 < span)
    (tall : 1 ≤ h) (next : 0 < time) (earlier later : List Action)
    (split : earlier++later = ordered span h time) :
    (ColumnSweep.suffixBoundary (Action.clause r) earlier later []).length ≤ widthBound h time := by
  by_cases nonempty : earlier = []
  · subst earlier
    exact Nat.zero_le _
  · let last := earlier.getLast nonempty
    have lastMem : last ∈ earlier := List.getLast_mem _
    have allActions : (earlier++later).Perm (CausalStrip.raw (pins span h time)) := split ▸ ordered_perm span h time
    have sorted := split ▸ ordered_sorted span h time
    have unique := ((allActions.map anchor).nodup_iff).mpr (raw_anchors span h time wide tall)
    rw [List.map_append] at unique
    exact cut_width_upper r span h time wide tall next (anchor last) earlier later allActions
      (fun a has => by
        have pairs := (List.pairwise_append.mp sorted).1
        rw [← List.dropLast_concat_getLast nonempty] at pairs has
        rcases List.mem_append.mp has with left | right
        · exact (List.pairwise_append.mp pairs).2.2 a left last List.mem_cons_self
        · rw [List.mem_singleton.mp right]
          exact before_refl _)
      (fun b has notStrict => by
        have increasing := (List.pairwise_append.mp sorted).2.2 last lastMem b has
        have compare := before_antisymm _ _ increasing notStrict
        exact (List.pairwise_append.mp unique).2.2 _ (List.mem_map_of_mem lastMem) _
          (List.mem_map_of_mem has) compare)

def prefixAt (cut : SpacetimeSite) (actions : List Action) : List Action :=
  actions.filter fun a => decide (BeforeAt cut (anchor a))

def suffixAt (cut : SpacetimeSite) (actions : List Action) : List Action :=
  actions.filter fun a => !decide (BeforeAt cut (anchor a))

theorem sweep_split (cut : SpacetimeSite) (actions : List Action)
    (sorted : actions.Pairwise (fun a b => BeforeAt (anchor b) (anchor a))) :
    prefixAt cut actions ++ suffixAt cut actions = actions := by
  unfold prefixAt suffixAt
  induction actions with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sorted
    by_cases first : BeforeAt cut (anchor a)
    · simp only [List.filter_cons,decide_eq_true first,Bool.not_true,List.cons_append]
      exact congrArg (List.cons a) (ih rest)
    · have late (b : Action) (listed : b ∈ tail) : ¬ BeforeAt cut (anchor b) :=
        fun early => first (before_trans _ _ _ (head b listed) early)
      have none : tail.filter (fun b => decide (BeforeAt cut (anchor b))) = [] :=
        List.filter_eq_nil_iff.mpr fun b listed eq => late b listed (of_decide_eq_true eq)
      have allLate : tail.filter (fun b => !decide (BeforeAt cut (anchor b))) = tail :=
        List.filter_eq_self.mpr fun b listed => by simp [late b listed]
      simp [first,none,allLate]

private theorem of_access (span h time : Nat) (k p : SpacetimeSite)
    (uses : Access span h time k p) : ∃ a, anchor a = k ∧ goodAction span h time a ∧ supports p a := by
  rcases uses with ⟨active,layer,near⟩ | ⟨active,atOutput⟩ | ⟨atEnd,loX,hiX,loY,hiY,atPin⟩
  · exact ⟨.update k,rfl,active,(update_reads_iff ..).mpr (Or.inr ⟨layer,near⟩)⟩
  · exact ⟨.update k,rfl,active,(update_reads_iff ..).mpr (Or.inl atOutput)⟩
  · exact ⟨.pin k true,rfl,(pins_iff ..).mpr ⟨atEnd,rfl,loX,hiX,loY,hiY⟩,atPin⟩

theorem sweep_sides (r : Rule) (span h time : Nat) (wide : 0 < span) (tall : 0 < h)
    (cut p : SpacetimeSite) :
    p ∈ ColumnSweep.suffixBoundary (Action.clause r)
      (prefixAt cut (ordered span h time)) (suffixAt cut (ordered span h time)) [] ↔
    SharedAt span h time cut p := by
  rw [ColumnSweep.closedCut_iff]
  simp only [ColumnSweep.mem_scope,prefixAt,suffixAt,List.mem_filter,decide_eq_true_eq,
    Bool.not_eq_true',decide_eq_false_iff_not,(ordered_perm span h time).mem_iff,
    action_good _ _ _ wide tall,supports_clause,SharedAt]
  constructor
  · rintro ⟨⟨a,⟨goodA,before⟩,usesA⟩,⟨b,⟨goodB,after⟩,usesB⟩⟩
    exact ⟨⟨anchor a,before,access _ _ _ _ _ goodA usesA⟩,⟨anchor b,after,access _ _ _ _ _ goodB usesB⟩⟩
  · rintro ⟨⟨l,before,usesL⟩,⟨m,after,usesM⟩⟩
    obtain ⟨a,sameA,goodA,usesA⟩ := of_access _ _ _ _ _ usesL
    obtain ⟨b,sameB,goodB,usesB⟩ := of_access _ _ _ _ _ usesM
    exact ⟨⟨a,⟨goodA,sameA ▸ before⟩,usesA⟩,⟨b,⟨goodB,sameB ▸ after⟩,usesB⟩⟩

theorem sweep_attained (r : Rule) (span h time : Nat) (wide : 3 ≤ span) (tall : 2 ≤ h) (next : 0 < time) :
    ∃ earlier later : List Action, earlier++later = ordered span h time ∧
      (ColumnSweep.suffixBoundary (Action.clause r) earlier later []).length = widthBound h time := by
  let cut : SpacetimeSite := (time-1,(1,(h : Int)-2))
  let sweep := ordered span h time
  refine ⟨prefixAt cut sweep,suffixAt cut sweep,sweep_split cut sweep (ordered_sorted ..),?_⟩
  have early : (prefixAt cut sweep).Perm (firstHalf span h time) :=
    (ordered_perm span h time).filter _
  have late : (suffixAt cut sweep).Perm (secondHalf span h time) :=
    (ordered_perm span h time).filter _
  simpa [widthBound,show h ≠ 1 by omega] using width_of_boundary r span h time wide tall next _ _ early late

end CVLab.RectangularCausalCut
