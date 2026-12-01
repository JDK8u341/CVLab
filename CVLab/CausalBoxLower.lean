import CVLab.SingleRowSweepWidth

namespace CVLab.RectangularCausalCut

open CausalStrip (Action)

private theorem least_nat (P : Nat → Prop) (somewhere : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  classical
  obtain ⟨n,known⟩ := somewhere
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ m < n, P m
    · obtain ⟨m,before,found⟩ := earlier
      exact ih m before found
    · exact ⟨n,known,fun m before found => earlier ⟨m,before,found⟩⟩

private def Full {ι α : Type} [DecidableEq α] {n : Nat}
    (labels : List α) (site : Fin n → ι → α) (count : Nat) (x : Fin n) : Prop :=
  ∀ track, site x track ∈ labels.take count

/-- At the first time a column has been completely processed, no other
    column has been completely processed. One action changes one label. -/
private theorem first_full {ι α : Type} [DecidableEq α] {n : Nat}
    (labels : List α) (site : Fin n → ι → α) (column : Fin n) (track : ι)
    (separate : ∀ {x y a b}, site x a = site y b → x = y)
    (covered : ∀ x s, site x s ∈ labels) :
    ∃ count, ∃ x, Full labels site count x ∧ ∀ y ≠ x, ¬ Full labels site count y := by
  let complete (count : Nat) := ∃ x, Full labels site count x
  have existsFull : complete labels.length := ⟨column,fun s => List.take_length ▸ covered column s⟩
  obtain ⟨count,⟨x,done⟩,first⟩ := least_nat complete ⟨_,existsFull⟩
  have positive : 0 < count := by
    apply Classical.byContradiction
    intro zero
    have h := done track
    simp [show count = 0 by omega] at h
  have atMost : count ≤ labels.length := by
    apply Classical.byContradiction
    intro later
    exact first labels.length (by omega) existsFull
  obtain ⟨previous,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : count ≠ 0)
  have index : previous < labels.length := by omega
  have adds (y : Fin n) (finished : Full labels site (previous+1) y) :
      ∃ s, site y s = labels[previous] := by
    classical
    apply Classical.byContradiction
    intro no
    apply first previous (by omega)
    refine ⟨y,?_⟩
    intro s
    have present := finished s
    rw [List.take_succ_eq_append_getElem index,List.mem_append,List.mem_singleton] at present
    exact present.resolve_right (fun same => no ⟨s,same⟩)
  refine ⟨previous+1,x,done,?_⟩
  intro y notX finished
  obtain ⟨a,atA⟩ := adds x done
  obtain ⟨b,atB⟩ := adds y finished
  exact notX (separate (atB.trans atA.symm))

private theorem fin_line_change {n : Nat} (color : Fin n → Bool) (a b : Fin n)
    (different : color a ≠ color b) :
    ∃ k : Nat, ∃ after : k+1 < n,
      color ⟨k,by omega⟩ ≠ color ⟨k+1,after⟩ := by
  classical
  apply Classical.byContradiction
  intro noStep
  have stable (k : Nat) (after : k+1 < n) : color ⟨k,by omega⟩ = color ⟨k+1,after⟩ := by
    apply Classical.byContradiction
    intro unequal
    exact noStep ⟨k,after,unequal⟩
  have zero : 0 < n := by have h := a.isLt; omega
  have base (k : Nat) (inside : k < n) : color ⟨k,inside⟩ = color ⟨0,zero⟩ := by
    induction k with
    | zero => rfl
    | succ k ih => exact (stable k inside).symm.trans (ih (by omega))
  exact different ((base a.val a.isLt).trans (base b.val b.isLt).symm)

private def updateLabel : Action → Option SpacetimeSite
  | .update e => some e
  | .pin .. => none

private def colorAt (actions : List Action) (count : Nat) (event : SpacetimeSite) : Bool :=
  ((actions.map updateLabel).take count).contains (some event)

private theorem color_iff (actions : List Action) (count : Nat) (event : SpacetimeSite) :
    colorAt actions count event = true ↔ Action.update event ∈ actions.take count := by
  unfold colorAt
  rw [← List.map_take,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨a,listed,eq⟩
    cases a with
    | update e =>
      have same : e = event := Option.some.inj eq
      simpa only [same] using listed
    | pin site value => contradiction
  · intro listed
    exact ⟨.update event,listed,rfl⟩

private theorem active_listed (span h time : Nat) (wide : 0 < span) (tall : 0 < h)
    (actions : List Action) (perm : actions.Perm (CausalStrip.raw (pins span h time)))
    (e : SpacetimeSite) (active : Active span h time e) : Action.update e ∈ actions :=
  perm.mem_iff.mpr ((action_good _ _ _ wide tall _).mpr active)

private theorem shared_read (r : Rule) (actions : List Action) (count : Nat) (a b p : SpacetimeSite)
    (listedA : Action.update a ∈ actions) (listedB : Action.update b ∈ actions)
    (different : colorAt actions count a ≠ colorAt actions count b)
    (readA : p ∈ updateSupport a) (readB : p ∈ updateSupport b) :
    p ∈ ColumnSweep.suffixBoundary (Action.clause r) (actions.take count) (actions.drop count) [] := by
  have inTail (e : SpacetimeSite) (listed : Action.update e ∈ actions) (no : colorAt actions count e = false) :
      Action.update e ∈ actions.drop count := by
    rw [← List.take_append_drop count actions,List.mem_append] at listed
    exact listed.resolve_left (fun x => by rw [(color_iff ..).mpr x] at no; contradiction)
  apply (ColumnSweep.closedCut_iff ..).mpr
  cases ca : colorAt actions count a <;> cases cb : colorAt actions count b
  · exact (different (ca.trans cb.symm)).elim
  · exact ⟨(ColumnSweep.mem_scope ..).mpr ⟨.update b,(color_iff ..).mp cb,readB⟩,
      (ColumnSweep.mem_scope ..).mpr ⟨.update a,inTail a listedA ca,readA⟩⟩
  · exact ⟨(ColumnSweep.mem_scope ..).mpr ⟨.update a,(color_iff ..).mp ca,readA⟩,
      (ColumnSweep.mem_scope ..).mpr ⟨.update b,inTail b listedB cb,readB⟩⟩
  · exact (different (ca.trans cb.symm)).elim

private def rows (h time layers : Nat) : Nat := h+2*(time-layers)
private abbrev Track (h time layers : Nat) := Fin layers × Fin (rows h time layers)

private def boxSite {span h time layers : Nat} (x : Fin span) (track : Track h time layers) : SpacetimeSite :=
  (track.1.val,((x.val : Int),(track.2.val : Int)-((time-layers : Nat) : Int)))

private theorem box_active {span h time layers : Nat} (fits : layers ≤ time) (x : Fin span)
    (track : Track h time layers) : Active span h time (boxSite x track) := by
  have column := x.isLt
  have age := track.1.isLt
  have row := track.2.isLt
  simp only [Active,boxSite,rows,Prod.fst,Prod.snd] at *
  omega

private def pairList (a b : Nat) : List (Fin a × Fin b) :=
  (List.finRange a).flatMap fun x => (List.finRange b).map fun y => (x,y)

private theorem pair_list_length (a b : Nat) : (pairList a b).length = a*b := by
  simp only [pairList,List.length_flatMap,List.length_map,List.length_finRange,
    List.map_const',List.sum_replicate_nat]

private theorem pair_list_distinct (a b : Nat) : (pairList a b).Nodup := by
  apply flatten_distinct
  · intro x _
    apply List.pairwise_map.mpr
    exact (finRange_distinct b).imp fun different same => different (congrArg Prod.snd same)
  · apply (finRange_distinct a).imp
    intro x y different p inX inY
    obtain ⟨_,_,eqX⟩ := List.mem_map.mp inX
    obtain ⟨_,_,eqY⟩ := List.mem_map.mp inY
    exact different ((congrArg Prod.fst eqX).trans (congrArg Prod.fst eqY).symm)

private theorem count_witnesses {ι α : Type} [DecidableEq α] (ids : List ι) (unique : ids.Nodup) (boundary : List α)
    (place : ι → α) (belongs : ∀ i ∈ ids, place i ∈ boundary)
    (injective : ∀ i j, place i = place j → i = j) : ids.length ≤ boundary.length := by
  have noRepeat : (ids.map place).Nodup := by
    apply List.pairwise_map.mpr
    exact unique.imp (fun different same => different (injective _ _ same))
  have bound := nodup_length_of_subset _ _ noRepeat (fun p member => by
    obtain ⟨i,listed,rfl⟩ := List.mem_map.mp member
    exact belongs i listed)
  rwa [List.length_map] at bound

private theorem across_columns (r : Rule) (span h time layers : Nat) (wide : 0 < span) (tall : 0 < h)
    (fits : layers ≤ time) (actions : List Action) (perm : actions.Perm (CausalStrip.raw (pins span h time)))
    (count : Nat) (track : Track h time layers) (a b : Fin span)
    (different : colorAt actions count (boxSite a track) ≠ colorAt actions count (boxSite b track)) :
    ∃ p ∈ ColumnSweep.suffixBoundary (Action.clause r) (actions.take count) (actions.drop count) [],
      p.1 = track.1.val ∧ p.2.2 = (track.2.val : Int)-((time-layers : Nat) : Int) := by
  obtain ⟨i,next,changes⟩ := fin_line_change (fun x => colorAt actions count (boxSite x track)) a b different
  let left : Fin span := ⟨i,by omega⟩
  let right : Fin span := ⟨i+1,next⟩
  let u := boxSite left track
  let v := boxSite right track
  refine ⟨v,shared_read r actions count u v v
    (active_listed _ _ _ wide tall actions perm u (box_active fits left track))
    (active_listed _ _ _ wide tall actions perm v (box_active fits right track)) changes ?_ ?_,rfl,rfl⟩
  · apply (update_reads_iff u v).mpr
    right
    refine ⟨rfl,?_⟩
    simp only [u,v,boxSite,left,right,Prod.fst,Prod.snd,Fin.val_mk]
    omega
  · exact (update_reads_iff v v).mpr (Or.inr ⟨rfl,by omega⟩)

private theorem inside_column (r : Rule) (span h time layers : Nat) (wide : 0 < span) (tall : 0 < h)
    (fits : layers ≤ time) (actions : List Action) (perm : actions.Perm (CausalStrip.raw (pins span h time)))
    (count : Nat) (x : Fin span) (a b : Track h time layers)
    (different : colorAt actions count (boxSite x a) ≠ colorAt actions count (boxSite x b)) :
    ∃ p ∈ ColumnSweep.suffixBoundary (Action.clause r) (actions.take count) (actions.drop count) [],
      p.2.1 = (x.val : Int) := by
  let color (tr : Track h time layers) := colorAt actions count (boxSite x tr)
  let bend : Track h time layers := (a.1,b.2)
  by_cases alongRow : color a = color bend
  · have differentAge : color bend ≠ color b := fun same => different (alongRow.trans same)
    obtain ⟨k,next,changes⟩ := fin_line_change (fun t => color (t,b.2)) a.1 b.1 differentAge
    let old : Track h time layers := (⟨k,by omega⟩,b.2)
    let new : Track h time layers := (⟨k+1,next⟩,b.2)
    let u := boxSite x old
    let v := boxSite x new
    refine ⟨v,shared_read r actions count u v v
      (active_listed _ _ _ wide tall actions perm u (box_active fits x old))
      (active_listed _ _ _ wide tall actions perm v (box_active fits x new)) changes ?_ ?_,rfl⟩
    · exact (update_reads_iff u v).mpr (Or.inl rfl)
    · exact (update_reads_iff v v).mpr (Or.inr ⟨rfl,by omega⟩)
  · obtain ⟨k,next,changes⟩ := fin_line_change (fun y => color (a.1,y)) a.2 b.2 alongRow
    let below : Track h time layers := (a.1,⟨k,by omega⟩)
    let upto : Track h time layers := (a.1,⟨k+1,next⟩)
    let u := boxSite x below
    let v := boxSite x upto
    refine ⟨v,shared_read r actions count u v v
      (active_listed _ _ _ wide tall actions perm u (box_active fits x below))
      (active_listed _ _ _ wide tall actions perm v (box_active fits x upto)) changes ?_ ?_,rfl⟩
    · apply (update_reads_iff u v).mpr
      right
      refine ⟨rfl,?_⟩
      simp only [u,v,boxSite,below,upto,Prod.fst,Prod.snd,Fin.val_mk]
      omega
    · exact (update_reads_iff v v).mpr (Or.inr ⟨rfl,by omega⟩)

/-- Every ordering of the real local checks has a cut carrying at least
    the smaller of the strip length minus one and a contained spacetime section. -/
theorem arbitrary_order_lower (r : Rule) (span h time layers : Nat)
    (wide : 0 < span) (tall : 0 < h) (positive : 0 < layers) (fits : layers ≤ time)
    (actions : List Action) (perm : actions.Perm (CausalStrip.raw (pins span h time))) :
    ∃ count : Nat,
      min (span-1) (layers*(h+2*(time-layers))) ≤
        (ColumnSweep.suffixBoundary (Action.clause r) (actions.take count) (actions.drop count) []).length := by
  classical
  let initial : Track h time layers := (⟨0,positive⟩,⟨0,by unfold rows; omega⟩)
  let site (x : Fin span) (tr : Track h time layers) : Option SpacetimeSite := some (boxSite x tr)
  have covered (x : Fin span) (tr : Track h time layers) : site x tr ∈ actions.map updateLabel := by
    exact List.mem_map.mpr ⟨.update (boxSite x tr),
      active_listed _ _ _ wide tall actions perm _ (box_active fits x tr),rfl⟩
  have separate {x y a b} (same : site x a = site y b) : x = y := by
    have column := congrArg (fun p : SpacetimeSite => p.2.1) (Option.some.inj same)
    apply Fin.ext
    change (x.val : Int) = (y.val : Int) at column
    omega
  obtain ⟨count,x,allOfX,onlyX⟩ := first_full _ site ⟨0,wide⟩ initial separate covered
  let here := ColumnSweep.suffixBoundary (Action.clause r) (actions.take count) (actions.drop count) []
  let color (x : Fin span) (s : Track h time layers) := colorAt actions count (boxSite x s)
  have colorTrue (x : Fin span) (tr : Track h time layers) :
      color x tr = true ↔ site x tr ∈ (actions.map updateLabel).take count :=
    List.contains_iff_mem
  have allEarly (tr : Track h time layers) : color x tr = true := (colorTrue x tr).mpr (allOfX tr)
  refine ⟨count,?_⟩
  by_cases unfinished : ∃ y : Fin span, ∀ tr, color y tr = false
  · obtain ⟨y,allLate⟩ := unfinished
    have witnesses (tr : Track h time layers) : ∃ p ∈ here,
        p.1 = tr.1.val ∧ p.2.2 = (tr.2.val : Int)-((time-layers : Nat) : Int) := by
      apply across_columns r span h time layers wide tall fits actions perm count tr x y
      change color x tr ≠ color y tr
      rw [allEarly tr,allLate tr]
      decide
    let pick (tr : Track h time layers) := Classical.choose (witnesses tr)
    have injective (a b : Track h time layers) (same : pick a = pick b) : a = b := by
      have x := (Classical.choose_spec (witnesses a)).2
      have y := (Classical.choose_spec (witnesses b)).2
      change (pick a).1 = a.1.val ∧ (pick a).2.2 = _ at x
      change (pick b).1 = b.1.val ∧ (pick b).2.2 = _ at y
      rw [same] at x
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have bound := count_witnesses (pairList layers (rows h time layers))
      (pair_list_distinct _ _) here pick (fun tr _ => (Classical.choose_spec (witnesses tr)).1) injective
    rw [pair_list_length] at bound
    exact Nat.le_trans (Nat.min_le_right ..) bound
  · let ids := (List.finRange span).erase x
    have mixed (y : Fin span) (notX : y ≠ x) : ∃ p ∈ here, p.2.1 = (y.val : Int) := by
      have hasEarly : ∃ tr : Track h time layers, color y tr = true := by
        apply Classical.byContradiction
        intro none
        apply unfinished
        refine ⟨y,fun tr => ?_⟩
        cases v : color y tr
        · rfl
        · exact (none ⟨tr,v⟩).elim
      have hasLate : ∃ tr : Track h time layers, color y tr = false := by
        apply Classical.byContradiction
        intro none
        apply onlyX y notX
        intro tr
        apply (colorTrue y tr).mp
        cases v : color y tr
        · exact (none ⟨tr,v⟩).elim
        · rfl
      obtain ⟨a,early⟩ := hasEarly
      obtain ⟨b,late⟩ := hasLate
      apply inside_column r span h time layers wide tall fits actions perm count y a b
      change color y a ≠ color y b
      rw [early,late]
      decide
    let pick (y : Fin span) := if different : y ≠ x then Classical.choose (mixed y different) else (0,(0,0))
    have tags (y : Fin span) (different : y ≠ x) : pick y ∈ here ∧ (pick y).2.1 = (y.val : Int) := by
      simp only [pick,dif_pos different]
      exact Classical.choose_spec (mixed y different)
    have distinct : ids.Nodup := (finRange_distinct _).sublist List.erase_sublist
    have notX (y : Fin span) (listed : y ∈ ids) : y ≠ x :=
      fun eq => (finRange_distinct span).not_mem_erase (eq ▸ listed)
    have bound := nodup_length_of_subset (ids.map pick) here
      (by
        apply List.pairwise_map.mpr
        apply List.pairwise_iff_getElem.mpr
        intro i j hi hj order same
        have left := (tags _ (notX _ (List.getElem_mem hi))).2
        have right := (tags _ (notX _ (List.getElem_mem hj))).2
        rw [same] at left
        exact (List.pairwise_iff_getElem.mp distinct i j hi hj order) (Fin.ext (by omega)))
      (fun p listed => by
        obtain ⟨y,chosen,rfl⟩ := List.mem_map.mp listed
        exact (tags y (notX y chosen)).1)
    rw [List.length_map,show ids.length = span-1 by
      dsimp [ids]
      rw [List.length_erase_of_mem (mem_finRange x),List.length_finRange]] at bound
    exact Nat.le_trans (Nat.min_le_left ..) bound

theorem wide_even_horizon_lower (r : Rule) (span h k : Nat) (tall : 0 < h) (positive : 0 < k)
    (wide : k*(h+2*k)+1 ≤ span) (actions : List Action)
    (perm : actions.Perm (CausalStrip.raw (pins span h (2*k)))) :
    ∃ count : Nat, k*(h+2*k) ≤
      (ColumnSweep.suffixBoundary (Action.clause r) (actions.take count) (actions.drop count) []).length := by
  obtain ⟨count,carries⟩ := arbitrary_order_lower r span h (2*k) k
    (by omega) tall positive (by omega) actions perm
  rw [show 2*k-k = k by omega,Nat.min_eq_right (by omega)] at carries
  exact ⟨count,carries⟩

private theorem compare_width (h time : Nat) (tall : 0 < h) (next : 0 < time)
    (large : ¬ (h = 1 ∧ time = 1)) :
    widthBound h time ≤ 6*(((time+1)/2)*(h+2*(time-(time+1)/2))) := by
  let layers := (time+1)/2
  have nonzero : 0 < layers := by dsimp [layers]; omega
  have evenOrOdd : time = 2*layers ∨ time+1 = 2*layers := by dsimp [layers]; omega
  have ordinary : widthBound h time ≤ 2*((time+1)*(h+time)) := by
    rw [widthBound,if_neg large]
    have positive : 0 < 2*((time+1)*(h+time)) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
    omega
  apply Nat.le_trans ordinary
  change 2*((time+1)*(h+time)) ≤ 6*(layers*(h+2*(time-layers)))
  rcases evenOrOdd with even | odd
  · have layersEq : h+2*(time-layers) = h+time := by omega
    rw [layersEq,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · have rowsPos : 2 ≤ h+2*(time-layers) := by omega
    have cap : 4*(h+time) ≤ 6*(h+2*(time-layers)) := by omega
    rw [odd]
    calc
      2*((2*layers)*(h+time)) = layers*(4*(h+time)) := by
        rw [← Nat.mul_assoc 2 (2*layers),← Nat.mul_assoc 2 2,show (2:Nat)*2 = 4 by decide,Nat.mul_assoc]
        exact Nat.mul_left_comm _ _ _
      _ ≤ layers*(6*(h+2*(time-layers))) := Nat.mul_le_mul_left _ cap
      _ = 6*(layers*(h+2*(time-layers))) := Nat.mul_left_comm _ _ _

/-- On sufficiently wide rectangles, the proven lexicographic width is
    within a factor six of the width of any order. -/
theorem wide_order_approximation (r : Rule) (span h time : Nat) (tall : 0 < h) (next : 0 < time)
    (wide : ((time+1)/2)*(h+2*(time-(time+1)/2))+1 ≤ span) (large : ¬ (h = 1 ∧ time = 1))
    (actions : List Action) (perm : actions.Perm (CausalStrip.raw (pins span h time))) :
    ∃ count : Nat, widthBound h time ≤ 6*
      (ColumnSweep.suffixBoundary (Action.clause r) (actions.take count) (actions.drop count) []).length := by
  let layers := (time+1)/2
  have adequate : layers*(h+2*(time-layers))+1 ≤ span := wide
  obtain ⟨count,found⟩ := arbitrary_order_lower r span h time layers (by omega) tall
    (by dsimp [layers]; omega) (by dsimp [layers]; omega) actions perm
  rw [Nat.min_eq_right (by omega)] at found
  exact ⟨count,Nat.le_trans (compare_width h time tall next large) (Nat.mul_le_mul_left _ found)⟩

end CVLab.RectangularCausalCut
