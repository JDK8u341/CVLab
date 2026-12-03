import CVLab.ThresholdGroupFamily

namespace CVLab.ThresholdSeamClosure.GroupBudget.JointGap

open EndpointSignatures
open IndependentGliderQueries (Thresholds)
open IndependentChainConditionalBudget (Port Layout)
open ConditionalBracket (Bracket)
open Projection (Range)
open MarkerInterface (Name)

variable {m : Nat} {widths : Fin m → Nat}

def Common (seams : List (Seam widths)) (rows : List (Group widths)) : Prop :=
  ∃ t : Thresholds widths, Legal seams t ∧ ∀ a ∈ rows, a.piece.Has (t a.lane).val

def widest (a : Group widths) : Bracket a.piece := a.place.gapAt a.widest

private theorem distinct_lanes (rows : List (Group widths)) (apart : rows.Pairwise Group.Separate)
    (t : Thresholds widths) (inside : ∀ a ∈ rows, a.piece.Has (t a.lane).val) :
    rows.Pairwise (fun a b => a.lane ≠ b.lane) := by
  apply apart.imp_of_mem
  intro a b usedA usedB separate same
  have pointA := inside a usedA
  have pointB := inside b usedB
  rw [same] at pointA
  rcases separate with other | before | after
  · exact other same
  · unfold Range.Has at pointA pointB
    omega
  · unfold Range.Has at pointA pointB
    omega

private theorem in_piece (a : Group widths) {x : Nat}
    (fits : (widest a).left < x ∧ x ≤ (widest a).right) : a.piece.Has x := by
  have lo := (widest a).atLeft.1
  have hi := (widest a).atRight.2
  exact ⟨by omega,by omega⟩

private theorem move_to_widest (seams : List (Seam widths)) (rows : List (Group widths))
    (valid : admitted seams rows) (distinct : rows.Pairwise (fun a b => a.lane ≠ b.lane))
    (t : Thresholds widths) (legal : Legal seams t) (inside : ∀ a ∈ rows, a.piece.Has (t a.lane).val) :
    ∃ u : Thresholds widths, Legal seams u ∧
      (∀ a ∈ rows, (widest a).left < (u a.lane).val ∧ (u a.lane).val ≤ (widest a).right) ∧
      ∀ i, (∀ a ∈ rows, i ≠ a.lane) → u i = t i := by
  induction rows generalizing t with
  | nil => exact ⟨t,legal,by simp,fun _ _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp distinct
    let x := (widest a).left+1
    have xFits : (widest a).left < x ∧ x ≤ (widest a).right :=
      ⟨Nat.lt_succ_self _,(widest a).ordered⟩
    have xIn := in_piece a xFits
    let next : Fin (widths a.lane+1) := ⟨x,Nat.lt_of_lt_of_le xIn.2 a.cap⟩
    obtain ⟨u,ok,placed,held⟩ := ih (fun b used => valid b (List.mem_cons_of_mem _ used)) tail t legal
      (fun b used => inside b (List.mem_cons_of_mem _ used))
    have previous : a.piece.Has (u a.lane).val := by
      rw [held a.lane first]
      exact inside a List.mem_cons_self
    let v := setThreshold u a.lane next
    refine ⟨v,(moveWithin seams [] a.lane (supported_piece seams [] (valid a List.mem_cons_self))
      u next previous xIn ok).1,?_,?_⟩
    · intro b used
      rcases List.mem_cons.mp used with rfl | later
      · simpa only [v,set_at] using xFits
      · simpa only [v,set_other _ _ _ _ (Ne.symm (first b later))] using placed b later
    · intro i avoids
      exact (set_other u a.lane i next (avoids a List.mem_cons_self)).trans
        (held i (fun b used => avoids b (List.mem_cons_of_mem _ used)))

private theorem same_row (rows : List (Group widths))
    (distinct : rows.Pairwise (fun a b => a.lane ≠ b.lane))
    {a b : Group widths} (ha : a ∈ rows) (hb : b ∈ rows) (same : a.lane = b.lane) : a = b := by
  induction rows with
  | nil => contradiction
  | cons c rest ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp distinct
    rcases List.mem_cons.mp ha with rfl | here <;> rcases List.mem_cons.mp hb with rfl | there
    · rfl
    · exact False.elim (head b there same)
    · exact False.elim (head a here same.symm)
    · exact ih tail here there

private def names (a : Group widths) : List (Name m) :=
  (List.range (widest a).gap).map (fun k => (a.lane,(widest a).left+1+k))

private theorem names_exact (a : Group widths) (p : Name m) :
    p ∈ names a ↔ p.1 = a.lane ∧ (widest a).left < p.2 ∧ p.2 < (widest a).right := by
  obtain ⟨i,x⟩ := p
  simp only [names,List.mem_map,List.mem_range,Prod.mk.injEq]
  unfold Bracket.gap
  constructor
  · rintro ⟨k,h,rfl,rfl⟩
    exact ⟨rfl,by omega,by omega⟩
  · rintro ⟨rfl,lo,hi⟩
    exact ⟨x-((widest a).left+1),by omega,rfl,by omega⟩

private theorem names_distinct (rows : List (Group widths))
    (distinct : rows.Pairwise (fun a b => a.lane ≠ b.lane)) :
    (rows.flatMap names).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,distinct.imp ?_⟩
  · intro a _
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp (fun different equal => different (by
      have h := congrArg Prod.snd equal
      dsimp only at h
      omega))
  · intro a b different p inA q inB same
    subst q
    exact different (((names_exact a p).mp inA).1.symm.trans ((names_exact b p).mp inB).1)

private theorem width_forces_gap (seams : List (Seam widths)) (layout : Layout widths)
    (rows : List (Group widths)) (outer : List (Port widths))
    (valid : admitted seams rows) (outside : separatedFrom rows outer)
    (distinct : rows.Pairwise (fun a b => a.lane ≠ b.lane)) (t : Thresholds widths)
    (legal : Legal seams t) (placed : ∀ a ∈ rows,
      (widest a).left < (t a.lane).val ∧ (t a.lane).val ≤ (widest a).right) :
    (rows.flatMap names).length ≤ width seams (rows.flatMap Group.markers ++ outer) := by
  let reads := rows.flatMap Group.markers ++ outer
  obtain ⟨key,small,determines⟩ := (width_le_iff_keys seams layout reads _).mp (Nat.le_refl _) t legal
  suffices includes : ∀ p ∈ rows.flatMap names, p ∈ key.map portName by
    have size := nodup_length_of_subset (rows.flatMap names) (key.map portName) (names_distinct rows distinct) includes
    exact Nat.le_trans (by simpa only [List.length_map] using size) small
  intro p used
  obtain ⟨a,ha,found⟩ := List.mem_flatMap.mp used
  obtain ⟨lane,lo,hi⟩ := (names_exact a p).mp found
  let mid := p.2
  have below : (widest a).left < mid ∧ mid ≤ (widest a).right := ⟨lo,Nat.le_of_lt hi⟩
  have above : (widest a).left < mid+1 ∧ mid+1 ≤ (widest a).right :=
    ⟨Nat.lt_trans lo (Nat.lt_succ_self _),hi⟩
  let next (x : Nat) (inside : a.piece.Has x) : Fin (widths a.lane+1) :=
    ⟨x,Nat.lt_of_lt_of_le inside.2 a.cap⟩
  let u := setThreshold t a.lane (next mid (in_piece a below))
  let v := setThreshold t a.lane (next (mid+1) (in_piece a above))
  have legalAt (x : Nat) (inside : a.piece.Has x) : Legal seams (setThreshold t a.lane (next x inside)) :=
    (moveWithin seams [] a.lane (supported_piece seams [] (valid a ha)) t (next x inside)
      (in_piece a (placed a ha)) inside legal).1
  have readSide (q : Port widths) (hq : q ∈ reads) (own : q.1 = a.lane) :
      q.2.val ≤ (widest a).left ∨ (widest a).right ≤ q.2.val := by
    rcases List.mem_append.mp hq with listed | extra
    · obtain ⟨b,hb,fromB⟩ := List.mem_flatMap.mp listed
      obtain ⟨j,_,atJ⟩ := List.mem_map.mp fromB
      have qLane : q.1 = b.lane := (congrArg Sigma.fst atJ).symm
      have same := same_row rows distinct hb ha (qLane.symm.trans own)
      subst b
      have pos : q.2.val = a.place.coord j.val :=
        (congrArg (fun p : Port widths => p.2.val) atJ).symm
      rw [pos]
      by_cases earlier : j.val ≤ a.widest.val
      · exact .inl (ManySpacing.adjacent_mono _ _ a.place.adjacent _ _ earlier (Nat.le_of_lt a.widest.isLt))
      · exact .inr (ManySpacing.adjacent_mono _ _ a.place.adjacent _ _ (Nat.lt_of_not_ge earlier)
          (Nat.le_of_lt_succ j.isLt))
    · have far := outside a ha q extra own
      have left := (widest a).atLeft.1
      have right := (widest a).atRight.2
      change ¬ (a.piece.lo ≤ q.2.val ∧ q.2.val+1 < a.piece.hi) at far
      omega
  have equalFirst (x : Nat) (atGap : (widest a).left < x ∧ x ≤ (widest a).right) :
      Fiber.Matches (readPorts reads t) (setThreshold t a.lane (next x (in_piece a atGap))) := by
    apply (readPorts_matches ..).mpr
    apply List.map_congr_left
    intro q hq
    refine Prod.ext rfl ?_
    change MarkerInterface.bit (setThreshold t a.lane (next x (in_piece a atGap))) (portName q) = MarkerInterface.bit t (portName q)
    by_cases own : q.1 = a.lane
    · have side := readSide q hq own
      have original := placed a ha
      apply Bool.eq_iff_iff.mpr
      have atQ (f : Thresholds widths) : (f q.1).val = (f a.lane).val :=
        congrArg (fun i => (f i).val) own
      simp only [MarkerInterface.bit,portName,decide_eq_true_eq,atQ,set_at]
      change x ≤ q.2.val ↔ (t a.lane).val ≤ q.2.val
      omega
    · simp only [MarkerInterface.bit,portName,set_other _ _ _ _ own]
  apply Classical.byContradiction
  intro absent
  have agree : readPorts key u = readPorts key v := by
    apply List.map_congr_left
    intro q hq
    refine Prod.ext rfl ?_
    change MarkerInterface.bit u (portName q) = MarkerInterface.bit v (portName q)
    by_cases own : q.1 = a.lane
    · have neq : q.2.val ≠ mid := fun eq => absent (List.mem_map.mpr ⟨q,hq,Prod.ext (own.trans lane.symm) eq⟩)
      apply Bool.eq_iff_iff.mpr
      have atQ (f : Thresholds widths) : (f q.1).val = (f a.lane).val :=
        congrArg (fun i => (f i).val) own
      simp only [u,v,MarkerInterface.bit,portName,decide_eq_true_eq,atQ,set_at]
      change mid ≤ q.2.val ↔ mid+1 ≤ q.2.val
      omega
    · simp only [u,v,MarkerInterface.bit,portName,set_other _ _ _ _ own]
  have impossible := congrArg (fun w : Thresholds widths => (w a.lane).val)
    (determines u v (legalAt mid (in_piece a below)) (legalAt (mid+1) (in_piece a above))
      (equalFirst _ below) (equalFirst _ above) agree)
  simp only [u,v,set_at] at impossible
  change mid = mid+1 at impossible
  omega

/-- A single legal seed in the selected pieces makes every widest gap contribute to one fiber. -/
theorem lower (seams : List (Seam widths)) (layout : Layout widths) (rows : List (Group widths))
    (outer : List (Port widths)) (valid : admitted seams rows) (apart : rows.Pairwise Group.Separate)
    (outside : separatedFrom rows outer) (common : Common seams rows) :
    (rows.map (fun a => (widest a).gap)).sum ≤ compressedWidth seams rows outer := by
  obtain ⟨t,legal,inside⟩ := common
  have distinct := distinct_lanes rows apart t inside
  obtain ⟨u,ok,placed,_⟩ := move_to_widest seams rows valid distinct t legal inside
  rw [compressedWidth_exact seams layout _ _ valid apart outside]
  have count : (rows.flatMap names).length = (rows.map (fun a => (widest a).gap)).sum := by
    induction rows with
    | nil => rfl
    | cons a rest ih => simp [names,List.length_flatMap]
  rw [← count]
  exact width_forces_gap seams layout rows outer valid outside distinct u ok placed

end CVLab.ThresholdSeamClosure.GroupBudget.JointGap
