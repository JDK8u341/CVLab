import CVLab.CausalBoxLower
import CVLab.CausalSubtreeCut
import CVLab.GridSeparator

namespace CVLab.RectangularCausalCut

open CausalSeparator (Branch)

private def boxHeight (h time layers : Nat) : Nat := h+2*(time-layers)
private abbrev Box (span h time layers : Nat) := GridSeparator.Point span (boxHeight h time layers) layers

private def eventInBox {span h time layers : Nat} (p : Box span h time layers) : SpacetimeSite :=
  (p.2.2.val,((p.1.val : Int),(p.2.1.val : Int)-((time-layers : Nat) : Int)))

private theorem event_injective {span h time layers : Nat} (p q : Box span h time layers)
    (same : eventInBox p = eventInBox q) : p = q := by
  have time := congrArg Prod.fst same
  have col := congrArg (fun p => p.2.1) same
  have row := congrArg (fun p => p.2.2) same
  simp only [eventInBox,Prod.fst,Prod.snd] at time col row
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext time))

private theorem event_active {span h time layers : Nat} (fits : layers ≤ time)
    (p : Box span h time layers) : Active span h time (eventInBox p) := by
  have cols := p.1.isLt
  have rows := p.2.1.isLt
  have ages := p.2.2.isLt
  simp only [Active,eventInBox,Prod.fst,Prod.snd,boxHeight] at *
  omega

private def cutColor {span h time layers : Nat} (target : CausalSeparator) (p : Box span h time layers) : Bool :=
  target.checks.contains (eventInBox p)

private theorem shared_if_split (r : Rule) {root target : CausalSeparator} (path : Branch root target)
    (initial : List SpacetimeSite) (a b p : SpacetimeSite)
    (inA : a ∈ root.checks) (inB : b ∈ root.checks)
    (separate : target.checks.contains a ≠ target.checks.contains b)
    (useA : p ∈ updateSupport a) (useB : p ∈ updateSupport b) :
    p ∈ path.ports r initial := by
  have elsewhere (e : SpacetimeSite) (present : e ∈ root.checks) (notThere : target.checks.contains e = false) :
      e ∈ path.complement := by
    have parted := List.mem_append.mp (path.partition.mem_iff.mpr present)
    exact parted.resolve_left (fun known => by rw [List.contains_iff_mem.mpr known] at notThere; contradiction)
  cases aEarly : target.checks.contains a <;> cases bEarly : target.checks.contains b
  · exact (separate (aEarly.trans bEarly.symm)).elim
  · exact path.keep_shared r initial a p
      (Branch.scope_of_check target r b p (List.contains_iff_mem.mp bEarly) useB) (elsewhere a inA aEarly) useA
  · exact path.keep_shared r initial b p
      (Branch.scope_of_check target r a p (List.contains_iff_mem.mp aEarly) useA) (elsewhere b inB bEarly) useB
  · exact (separate (aEarly.trans bEarly.symm)).elim

private theorem self_read (p : SpacetimeSite) : p ∈ updateSupport p :=
  (update_reads_iff p p).mpr (Or.inr ⟨rfl,by omega⟩)

private theorem tagged_bound {α β : Type} (lanes : List α) (nodup : lanes.Nodup)
    (ports : List SpacetimeSite) (siteTag : SpacetimeSite → β) (lineTag : α → β)
    (separate : ∀ a b, lineTag a = lineTag b → a = b)
    (found : ∀ q ∈ lanes, ∃ p ∈ ports, siteTag p = lineTag q) : lanes.length ≤ ports.length := by
  classical
  let pick (q : α) := if listed : q ∈ lanes then Classical.choose (found q listed) else (0,(0,0))
  have good (q : α) (listed : q ∈ lanes) : pick q ∈ ports ∧ siteTag (pick q) = lineTag q := by
    simp only [pick,dif_pos listed]
    exact Classical.choose_spec (found q listed)
  have distinct : (lanes.map pick).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj before same
    have atI := (good _ (List.getElem_mem hi)).2
    have atJ := (good _ (List.getElem_mem hj)).2
    rw [same] at atI
    exact (List.pairwise_iff_getElem.mp nodup i j hi hj before) (separate _ _ (atI.symm.trans atJ))
  have bound := nodup_length_of_subset _ _ distinct (fun p listed => by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp listed
    exact (good q hq).1)
  rwa [List.length_map] at bound

private theorem width_lines (r : Rule) {root target : CausalSeparator} (path : Branch root target)
    (initial : List SpacetimeSite) (span h time layers : Nat)
    (covered : ∀ p : Box span h time layers, eventInBox p ∈ root.checks) :
    let color : Box span h time layers → Bool := cutColor target
    let width := (path.ports r initial).length
    (GridSeparator.xLines color).length ≤ width ∧ (GridSeparator.yLines color).length ≤ width ∧
      (GridSeparator.zLines color).length ≤ width := by
  let color : Box span h time layers → Bool := cutColor target
  let ports := path.ports r initial
  let halo : Int := ((time-layers : Nat) : Int)
  have shared (a b : Box span h time layers) (p : SpacetimeSite) (different : color a ≠ color b)
      (useA : p ∈ updateSupport (eventInBox a)) (useB : p ∈ updateSupport (eventInBox b)) : p ∈ ports :=
    shared_if_split r path initial _ _ _ (covered a) (covered b) different useA useB
  change (GridSeparator.xLines color).length ≤ ports.length ∧
    (GridSeparator.yLines color).length ≤ ports.length ∧ (GridSeparator.zLines color).length ≤ ports.length
  refine ⟨?_,?_,?_⟩
  · apply tagged_bound (GridSeparator.xLines color) (GridSeparator.xLines_distinct color) ports
      (fun p => (p.2.2,p.1)) (fun (y,t) => ((y.val : Int)-halo,t.val))
    · intro a b eq
      have row := congrArg Prod.fst eq
      have age := congrArg Prod.snd eq
      exact Prod.ext (Fin.ext (by simp only at row; omega)) (Fin.ext age)
    · intro q lane
      obtain ⟨a,b,different⟩ := (GridSeparator.xLines_iff color q).mp lane
      obtain ⟨i,next,edge⟩ := fin_line_change (fun x => color (x,q.1,q.2)) a b different
      let left : Box span h time layers := (⟨i,by omega⟩,q.1,q.2)
      let right : Box span h time layers := (⟨i+1,next⟩,q.1,q.2)
      let p := eventInBox right
      refine ⟨p,shared left right p edge ?_ (self_read p),rfl⟩
      apply (update_reads_iff ..).mpr
      refine Or.inr ⟨rfl,?_⟩
      simp only [eventInBox,left,right,Prod.fst,Prod.snd,Fin.val_mk,p]
      omega
  · apply tagged_bound (GridSeparator.yLines color) (GridSeparator.yLines_distinct color) ports
      (fun p => (p.2.1,p.1)) (fun (x,t) => ((x.val : Int),t.val))
    · intro a b eq
      have col := congrArg Prod.fst eq
      have age := congrArg Prod.snd eq
      exact Prod.ext (Fin.ext (by simp only at col; omega)) (Fin.ext age)
    · intro q lane
      obtain ⟨a,b,different⟩ := (GridSeparator.yLines_iff color q).mp lane
      obtain ⟨i,next,edge⟩ := fin_line_change (fun y => color (q.1,y,q.2)) a b different
      let below : Box span h time layers := (q.1,⟨i,by omega⟩,q.2)
      let above : Box span h time layers := (q.1,⟨i+1,next⟩,q.2)
      let p := eventInBox above
      refine ⟨p,shared below above p edge ?_ (self_read p),rfl⟩
      apply (update_reads_iff ..).mpr
      refine Or.inr ⟨rfl,?_⟩
      simp only [eventInBox,below,above,Prod.fst,Prod.snd,Fin.val_mk,p]
      omega
  · apply tagged_bound (GridSeparator.zLines color) (GridSeparator.zLines_distinct color) ports
      (fun p => p.2) (fun (x,y) => ((x.val : Int),(y.val : Int)-halo))
    · intro a b eq
      have col := congrArg Prod.fst eq
      have row := congrArg Prod.snd eq
      exact Prod.ext (Fin.ext (by simp only at col; omega)) (Fin.ext (by simp only at row; omega))
    · intro q lane
      obtain ⟨a,b,different⟩ := (GridSeparator.zLines_iff color q).mp lane
      obtain ⟨i,next,edge⟩ := fin_line_change (fun t => color (q.1,q.2,t)) a b different
      let old : Box span h time layers := (q.1,q.2,⟨i,by omega⟩)
      let new : Box span h time layers := (q.1,q.2,⟨i+1,next⟩)
      let p := eventInBox new
      exact ⟨p,shared old new p edge ((update_reads_iff ..).mpr (Or.inl rfl)) (self_read p),rfl⟩

/-- Every binary causal decomposition of a dense terminal rectangle has
    a subtree whose physical interface obeys the three-dimensional box bound. -/
theorem rectangular_branch_lower (r : Rule) (span h time layers : Nat)
    (wide : 0 < span) (tall : 0 < h) (fits : layers ≤ time)
    (size : 2 ≤ span*((h+2*(time-layers))*layers))
    (root : CausalSeparator) (unique : root.checks.Nodup)
    (complete : ∀ p ∈ distinctPlanarChecks ((pins span h time).map Prod.fst), p ∈ root.checks)
    (initial : List SpacetimeSite) :
    ∃ target, ∃ path : Branch root target,
      span*((h+2*(time-layers))*layers) ≤
        9*(span+(h+2*(time-layers))+layers)*(path.ports r initial).length := by
  let rows := boxHeight h time layers
  let cells := GridSeparator.points span rows layers
  let marks := cells.map (eventInBox (h := h) (time := time))
  have markedDistinct : marks.Nodup := List.pairwise_map.mpr
    ((GridSeparator.points_distinct ..).imp fun different eq => different (event_injective _ _ eq))
  have available (p : Box span h time layers) : eventInBox p ∈ root.checks :=
    complete _ ((active_iff span h time wide tall _).mpr (event_active fits p))
  have covered (p : SpacetimeSite) (marked : p ∈ marks) : p ∈ root.checks := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp marked
    exact available q
  have total : marks.length = span*(rows*layers) := by
    simp only [marks,cells,List.length_map,GridSeparator.points_length]
  obtain ⟨target,⟨path⟩,balanceLo,balanceHi⟩ :=
    CausalSeparator.balanced_branch marks root markedDistinct unique covered (by rw [total]; exact size)
  let color : Box span h time layers → Bool := cutColor target
  have length : CausalSeparator.markedWeight marks target = (GridSeparator.inside color).length := by
    rw [CausalSeparator.markedWeight_eq _ _ markedDistinct (path.subchecks unique)]
    simp only [marks,cells,color,cutColor,GridSeparator.inside,List.filter_map,List.length_map,Function.comp_def]
    rfl
  rw [total,length] at balanceLo balanceHi
  obtain ⟨xBound,yBound,zBound⟩ := width_lines r path initial span h time layers available
  have opposite : span*(rows*layers) ≤ 3*(GridSeparator.outside color).length := by
    have together := GridSeparator.colors_length color
    change (GridSeparator.inside color).length+(GridSeparator.outside color).length = span*(rows*layers) at together
    omega
  have positive : 0 < span*(rows*layers) := by
    change 0 < span*((h+2*(time-layers))*layers)
    omega
  exact ⟨target,path,GridSeparator.balanced_lines_bound color _ positive balanceLo opposite xBound yBound zBound⟩

theorem rectangular_tree_width_lower (r : Rule) (span h time layers : Nat)
    (wide : 0 < span) (tall : 0 < h) (fits : layers ≤ time)
    (size : 2 ≤ span*((h+2*(time-layers))*layers))
    (root : CausalSeparator) (unique : root.checks.Nodup)
    (complete : ∀ p ∈ distinctPlanarChecks ((pins span h time).map Prod.fst), p ∈ root.checks)
    (initial : List SpacetimeSite) :
    span*((h+2*(time-layers))*layers) ≤
      9*(span+(h+2*(time-layers))+layers)*((root.compile r).width initial) := by
  obtain ⟨target,path,bound⟩ :=
    rectangular_branch_lower r span h time layers wide tall fits size root unique complete initial
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ (path.ports_le_width r initial))

theorem rectangular_tree_section_lower (r : Rule) (span h time layers : Nat)
    (wide : 0 < span) (tall : 0 < h) (fits : layers ≤ time)
    (size : 2 ≤ span*((h+2*(time-layers))*layers))
    (root : CausalSeparator) (unique : root.checks.Nodup)
    (complete : ∀ p ∈ distinctPlanarChecks ((pins span h time).map Prod.fst), p ∈ root.checks)
    (initial : List SpacetimeSite) :
    let rows := h+2*(time-layers)
    min (span*rows) (min (span*layers) (rows*layers)) ≤ 27*((root.compile r).width initial) :=
  GridSeparator.smallest_section_bound _ _ _ _ (by omega)
    (rectangular_tree_width_lower r span h time layers wide tall fits size root unique complete initial)

/-- Linear horizontal span in the horizon already forces a quadratic
    physical interface somewhere in any binary decomposition. -/
theorem rectangular_tree_quadratic (r : Rule) (span h k : Nat) (wide : k ≤ span)
    (tall : 0 < h) (positive : 0 < k)
    (root : CausalSeparator) (unique : root.checks.Nodup)
    (complete : ∀ p ∈ distinctPlanarChecks ((pins span h (2*k)).map Prod.fst), p ∈ root.checks)
    (initial : List SpacetimeSite) :
    k*k ≤ 27*((root.compile r).width initial) := by
  let rows := h+2*(2*k-k)
  have rowFirst : k ≤ rows := by dsimp [rows]; omega
  have enough : 2 ≤ span*(rows*k) := by
    have larger : 2 ≤ rows := by dsimp [rows]; omega
    have one : 1 ≤ k := positive
    have step := Nat.mul_le_mul (show 1 ≤ span by omega) (Nat.mul_le_mul larger one)
    simpa only [Nat.one_mul,Nat.mul_one] using step
  have bound := rectangular_tree_section_lower r span h (2*k) k
    (by omega) tall (by omega) enough root unique complete initial
  exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.mul_le_mul wide rowFirst,
    Nat.le_min.mpr ⟨Nat.mul_le_mul_right _ wide,Nat.mul_le_mul_right _ rowFirst⟩⟩) bound

end CVLab.RectangularCausalCut
