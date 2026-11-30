import CVLab.RectangularSweepWidth

namespace CVLab.RectangularCausalCut

open CausalStrip (Action)

private def singleCut (time : Nat) : SpacetimeSite :=
  if time = 1 then (0,(1,0)) else (time-2,(1,-1))

private def singleSections : Nat → List (Int × Int × Nat)
  | 0 => []
  | 1 => [(0,-1,3),(1,-1,3)]
  | 2 => [(0,-1,4),(1,-2,5),(2,-2,3)]
  | r+3 => [(1,-((r+3 : Nat) : Int),1+2*(r+3)),(2,-((r+3 : Nat) : Int),1+2*(r+3))]

private def singleLayer (time radius : Nat) : List SpacetimeSite :=
  (singleSections radius).flatMap fun part => sectionCells (time-radius) part.1 part.2.1 part.2.2

private def singleSites (time : Nat) : List SpacetimeSite :=
  if time = 1 then sectionCells 0 1 (-1) 3 ++ sectionCells 0 2 (-1) 3 ++ [(1,(1,0))]
  else (List.range (time+1)).flatMap (singleLayer time)

private theorem small_time (time radius : Nat) (p : SpacetimeSite) (seen : p ∈ singleLayer time radius) :
    p.1 = time-radius := by
  obtain ⟨part,_,inside⟩ := List.mem_flatMap.mp seen
  exact ((section_mem ..).mp inside).1

private theorem small_distinct (time radius : Nat) : (singleLayer time radius).Nodup := by
  have cols : (singleSections radius).Pairwise (fun a b => a.1 ≠ b.1) := by
    cases radius with
    | zero => simp [singleSections]
    | succ radius =>
      cases radius with
      | zero => simp [singleSections]
      | succ radius => cases radius <;> simp [singleSections]
  apply flatten_distinct
  · intro part _
    exact section_distinct _ _ _ _
  · apply cols.imp
    intro a b distinct p inA inB
    have u := ((section_mem ..).mp inA).2.1
    have v := ((section_mem ..).mp inB).2.1
    exact distinct (u.symm.trans v)

private theorem single_distinct (time : Nat) : (singleSites time).Nodup := by
  unfold singleSites
  split
  · decide +kernel
  · apply flatten_distinct
    · intro radius _
      exact small_distinct time radius
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt p inI inJ
      have boundI : i < time+1 := by simpa using hi
      have boundJ : j < time+1 := by simpa using hj
      have u := small_time _ _ _ inI
      have v := small_time _ _ _ inJ
      simp only [List.getElem_range] at u v
      omega

private def smallSize : Nat → Nat
  | 0 => 0
  | 1 => 6
  | 2 => 12
  | r+3 => 2*(1+2*(r+3))

private theorem small_length (time radius : Nat) : (singleLayer time radius).length = smallSize radius := by
  have length (r : Nat) :
      (singleLayer time (r+3)).length = 2*(1+2*(r+3)) := by
    simp only [singleLayer,singleSections,sectionCells,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,List.length_map,List.length_range]
    omega
  match radius with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | r+3 => exact length r

private theorem single_length (time : Nat) (next : 0 < time) :
    (singleSites time).length = widthBound 1 time := by
  by_cases one : time = 1
  · subst time
    decide +kernel
  have sum_append (xs ys : List Nat) : (xs++ys).sum = xs.sum+ys.sum := by
    induction xs with
    | nil => simp
    | cons a rest ih => simp [ih,Nat.add_assoc]
  have total : ∀ t : Nat, ((List.range (t+3)).map smallSize).sum = 2*((t+3)*(t+3)) := by
    intro t
    induction t with
    | zero => decide +kernel
    | succ t ih =>
      rw [List.range_succ,List.map_append,sum_append,ih]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,smallSize]
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
  have shift : time-2+3 = time+1 := by omega
  have result := total (time-2)
  rw [shift] at result
  simp only [singleSites,if_neg one,List.length_flatMap,small_length,widthBound,true_and]
  rw [result,show 1+time = time+1 by omega]
  have pos : 0 < (time+1)*(time+1) := Nat.mul_pos (by omega) (by omega)
  omega

private theorem make_read (span time t : Nat) (x a v y : Int)
    (valid : Active span 1 time (t,(a,v))) (nearX : a-1 ≤ x ∧ x ≤ a+1)
    (nearY : v-1 ≤ y ∧ y ≤ v+1) :
    Access span 1 time (t,(a,v)) (t,(x,y)) :=
  Or.inl ⟨valid,rfl,nearX.1,nearX.2,nearY.1,nearY.2⟩

private theorem read_valid (span time t : Nat) (wide : 3 ≤ span) (x y : Int)
    (earlier : t < time) (col : 0 ≤ x ∧ x ≤ 2)
    (row : -((time-(t+1) : Nat) : Int) ≤ y ∧ y ≤ ((time-(t+1) : Nat) : Int)) :
    Active span 1 time (t,(x,y)) := by
  simp only [Active,Prod.fst,Prod.snd]
  omega

private theorem read_sides (span time : Nat) (cut : SpacetimeSite) (t : Nat) (x y xa ya xb yb : Int)
    (old : Active span 1 time (t,(xa,ya))) (next : Active span 1 time (t,(xb,yb)))
    (early : BeforeAt cut (t,(xa,ya))) (late : ¬ BeforeAt cut (t,(xb,yb)))
    (nearX : xa-1 ≤ x ∧ x ≤ xa+1) (nearY : ya-1 ≤ y ∧ y ≤ ya+1)
    (nearX' : xb-1 ≤ x ∧ x ≤ xb+1) (nearY' : yb-1 ≤ y ∧ y ≤ yb+1) :
    SharedAt span 1 time cut (t,(x,y)) :=
  ⟨⟨_,early,make_read _ _ _ _ _ _ _ old nearX nearY⟩,⟨_,late,make_read _ _ _ _ _ _ _ next nearX' nearY'⟩⟩

private theorem regular_rows (span time t : Nat) (wide : 3 ≤ span) (earlier : t < time)
    (cut : SpacetimeSite) (early : t < cut.1) (atColumn : cut.2.1 = 1) (x y : Int)
    (col : x = 1 ∨ x = 2)
    (row : -((time-t : Nat) : Int) ≤ y ∧ y ≤ ((time-t : Nat) : Int)) :
    SharedAt span 1 time cut (t,(x,y)) := by
  let r : Int := ((time-(t+1) : Nat) : Int)
  let v := max (-r) (min r y)
  have vBounds : -r ≤ v ∧ v ≤ r ∧ v-1 ≤ y ∧ y ≤ v+1 := by
    dsimp [v,r]
    omega
  apply read_sides span time cut t x y 1 v 2 v
  · exact read_valid span time t wide _ _ earlier (by omega) ⟨vBounds.1,vBounds.2.1⟩
  · exact read_valid span time t wide _ _ earlier (by omega) ⟨vBounds.1,vBounds.2.1⟩
  · exact Or.inr ⟨atColumn.symm,Or.inl early⟩
  · simp [BeforeAt,atColumn]
  · omega
  · exact vBounds.2.2
  · omega
  · exact vBounds.2.2

private theorem penultimate_reads (span time : Nat) (wide : 3 ≤ span) (steps : 2 ≤ time) (x y : Int)
    (inRows : (x = 0 ∧ -1 ≤ y ∧ y ≤ 2) ∨ (x = 1 ∧ -2 ≤ y ∧ y ≤ 2) ∨
      (x = 2 ∧ -2 ≤ y ∧ y ≤ 0)) :
    SharedAt span 1 time (singleCut time) (time-2,(x,y)) := by
  have cut : singleCut time = (time-2,(1,-1)) := by simp [singleCut,show time ≠ 1 by omega]
  rw [cut]
  have radius : time-(time-2+1) = 1 := by omega
  have ok (a v : Int) (xBounds : 0 ≤ a ∧ a ≤ 2) (yBounds : -1 ≤ v ∧ v ≤ 1) :
      Active span 1 time (time-2,(a,v)) := by
    apply read_valid span time _ wide _ _ (by omega) xBounds
    simpa [radius] using yBounds
  let near := max (-1) (min 1 y)
  have around (lower : -2 ≤ y) (upper : y ≤ 2) :
      (-1 ≤ near ∧ near ≤ 1) ∧ (near-1 ≤ y ∧ y ≤ near+1) := by
    dsimp [near]
    omega
  rcases inRows with ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩
  · let next := max 0 (min 1 y)
    have v := around (by omega) hi
    have row : 0 ≤ next ∧ next ≤ 1 ∧ next-1 ≤ y ∧ y ≤ next+1 := by dsimp [next]; omega
    apply read_sides span time _ _ _ _ 0 near 1 next
    · exact ok _ _ (by omega) v.1
    · exact ok _ _ (by omega) (by omega)
    · exact Or.inl (show (0 : Int) < 1 from by decide)
    · simp only [BeforeAt,Prod.fst,Prod.snd]; omega
    · omega
    · exact v.2
    · omega
    · exact row.2.2
  · have v := around lo hi
    apply read_sides span time _ _ _ _ 0 near 2 near
    · exact ok _ _ (by omega) v.1
    · exact ok _ _ (by omega) v.1
    · exact Or.inl (show (0 : Int) < 1 from by decide)
    · simp [BeforeAt]
    · omega
    · exact v.2
    · omega
    · exact v.2
  · have v := around lo (by omega)
    apply read_sides span time _ _ _ _ 1 (-1) 2 near
    · exact ok _ _ (by omega) (by omega)
    · exact ok _ _ (by omega) v.1
    · exact Or.inr ⟨rfl,Or.inr ⟨rfl,by omega⟩⟩
    · simp [BeforeAt]
    · omega
    · omega
    · omega
    · exact v.2

private theorem final_reads (span time : Nat) (wide : 3 ≤ span) (steps : 2 ≤ time) (x y : Int)
    (col : x = 0 ∨ x = 1) (lo : -1 ≤ y) (hi : y ≤ 1) :
    SharedAt span 1 time (singleCut time) (time-1,(x,y)) := by
  have cut : singleCut time = (time-2,(1,-1)) := by simp [singleCut,show time ≠ 1 by omega]
  rw [cut]
  have radius : time-(time-1+1) = 0 := by omega
  have ok (a : Int) (xBounds : 0 ≤ a ∧ a ≤ 2) : Active span 1 time (time-1,(a,0)) := by
    apply read_valid span time _ wide _ _ (by omega) xBounds
    simp [radius]
  apply read_sides span time _ _ _ _ 0 0 1 0
  · exact ok 0 (by omega)
  · exact ok 1 (by omega)
  · exact Or.inl (show (0 : Int) < 1 from by decide)
  · simp only [BeforeAt,Prod.fst,Prod.snd]; omega
  · omega
  · omega
  · omega
  · omega

private theorem singleton_input (span : Nat) (wide : 3 ≤ span) (x y : Int)
    (col : x = 1 ∨ x = 2) (lo : -1 ≤ y) (hi : y ≤ 1) :
    SharedAt span 1 1 (singleCut 1) (0,(x,y)) := by
  change SharedAt span 1 1 (0,(1,0)) (0,(x,y))
  apply read_sides span 1 _ _ _ _ 1 0 2 0
  · exact read_valid span 1 0 wide 1 0 (by decide) (by decide) (by decide)
  · exact read_valid span 1 0 wide 2 0 (by decide) (by decide) (by decide)
  · exact Or.inr ⟨rfl,Or.inr ⟨rfl,by decide⟩⟩
  · decide
  · omega
  · omega
  · omega
  · omega

private theorem singleton_output (span : Nat) (wide : 3 ≤ span) :
    SharedAt span 1 1 (singleCut 1) (1,(1,0)) := by
  change SharedAt span 1 1 (0,(1,0)) (1,(1,0))
  refine ⟨⟨(0,(1,0)),by decide,Or.inr (Or.inl ?_)⟩,⟨(1,(1,0)),by decide,Or.inr (Or.inr ?_)⟩⟩
  · exact ⟨read_valid span 1 0 wide 1 0 (by decide) (by decide) (by decide),rfl⟩
  · exact ⟨rfl,(show (0 : Int) ≤ 1 from by decide),(show (1 : Int) < (span : Int) from by omega),
      (show (0 : Int) ≤ 0 from by decide),(show (0 : Int) < 1 from by decide),rfl⟩

private theorem single_shared (span time : Nat) (wide : 3 ≤ span) (next : 0 < time) (p : SpacetimeSite)
    (inside : p ∈ singleSites time) : SharedAt span 1 time (singleCut time) p := by
  rcases p with ⟨t,x,y⟩
  by_cases one : time = 1
  · subst time
    simp only [singleSites,if_true,List.mem_append,section_mem,Prod.fst,Prod.snd,List.mem_singleton] at inside
    rcases inside with (⟨rfl,atCol,lo,hi⟩ | ⟨rfl,atCol,lo,hi⟩) | last
    · exact singleton_input span wide x y (Or.inl atCol) (by omega) (by omega)
    · exact singleton_input span wide x y (Or.inr atCol) (by omega) (by omega)
    · rw [last]
      exact singleton_output span wide
  have steps : 2 ≤ time := by omega
  simp only [singleSites,if_neg one,List.mem_flatMap,List.mem_range] at inside
  obtain ⟨radius,bound,layer⟩ := inside
  have when : t = time-radius := small_time _ _ _ layer
  change t = time-radius at when
  subst t
  match radius with
  | 0 => simp [singleLayer,singleSections] at layer
  | 1 =>
    apply final_reads span time wide steps
    all_goals
      simp only [singleLayer,singleSections,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
        section_mem,Prod.fst,Prod.snd] at layer
      omega
  | 2 =>
    apply penultimate_reads span time wide steps
    simp only [singleLayer,singleSections,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
      section_mem,Prod.fst,Prod.snd] at layer
    omega
  | k+3 =>
    have c : singleCut time = (time-2,(1,-1)) := by simp [singleCut,one]
    simp only [singleLayer,singleSections,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
      section_mem,Prod.fst,Prod.snd] at layer
    apply regular_rows span time (time-(k+3)) wide (by omega) (singleCut time)
    · simp [c]; omega
    · simp [c]
    · omega
    · omega

theorem single_row_attained (r : Rule) (span time : Nat) (wide : 3 ≤ span) (next : 0 < time) :
    ∃ earlier later : List Action, earlier ++ later = ordered span 1 time ∧
      (ColumnSweep.suffixBoundary (Action.clause r) earlier later []).length = widthBound 1 time := by
  let cut := singleCut time
  let sweep := ordered span 1 time
  let earlier := prefixAt cut sweep
  let later := suffixAt cut sweep
  have split : earlier ++ later = sweep := sweep_split cut sweep (ordered_sorted ..)
  refine ⟨earlier,later,split,Nat.le_antisymm (sweep_width_upper r span 1 time (by omega) (by omega) next _ _ split) ?_⟩
  rw [← single_length time next]
  apply nodup_length_of_subset _ _ (single_distinct time)
  intro p listed
  exact (sweep_sides r span 1 time (by omega) (by omega) cut p).mpr (single_shared span time wide next p listed)

/-- The maximum number of shared sites among all prefixes of the specified sweep. -/
theorem exact_sweep_width (r : Rule) (span h time : Nat) (wide : 3 ≤ span)
    (tall : 0 < h) (next : 0 < time) :
    (∀ earlier later : List Action, earlier ++ later = ordered span h time →
      (ColumnSweep.suffixBoundary (Action.clause r) earlier later []).length ≤ widthBound h time) ∧
    (∃ earlier later : List Action, earlier ++ later = ordered span h time ∧
      (ColumnSweep.suffixBoundary (Action.clause r) earlier later []).length = widthBound h time) := by
  refine ⟨sweep_width_upper r span h time (by omega) tall next,?_⟩
  by_cases one : h = 1
  · subst h
    exact single_row_attained r span time wide next
  · exact sweep_attained r span h time wide (by omega) next

end CVLab.RectangularCausalCut
