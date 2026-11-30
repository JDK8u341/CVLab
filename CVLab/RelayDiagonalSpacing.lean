import CVLab.RepeatedGliderRelay

namespace CVLab.RelayDiagonalSpacing

open RepeatedGliderRelay

private abbrev rule := PlanarRaster.rasterRule

private def carrier : List Point := (glider false).piece.cells

private def nextCarrier : List Point := (glider false).phaseCells 1

private def closeCell : Fin 3 → Point
  | 0 => (-13,-10)
  | 1 => (-13,-9)
  | _ => (-12,-10)

private theorem orbit_at_origin (ticks : Nat) (small : ticks < 4) :
    orbit false (0,0) ticks = finitePattern ((glider false).phaseCells ticks) := by
  have cycle : (ticks : Int)/4 = 0 := by omega
  have phase : ((ticks : Int)%4).toNat = ticks := by omega
  unfold orbit
  rw [cycle,phase]
  funext p
  change finitePattern ((glider false).phaseCells ticks) (sub p (0,0)) = _
  simp [sub]

private theorem carrier_exact (high : Bool) (ticks : Nat) (small : ticks < 4) :
    evolve (rule high) ticks (finitePattern carrier) = finitePattern ((glider false).phaseCells ticks) := by
  have first := orbit_at_origin 0 (by decide)
  change orbit false (0,0) 0 = finitePattern carrier at first
  rw [← first,orbit_evolve,Int.zero_add,orbit_at_origin ticks small]

private theorem next_exact (high : Bool) : step (rule high) (finitePattern carrier) = finitePattern nextCarrier :=
  carrier_exact high 1 (by decide)

private theorem singleton_dies (high : Bool) (p : Point) : step (rule high) (finitePattern [p]) = emptyConfig := by
  let box : PlanarRaster := ⟨(-3,-3),7,7⟩
  have replay : ∀ high : Bool, box.checksEvolution high 1 [(0,0)] [] = true := by decide +kernel
  have base := PlanarRaster.checksEvolution_sound (replay high)
  have translated := translate_finitePattern [(0,0)] p
  simp only [List.map_cons,List.map_nil] at translated
  have origin : add (0,0) p = p := by apply Prod.ext <;> simp [add]
  rw [origin] at translated
  rw [translated,step_shift]
  change shift p (evolve (rule high) 1 (finitePattern [(0,0)])) = emptyConfig
  rw [base]
  rfl

private theorem close_candidates (a b : Point) (rear : longitudinal a ≤ -22) (alive : b ∈ carrier)
    (near : within 2 a b) : ∃ i, a = closeCell i := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  simp only [carrier,glider,Bool.false_eq_true,if_false,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at alive
  simp only [longitudinal,Prod.fst,Prod.snd] at rear
  have positions : (x = -13 ∧ y = -10) ∨ (x = -13 ∧ y = -9) ∨ (x = -12 ∧ y = -10) := by
    rcases alive with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  rcases positions with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem add_cell (p : Point) :
    configOr (finitePattern [p]) (finitePattern carrier) = finitePattern (p::carrier) := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp [configOr,finitePattern,List.contains_iff_mem]

private theorem close_harmless (high : Bool) (i : Fin 3) :
    step (rule high) (finitePattern (closeCell i :: carrier)) = finitePattern nextCarrier := by
  let box : PlanarRaster := ⟨(-16,-13),11,11⟩
  have checks : ∀ (high : Bool) (i : Fin 3),
      box.checksEvolution high 1 (closeCell i :: carrier) nextCarrier = true := by decide +kernel
  exact PlanarRaster.checksEvolution_sound (checks high i)

/-- A gap of three is sufficient with at most one live cell behind the
    phase-zero carrier. The statement quantifies over its position. -/
theorem phaseZero_one (high : Bool) (rear : List Point) (size : rear.length ≤ 1)
    (bound : DiagonalBound (-22) (finitePattern rear)) :
    step (rule high) (configOr (finitePattern rear) (finitePattern carrier)) =
      configOr (step (rule high) (finitePattern rear)) (step (rule high) (finitePattern carrier)) := by
  cases rear with
  | nil =>
    have quiet : rule high false 0 = false := by cases high <;> decide
    have empty : finitePattern [] = emptyConfig := rfl
    rw [empty,step_empty _ quiet]
    rfl
  | cons p remaining =>
    have one : remaining = [] := by cases remaining <;> simp_all
    subst remaining
    rw [singleton_dies]
    change step (rule high) (configOr (finitePattern [p]) (finitePattern carrier)) = step (rule high) (finitePattern carrier)
    by_cases close : ∃ i, p = closeCell i
    · obtain ⟨i,rfl⟩ := close
      rw [add_cell,close_harmless,next_exact]
    · have apart : StencilSeparate (finitePattern [p]) (finitePattern carrier) := by
        intro a b liveA liveB near
        have eq := List.mem_singleton.mp (List.contains_iff_mem.mp liveA)
        subst a
        have h := bound p (List.contains_iff_mem.mpr List.mem_cons_self)
        exact close (close_candidates p b h (List.contains_iff_mem.mp liveB) near)
      have quiet : rule high false 0 = false := by cases high <;> decide
      rw [step_configOr_of_separate quiet apart,singleton_dies]
      rfl

/-- Two cells suffice for a mixed birth at gap three. Both isolated
    trajectories are dead at the birth site. -/
theorem phaseZero_two (high : Bool) :
    let rear := finitePattern [(-13,-10),(-13,-9)]
    let p : Point := (-12,-9)
    DiagonalBound (-22) rear ∧
      (∀ q, finitePattern carrier q = true → -19 ≤ longitudinal q) ∧
      step (rule high) (configOr rear (finitePattern carrier)) p = true ∧
      configOr (step (rule high) rear) (step (rule high) (finitePattern carrier)) p = false := by
  dsimp only
  have values : ∀ high : Bool,
      step (rule high) (configOr (finitePattern [(-13,-10),(-13,-9)]) (finitePattern carrier)) (-12,-9) = true ∧
      configOr (step (rule high) (finitePattern [(-13,-10),(-13,-9)]))
        (step (rule high) (finitePattern carrier)) (-12,-9) = false := by decide +kernel
  refine ⟨?_,?_,values high⟩
  · intro q live
    have places : q = (-13,-10) ∨ q = (-13,-9) := by
      simpa only [List.mem_cons,List.mem_nil_iff,or_false] using List.contains_iff_mem.mp live
    rcases places with rfl | rfl <;> decide
  · intro q live
    have checked : carrier.all (fun q => decide (-19 ≤ longitudinal q)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked _ (List.contains_iff_mem.mp live))

/-- The phase-zero carrier is still exact ahead of the rear's speed bound
    after one generation at gap three, even for an arbitrary rear. -/
theorem phaseZero_read_one (high : Bool) (rear : Config) (bound : DiagonalBound (-22) rear)
    (p : Point) (ahead : -21 < longitudinal p) :
    step (rule high) (configOr rear (finitePattern carrier)) p = step (rule high) (finitePattern carrier) p := by
  let corner := sub p (1,1)
  let localRear := if rear corner then [corner] else []
  have cornerOnly (q : Point) (near : within 1 p q) (low : longitudinal q ≤ -22) : q = corner := by
    unfold longitudinal at ahead low
    apply Prod.ext <;> simp only [corner,sub,Prod.fst,Prod.snd] <;> omega
  have supported : rule high = life ∨ rule high = highLife := by
    cases high
    · exact Or.inl rfl
    · exact Or.inr rfl
  have size : localRear.length ≤ 1 := by cases seen : rear corner <;> simp [localRear,seen]
  have contained : DiagonalBound (-22) (finitePattern localRear) := by
    intro q live
    cases seen : rear corner
    · simp [localRear,seen,finitePattern] at live
    · have member : q = corner := by simpa [localRear,seen] using List.contains_iff_mem.mp live
      rw [member]
      exact bound _ seen
  have same : agreeWithin 1 p (configOr rear (finitePattern carrier))
      (configOr (finitePattern localRear) (finitePattern carrier)) := by
    intro q near
    have liveRear : rear q = finitePattern localRear q := by
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro live
        have eq := cornerOnly q near (bound q live)
        subst q
        simp [localRear,live,finitePattern]
      · intro live
        cases seen : rear corner
        · simp [localRear,seen,finitePattern] at live
        · have eq : q = corner := by simpa [localRear,seen] using List.contains_iff_mem.mp live
          exact eq ▸ seen
    simp only [configOr,liveRear]
  have dead : step (rule high) (finitePattern localRear) p = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have atMost := (diagonalBound_one_two (rule high) supported contained).1 p live
    omega
  rw [step_local (rule high) same,phaseZero_one high localRear size contained]
  simp [configOr,dead]

/-- The same three-level interface cannot guarantee two clipped updates.
    Mixing sends a live cell above the rear's two-generation speed bound. -/
theorem phaseZero_read_two_fails (high : Bool) :
    let rear := finitePattern [(-14,-10),(-13,-10),(-13,-9)]
    let p : Point := (-12,-8)
    DiagonalBound (-22) rear ∧ -21 < longitudinal p ∧
      evolve (rule high) 2 (configOr rear (finitePattern carrier)) p = true ∧
      evolve (rule high) 2 (finitePattern carrier) p = false := by
  dsimp only
  have values : ∀ high : Bool,
      evolve (rule high) 2 (configOr (finitePattern [(-14,-10),(-13,-10),(-13,-9)]) (finitePattern carrier)) (-12,-8) = true ∧
      evolve (rule high) 2 (finitePattern carrier) (-12,-8) = false := by decide +kernel
  refine ⟨?_,by decide,values high⟩
  intro q live
  have places : q = (-14,-10) ∨ q = (-13,-10) ∨ q = (-13,-9) := by
    simpa only [List.mem_cons,List.mem_nil_iff,or_false] using List.contains_iff_mem.mp live
  rcases places with rfl | rfl | rfl <;> decide

private def rectangle (origin : Point) (width height : Nat) : List Point :=
  (List.range width).flatMap fun (x : Nat) => (List.range height).map fun (y : Nat) => add origin (x,y)

private theorem rectangle_mem (origin site : Point) (width height : Nat) (inside : inRect origin width height site) :
    site ∈ rectangle origin width height := by
  let x := (site.1-origin.1).toNat
  let y := (site.2-origin.2).toNat
  have hX : (x : Int) = site.1-origin.1 := by dsimp [x]; omega
  have hY : (y : Int) = site.2-origin.2 := by dsimp [y]; omega
  apply List.mem_flatMap.mpr
  refine ⟨x,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨y,List.mem_range.mpr (by omega),?_⟩⟩
  apply Prod.ext <;> simp only [add,Prod.fst,Prod.snd] <;> omega

private def frontSites : List Point :=
  (rectangle (-13,-10) 7 7).filter (fun p => decide (-21 < longitudinal p ∧ longitudinal p ≤ -18))

private def rearSites : List Point :=
  (rectangle (-15,-12) 11 11).filter (fun p => decide (-24 ≤ longitudinal p ∧ longitudinal p ≤ -22))

private def sample (i : Fin (rearSites.length+1)) : List Point :=
  if h : i.val < rearSites.length then [rearSites[i.val]] else []

private theorem sample_empty : ∃ i, sample i = [] :=
  ⟨⟨rearSites.length,by omega⟩,by simp [sample]⟩

private theorem sample_single (p : Point) (inside : p ∈ rearSites) : ∃ i, sample i = [p] := by
  obtain ⟨i,small,here⟩ := List.mem_iff_getElem.mp inside
  exact ⟨⟨i,by omega⟩,by simp [sample,small,here]⟩

private theorem sample_pair (cells : List Point) (length : cells.length ≤ 2)
    (within : ∀ q ∈ cells, q ∈ rearSites) : ∃ i j, cells = sample i ++ sample j := by
  obtain ⟨empty,skipped⟩ := sample_empty
  cases cells with
  | nil => exact ⟨empty,empty,by simp [skipped]⟩
  | cons a rest =>
    obtain ⟨first,hFirst⟩ := sample_single a (within a List.mem_cons_self)
    cases rest with
    | nil => exact ⟨first,empty,by simp [hFirst,skipped]⟩
    | cons b tail =>
      have last : tail = [] := by cases tail <;> simp_all
      subst tail
      obtain ⟨second,hSecond⟩ := sample_single b (within b (by simp))
      exact ⟨first,second,by simp [hFirst,hSecond]⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 75000000 in
private theorem pair_replay (high : Bool) (i j : Fin (rearSites.length+1)) (p : Point) (front : p ∈ frontSites) :
    evolve (rule high) 2 (finitePattern (sample i ++ sample j ++ carrier)) p =
      evolve (rule high) 2 (finitePattern carrier) p := by
  let box : PlanarRaster := ⟨(-19,-16),17,16⟩
  let demand := frontSites.map (fun q => (q, finitePattern ((glider false).phaseCells 2) q))
  have checked : ∀ (high : Bool) (i j : Fin (rearSites.length+1)),
      box.checksSlice high 2 (sample i ++ sample j ++ carrier) demand = true := by decide +kernel
  have values := PlanarRaster.checksSlice_sound (checked high i j)
    (p,finitePattern ((glider false).phaseCells 2) p) (List.mem_map.mpr ⟨p,front,rfl⟩)
  rw [carrier_exact high 2 (by decide)]
  exact values

/-- The two-tick clipped counterexample is minimal in the phase-zero
    geometry. Two rear cells anywhere below the initial cap are safe. -/
theorem phaseZero_read_two_minimal (high : Bool) (rear : List Point) (size : rear.length ≤ 2)
    (bound : DiagonalBound (-22) (finitePattern rear)) (p : Point) (ahead : -21 < longitudinal p) :
    evolve (rule high) 2 (configOr (finitePattern rear) (finitePattern carrier)) p =
      evolve (rule high) 2 (finitePattern carrier) p := by
  by_cases tooFar : -18 < longitudinal p
  · apply evolve_local
    intro q near
    have tailDead : finitePattern rear q = false := by
      apply Bool.eq_false_iff.mpr
      intro live
      have limit := bound q live
      unfold longitudinal at tooFar limit
      omega
    simp [configOr,tailDead]
  by_cases seesCarrier : ∃ q ∈ carrier, within 2 p q
  · obtain ⟨q,inCarrier,near⟩ := seesCarrier
    have extremes : carrier.all (fun q => decide (inRect (-11,-8) 3 3 q)) = true := by decide +kernel
    have qBox := of_decide_eq_true (List.all_eq_true.mp extremes q inCarrier)
    have pBox : inRect (-13,-10) 7 7 p := by simp only [Prod.fst,Prod.snd] at qBox ⊢; omega
    have front : p ∈ frontSites := List.mem_filter.mpr ⟨rectangle_mem _ _ _ _ pBox,by simp [ahead]; omega⟩
    let pieces := rear.filter fun q => decide (within 2 p q)
    have atMost : pieces.length ≤ 2 := Nat.le_trans (List.length_filter_le _ _) size
    have options (r : Point) (kept : r ∈ pieces) : r ∈ rearSites := by
      obtain ⟨was,close⟩ := List.mem_filter.mp kept
      have nearR := of_decide_eq_true close
      have box : inRect (-15,-12) 11 11 r := by simp only [Prod.fst,Prod.snd] at pBox ⊢; omega
      have low := bound r (List.contains_iff_mem.mpr was)
      apply List.mem_filter.mpr
      refine ⟨rectangle_mem _ _ _ _ box,decide_eq_true ?_⟩
      unfold longitudinal at ahead low ⊢
      omega
    obtain ⟨i,j,compiled⟩ := sample_pair pieces atMost options
    have exactLocal : agreeWithin 2 p (configOr (finitePattern rear) (finitePattern carrier))
        (finitePattern (pieces ++ carrier)) := by
      intro r close
      apply Bool.eq_iff_iff.mpr
      have kept : decide (within 2 p r) = true := decide_eq_true close
      simp only [configOr,Bool.or_eq_true_iff,finitePattern,List.contains_iff_mem,List.mem_append,
        pieces,List.mem_filter,kept,and_true]
    have value := evolve_local (rule high) 2 exactLocal
    rw [compiled] at value
    exact value.trans (pair_replay high i j p front)
  · have blank (q : Point) (near : within 2 p q) : finitePattern carrier q = false := by
      apply Bool.eq_false_iff.mpr
      intro live
      exact seesCarrier ⟨q,List.contains_iff_mem.mp live,near⟩
    have quiet : rule high false 0 = false := by cases high <;> decide
    have supported : rule high = life ∨ rule high = highLife := by
      cases high
      · exact Or.inl rfl
      · exact Or.inr rfl
    have below : evolve (rule high) 2 (finitePattern rear) p = false := by
      apply Bool.eq_false_iff.mpr
      intro live
      have limit := (diagonalBound_one_two (rule high) supported bound).2 p live
      omega
    have isolated := evolve_local (rule high) 2 (show agreeWithin 2 p (finitePattern carrier) emptyConfig from blank)
    have mixed := evolve_local (rule high) 2 (show agreeWithin 2 p
        (configOr (finitePattern rear) (finitePattern carrier)) (finitePattern rear) from by
      intro q near
      simp [configOr,blank q near])
    rw [mixed,isolated,below]
    simp [evolve,step_empty _ quiet,emptyConfig]

end CVLab.RelayDiagonalSpacing
