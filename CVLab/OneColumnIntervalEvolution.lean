import CVLab.OneColumnRunComposition

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns

def halfLine (start : Int) : Line := fun y => decide (start ≤ y)
def pulse (row : Int) : Line := fun y => decide (y = row)

private theorem outer_halfLine (start : Int) : outer (halfLine start) = halfLine (start+1) := by
  funext y
  apply Bool.eq_iff_iff.mpr
  simp only [outer,halfLine,Bool.and_eq_true,decide_eq_true_eq]
  omega

private theorem equal_edge (start : Int) : inner (halfLine start) (halfLine start) = pulse start := by
  funext y
  unfold inner halfLine pulse
  by_cases left : y < start
  · have noLeft : ¬ start ≤ y-1 := by omega
    have noCenter : ¬ start ≤ y := by omega
    have unequal : y ≠ start := by omega
    simp only [decide_eq_false noLeft,decide_eq_false noCenter,decide_eq_false unequal]
    cases decide (start ≤ y+1) <;> decide
  · by_cases atEdge : y = start
    · subst y
      simp only [decide_eq_false (by omega : ¬ start ≤ start-1),decide_eq_true (Int.le_refl start),
        decide_eq_true (by omega : start ≤ start+1)]
      decide
    · rw [decide_eq_false atEdge]
      simp only [decide_eq_true (by omega : start ≤ y-1),
        decide_eq_true (by omega : start ≤ y),decide_eq_true (by omega : start ≤ y+1)]
      decide

private theorem near_edge (start : Int) : inner (pulse start) (halfLine (start+1)) = halfLine (start+1) := by
  funext y
  unfold inner pulse halfLine
  by_cases early : y < start
  · simp only [decide_eq_false (by omega : y-1 ≠ start),decide_eq_false (by omega : y ≠ start),
      decide_eq_false (by omega : ¬ start+1 ≤ y-1),decide_eq_false (by omega : ¬ start+1 ≤ y),
      decide_eq_false (by omega : ¬ start+1 ≤ y+1)]
    cases decide (y+1 = start) <;> decide
  · by_cases on : y = start
    · subst y
      simp only [decide_eq_false (by omega : start-1 ≠ start),decide_eq_false (by omega : start+1 ≠ start),
        decide_true,decide_eq_false (by omega : ¬ start+1 ≤ start-1),
        decide_eq_false (by omega : ¬ start+1 ≤ start),decide_eq_true (Int.le_refl _)]
      decide
    · by_cases next : y = start+1
      · subst y
        simp only [decide_eq_true (by omega : start+1-1 = start),
          decide_eq_false (by omega : start+1 ≠ start),decide_eq_false (by omega : start+1+1 ≠ start),
          decide_eq_false (by omega : ¬ start+1 ≤ start+1-1),decide_eq_true (Int.le_refl _),
          decide_eq_true (by omega : start+1 ≤ start+1+1)]
        decide
      · simp only [decide_eq_false (by omega : y-1 ≠ start),decide_eq_false (by omega : y ≠ start),
          decide_eq_false (by omega : y+1 ≠ start),decide_eq_true (by omega : start+1 ≤ y-1),
          decide_eq_true (by omega : start+1 ≤ y),decide_eq_true (by omega : start+1 ≤ y+1)]
        decide


private theorem lag_edge (start : Int) : inner (halfLine start) (halfLine (start+1)) = pulse start := by
  funext y
  unfold inner halfLine pulse
  by_cases early : y < start
  · simp only [decide_eq_false (by omega : ¬ start ≤ y-1),decide_eq_false (by omega : ¬ start ≤ y),
      decide_eq_false (by omega : ¬ start+1 ≤ y-1),decide_eq_false (by omega : ¬ start+1 ≤ y),
      decide_eq_false (by omega : ¬ start+1 ≤ y+1),decide_eq_false (by omega : y ≠ start)]
    cases decide (start ≤ y+1) <;> decide
  · by_cases on : y = start
    · subst y
      simp only [decide_eq_false (by omega : ¬ start ≤ start-1),decide_eq_true (Int.le_refl start),
        decide_eq_true (by omega : start ≤ start+1),decide_eq_false (by omega : ¬ start+1 ≤ start-1),
        decide_eq_false (by omega : ¬ start+1 ≤ start),decide_eq_true (Int.le_refl _),decide_true]
      decide
    · simp only [decide_eq_false on,decide_eq_true (by omega : start ≤ y-1),
        decide_eq_true (by omega : start ≤ y),decide_eq_true (by omega : start ≤ y+1),
        decide_eq_true (by omega : start+1 ≤ y),decide_eq_true (by omega : start+1 ≤ y+1)]
      cases decide (start+1 ≤ y-1) <;> decide

private theorem late_edge (start : Int) : inner (pulse start) (halfLine (start+2)) = halfLine (start+3) := by
  funext y
  unfold inner halfLine pulse
  by_cases early : y ≤ start
  · simp only [decide_eq_false (by omega : y-1 ≠ start),decide_eq_false (by omega : ¬ start+2 ≤ y-1),
      decide_eq_false (by omega : ¬ start+2 ≤ y),decide_eq_false (by omega : ¬ start+2 ≤ y+1),
      decide_eq_false (by omega : ¬ start+3 ≤ y)]
    cases decide (y = start) <;> cases decide (y+1 = start) <;> decide
  · by_cases next : y = start+1
    · subst y
      simp only [decide_eq_true (by omega : start+1-1 = start),decide_eq_false (by omega : start+1 ≠ start),
        decide_eq_false (by omega : start+1+1 ≠ start),decide_eq_false (by omega : ¬ start+2 ≤ start+1-1),
        decide_eq_false (by omega : ¬ start+2 ≤ start+1),decide_eq_true (by omega : start+2 ≤ start+1+1),
        decide_eq_false (by omega : ¬ start+3 ≤ start+1)]
      decide
    · by_cases before : y = start+2
      · subst y
        simp only [decide_eq_false (by omega : start+2-1 ≠ start),
          decide_eq_false (by omega : start+2 ≠ start),decide_eq_false (by omega : start+2+1 ≠ start),
          decide_eq_false (by omega : ¬ start+2 ≤ start+2-1),decide_eq_true (Int.le_refl _),
          decide_eq_true (by omega : start+2 ≤ start+2+1),decide_eq_false (by omega : ¬ start+3 ≤ start+2)]
        decide
      · simp only [decide_eq_false (by omega : y-1 ≠ start),decide_eq_false (by omega : y ≠ start),
          decide_eq_false (by omega : y+1 ≠ start),decide_eq_true (by omega : start+2 ≤ y-1),
          decide_eq_true (by omega : start+2 ≤ y),decide_eq_true (by omega : start+2 ≤ y+1),
          decide_eq_true (by omega : start+3 ≤ y)]
        decide

theorem edge_period (start : Int) :
    run 4 (halfLine start) (halfLine start) = (halfLine (start+4),halfLine (start+4)) := by
  have plus₂ : start+1+1 = start+2 := by omega
  have plus₃ : start+2+1 = start+3 := by omega
  have plus₄ : start+3+1 = start+4 := by omega
  have phaseThree : start+1+2 = start+3 := by omega
  have phaseFour : start+1+3 = start+4 := by omega
  simp only [run,equal_edge,outer_halfLine,near_edge,plus₂,plus₃,plus₄]
  rw [show inner (halfLine (start+1)) (halfLine (start+2)) = pulse (start+1) by
    simpa only [plus₂] using lag_edge (start+1)]
  rw [show inner (pulse (start+1)) (halfLine (start+3)) = halfLine (start+4) by
    simpa only [phaseThree,phaseFour] using late_edge (start+1)]


private def reflect (line : Line) : Line := fun y => line (-y)

private theorem inner_reflect (west east : Line) :
    inner (reflect west) (reflect east) = reflect (inner west east) := by
  have flip (a b c p q : Bool) :
      tripleCount c b a + (bit q + bit p) = tripleCount a b c + (bit p + bit q) := by
    revert a b c p q
    decide +kernel
  funext y
  simp only [inner,reflect,show -(y-1) = -y+1 by omega,show -(y+1) = -y-1 by omega]
  rw [flip]

private theorem outer_reflect (east : Line) : outer (reflect east) = reflect (outer east) := by
  funext y
  simp only [outer,reflect,show -(y-1) = -y+1 by omega,show -(y+1) = -y-1 by omega]
  cases east (-y-1) <;> cases east (-y) <;> cases east (-y+1) <;> decide

private theorem run_reflect (west east : Line) (time : Nat) :
    run time (reflect west) (reflect east) = (reflect (run time west east).1,reflect (run time west east).2) := by
  induction time with
  | zero => rfl
  | succ time prior => simp only [run,prior,inner_reflect,outer_reflect]

private theorem run_local (west east otherWest otherEast : Line) (time : Nat) (y : Int)
    (same : ∀ j, y-(time : Int) ≤ j → j ≤ y+(time : Int) → west j = otherWest j ∧ east j = otherEast j) :
    (run time west east).1 y = (run time otherWest otherEast).1 y ∧
      (run time west east).2 y = (run time otherWest otherEast).2 y := by
  induction time generalizing y with
  | zero => exact same y (by omega) (by omega)
  | succ time prior =>
    have near (j : Int) (low : y-1 ≤ j) (high : j ≤ y+1) :
        (run time west east).1 j = (run time otherWest otherEast).1 j ∧
        (run time west east).2 j = (run time otherWest otherEast).2 j := by
      apply prior j
      intro row lo hi
      exact same row (by omega) (by omega)
    have low := near (y-1) (by omega) (by omega)
    have mid := near y (by omega) (by omega)
    have high := near (y+1) (by omega) (by omega)
    simp only [run,inner,outer,low.1,low.2,mid.1,mid.2,high.1,high.2,and_self]

def upperHalfLine (hi : Int) : Line := reflect (halfLine (-hi))

private theorem edge_period_upper (hi : Int) :
    run 4 (reflect (halfLine (-hi))) (reflect (halfLine (-hi))) =
      (reflect (halfLine (-hi+4)),reflect (halfLine (-hi+4))) := by
  rw [run_reflect,edge_period]

/-- Four generations move each endpoint inward by four when the two
    radius-four endpoint neighborhoods can still be separated. -/
theorem interval_step_four (lo hi : Int) (room : lo+7 ≤ hi) :
    run 4 (interval lo hi) (interval lo hi) =
      (interval (lo+4) (hi-4),interval (lo+4) (hi-4)) := by
  have exactAt (y : Int) :
      (run 4 (interval lo hi) (interval lo hi)).1 y = interval (lo+4) (hi-4) y ∧
      (run 4 (interval lo hi) (interval lo hi)).2 y = interval (lo+4) (hi-4) y := by
    by_cases fromLeft : y+4 ≤ hi
    · have same := run_local (interval lo hi) (interval lo hi) (halfLine lo) (halfLine lo) 4 y (by
        intro j _ hiBound
        have allowed : j ≤ hi := by omega
        simp only [interval,halfLine,allowed,and_true,and_self])
      rw [edge_period] at same
      have target : halfLine (lo+4) y = interval (lo+4) (hi-4) y := by
        have fits : y ≤ hi-4 := by omega
        simp only [halfLine,interval,fits,and_true]
      simpa only [target] using same
    · have fromRight : lo ≤ y-4 := by omega
      have same := run_local (interval lo hi) (interval lo hi)
        (reflect (halfLine (-hi))) (reflect (halfLine (-hi))) 4 y (by
          intro j loBound _
          have allowed : lo ≤ j := by omega
          have reflects : j ≤ hi ↔ -hi ≤ -j := by omega
          simp only [interval,reflect,halfLine,allowed,true_and,reflects,and_self])
      rw [edge_period_upper] at same
      have target : reflect (halfLine (-hi+4)) y = interval (lo+4) (hi-4) y := by
        have equivalence : -hi+4 ≤ -y ↔ lo+4 ≤ y ∧ y ≤ hi-4 := by omega
        simp only [reflect,halfLine,interval,equivalence]
      simpa only [target] using same
  exact Prod.ext (funext fun y => (exactAt y).1) (funext fun y => (exactAt y).2)


theorem interval_blocks (copies : Nat) (lo hi : Int) (room : lo+8*(copies : Int)-1 ≤ hi) :
    run (4*copies) (interval lo hi) (interval lo hi) =
      (interval (lo+4*(copies : Int)) (hi-4*(copies : Int)),
       interval (lo+4*(copies : Int)) (hi-4*(copies : Int))) := by
  induction copies generalizing lo hi with
  | zero => simp [run]
  | succ copies prior =>
    rw [show 4*(copies+1) = 4+4*copies by omega,run_add,interval_step_four _ _ (by omega),
      prior (lo+4) (hi-4) (by omega)]
    rw [show lo+4+4*(copies : Int) = lo+4*((copies+1 : Nat) : Int) by omega,
      show hi-4-4*(copies : Int) = hi-4*((copies+1 : Nat) : Int) by omega]

private theorem interval_dead (lo hi : Int) (height time : Nat)
    (small : hi < lo+(height : Int)) (after : 2*((height+1)/2) ≤ time) :
    run time (interval lo hi) (interval lo hi) = (empty,empty) := by
  let band := paired (interval lo hi) (interval lo hi)
  have fits : band.InRows lo height := by
    intro y i outside
    have dark : interval lo hi y = false := decide_eq_false (by omega)
    cases i using Fin.cases <;> exact dark
  have quiet := MovingBand.finite_band_extinct_from life (.inl rfl) band lo height fits time after
  change ∀ y i, (paired (interval lo hi) (interval lo hi)).run life time y i = false at quiet
  rw [run_paired] at quiet
  exact Prod.ext (funext fun y => quiet y 0) (funext fun y => quiet y 1)

/-- When the remainder is large in time, its input interval is short enough
    to use the fixed seven-row extinction certificate. -/
private def shortReplay (time : Nat) (lo hi : Int) : Line × Line :=
  if time < 8 then run time (interval lo hi) (interval lo hi) else (empty,empty)

private theorem shortReplay_exact (time : Nat) (lo hi : Int) (bound : time < 8 ∨ hi < lo+7) :
    shortReplay time lo hi = run time (interval lo hi) (interval lo hi) := by
  unfold shortReplay
  split
  · rfl
  · rename_i past
    exact (interval_dead lo hi 7 time (by omega) (by omega)).symm

private def blockCount (time : Nat) (lo hi : Int) : Nat :=
  min (time/4) ((hi-lo+1).toNat/8)

def accelerated (time : Nat) (lo hi : Int) : Line × Line :=
  if lo ≤ hi then
    let copies := blockCount time lo hi
    let distance : Int := 4*(copies : Int)
    shortReplay (time-4*copies) (lo+distance) (hi-distance)
  else (empty,empty)

theorem accelerated_exact (time : Nat) (lo hi : Int) :
    accelerated time lo hi = run time (interval lo hi) (interval lo hi) := by
  by_cases valid : lo ≤ hi
  · let copies := blockCount time lo hi
    have boundedTime : copies ≤ time/4 := Nat.min_le_left _ _
    have boundedLength : copies ≤ (hi-lo+1).toNat/8 := Nat.min_le_right _ _
    have room : lo+8*(copies : Int)-1 ≤ hi := by omega
    have timeSplit : time = 4*copies+(time-4*copies) := by omega
    have remainder : time-4*copies < 8 ∨ hi-4*(copies : Int) < lo+4*(copies : Int)+7 := by
      by_cases timeFirst : time/4 ≤ (hi-lo+1).toNat/8
      · have selected : copies = time/4 := Nat.min_eq_left timeFirst
        left
        omega
      · have selected : copies = (hi-lo+1).toNat/8 := Nat.min_eq_right (by omega)
        right
        omega
    unfold accelerated
    rw [if_pos valid]
    change shortReplay (time-4*copies) (lo+4*(copies : Int)) (hi-4*(copies : Int)) = _
    have trans := run_add (4*copies) (time-4*copies) (interval lo hi) (interval lo hi)
    rw [← timeSplit,interval_blocks copies lo hi room] at trans
    rw [shortReplay_exact _ _ _ remainder]
    exact trans.symm
  · unfold accelerated
    rw [if_neg valid,interval_empty lo hi (by omega),empty_fixed]

/-- An interval with initially blank west needs at most seven residual
    local steps to evaluate any output cell at any requested generation. -/
def predict : Nat → Int → Int → Line × Line
  | 0, lo, hi => (empty,interval lo hi)
  | t+1, lo, hi => accelerated t (lo+1) (hi-1)

theorem predict_exact (time : Nat) (lo hi : Int) :
    predict time lo hi = run time empty (interval lo hi) := by
  cases time with
  | zero => rfl
  | succ t =>
    change accelerated t (lo+1) (hi-1) = run (t+1) empty (interval lo hi)
    rw [accelerated_exact,show t+1 = 1+t by omega,run_add,first_interval]

theorem physical_predict (high : Bool) (grid : Config) (column lo hi : Int)
    (blankRight : ∀ p, column+1 < p.1 → grid p = false)
    (blankWest : ∀ y, grid (column,y) = false)
    (live : ∀ y, lo ≤ y → y ≤ hi → grid (column+1,y) = true)
    (darkLow : grid (column+1,lo-1) = false) (darkHigh : grid (column+1,hi+1) = false)
    (time : Nat) (y : Int) (whereLow : lo ≤ y) (whereHigh : y ≤ hi) (offset : Fin 2) :
    CVLab.evolve (probeRule high) time grid (column+(time : Int)+(offset.val : Int),y) =
      paired (predict time lo hi).1 (predict time lo hi).2 y offset := by
  rw [predict_exact]
  exact physical_isolateRun high grid column lo hi blankRight blankWest live darkLow darkHigh time y whereLow whereHigh offset


private def translate (delta : Int) (line : Line) : Line := fun y => line (y-delta)

private theorem run_translate (delta : Int) (west east : Line) (time : Nat) :
    run time (translate delta west) (translate delta east) =
      (translate delta (run time west east).1,translate delta (run time west east).2) := by
  have inner_moves (a b : Line) : inner (translate delta a) (translate delta b) = translate delta (inner a b) := by
    funext y
    simp only [inner,translate,show y-1-delta = y-delta-1 by omega,show y+1-delta = y-delta+1 by omega]
  have outer_moves (a : Line) : outer (translate delta a) = translate delta (outer a) := by
    funext y
    simp only [outer,translate,show y-1-delta = y-delta-1 by omega,show y+1-delta = y-delta+1 by omega]
  induction time with
  | zero => rfl
  | succ time prior => simp only [run,prior,inner_moves,outer_moves]

private theorem meet_five (lo : Int) :
    (run 4 (interval lo (lo+4)) (interval lo (lo+4))).1 (lo+2) = true := by
  have shifted : interval lo (lo+4) = translate lo (interval 0 4) := by
    funext y
    have same : (lo ≤ y ∧ y ≤ lo+4) ↔ (0 ≤ y-lo ∧ y-lo ≤ 4) := by omega
    simp only [interval,translate,same]
  rw [shifted,run_translate]
  have readAt : lo+2-lo = 2 := by omega
  change (run 4 (interval 0 4) (interval 0 4)).1 (lo+2-lo) = true
  rw [readAt]
  decide +kernel

theorem halfLine_blocks (copies : Nat) (lo : Int) :
    run (4*copies) (halfLine lo) (halfLine lo) =
      (halfLine (lo+4*(copies : Int)),halfLine (lo+4*(copies : Int))) := by
  induction copies generalizing lo with
  | zero => simp [run]
  | succ copies prior =>
    rw [show 4*(copies+1) = 4+4*copies by omega,run_add,edge_period,prior]
    rw [show lo+4+4*(copies : Int) = lo+4*((copies+1 : Nat) : Int) by omega]

private theorem halfLine_first (lo : Int) :
    run 1 empty (halfLine lo) = (halfLine (lo+1),halfLine (lo+1)) := by
  change (inner (fun _ => false) (halfLine lo),outer (halfLine lo)) = _
  rw [blank_inner_first,outer_halfLine]

/-- The semi-infinite seed has an exact four-phase trajectory, whose phase
    can be selected directly at any positive time. -/
def predictHalfLine : Nat → Int → Line × Line
  | 0, lo => (empty,halfLine lo)
  | t+1, lo =>
    let boundary := lo+1+4*((t/4 : Nat) : Int)
    run (t%4) (halfLine boundary) (halfLine boundary)

theorem predictHalfLine_exact (time : Nat) (lo : Int) :
    predictHalfLine time lo = run time empty (halfLine lo) := by
  cases time with
  | zero => rfl
  | succ t =>
    have timeSplit : t+1 = 1+(4*(t/4)+t%4) := by omega
    have projected := run_add 1 (4*(t/4)+t%4) empty (halfLine lo)
    rw [← timeSplit,halfLine_first] at projected
    change run (t+1) empty (halfLine lo) = run (4*(t/4)+t%4) (halfLine (lo+1)) (halfLine (lo+1)) at projected
    rw [run_add (4*(t/4)) (t%4),halfLine_blocks] at projected
    exact projected.symm

private theorem halfLine_phaseZero (copies : Nat) (lo : Int) :
    run (4*copies+1) empty (halfLine lo) =
      (halfLine (lo+1+4*(copies : Int)),halfLine (lo+1+4*(copies : Int))) := by
  rw [show 4*copies+1 = 1+4*copies by omega,run_add,halfLine_first,halfLine_blocks]

/-- When the shrunken input has at most four rows, the next four generations
    are enough to clear it. This makes length seven minimal in the example below
    at generation five, with the initial west blank. -/
theorem short_seed_dead_at_five (lo hi : Int) (small : hi < lo+6) :
    run 5 empty (interval lo hi) = (empty,empty) := by
  rw [show 5 = 1+4 by decide,run_add,first_interval]
  exact interval_dead (lo+1) (hi-1) 4 4 (by omega) (by decide)

/-- In arbitrarily long intervals, contact of the two ends can leave a live
    middle cell after both extrapolated half-line responses are dark there. -/
theorem contact_after_blocks (copies : Nat) (lo : Int) :
    let hi := lo+8*(copies : Int)+6
    let middle := lo+4*(copies : Int)+3
    let time := 4*copies+5
    (run time empty (interval lo hi)).1 middle = true ∧
      (run time empty (halfLine lo)).1 middle = false ∧
      (run time empty (upperHalfLine hi)).1 middle = false := by
  dsimp only
  have timeSplit : 4*copies+5 = 1+(4*copies+4) := by omega
  have left : lo+1+4*(copies : Int) = lo+4*(copies : Int)+1 := by omega
  have width : lo+8*(copies : Int)+6-1-4*(copies : Int) = lo+4*(copies : Int)+1+4 := by omega
  have pin : lo+4*(copies : Int)+3 = lo+4*(copies : Int)+1+2 := by omega
  have liveHere :
      (run (4*copies+5) empty (interval lo (lo+8*(copies : Int)+6))).1
          (lo+4*(copies : Int)+3) = true := by
    rw [timeSplit,run_add,first_interval,run_add,interval_blocks _ _ _ (by omega),left,width,pin]
    exact meet_five _
  refine ⟨liveHere,?_,?_⟩
  · rw [show 4*copies+5 = 4*(copies+1)+1 by omega,halfLine_phaseZero]
    exact decide_eq_false (by omega)
  · have emptyReflected : empty = reflect empty := rfl
    rw [upperHalfLine,emptyReflected,run_reflect,show 4*copies+5 = 4*(copies+1)+1 by omega,halfLine_phaseZero]
    exact decide_eq_false (by omega)

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns
