import CVLab.DelayedBlockOrbits
import CVLab.IndexedRectangles
import CVLab.AdjacentStripIndex
import CVLab.PackedPairReplay
import CVLab.SeparatedTravel

namespace CVLab.DelayedBlocks

open IndexedStrips (swapAxes InStrip)

def bandHeight (high : Bool) : Nat := if high then 10 else 11

def rowPeriod (high : Bool) : Nat := if high then 11 else 13

private def bottoms : (high : Bool) → Vector Int (settles high+1)
  | false => ⟨#[-2,-3,-2,-3,-2,-3,-2,-3,-3,-3,-3,-3,-4,-3,-2,-3,
      -2,-3,-2,-3,-2,-3,-2,-3,-2,-3,-2,-3,-2,-3,-3],rfl⟩
  | true => ⟨#[-2,-3,-2,-3,-2,-3,-2,-3,-3,-3,-3,-3,-3,-4,-4,-4,-4,-4,-4,-4,-4,-4,-4,
      -3,-2,-3,-2,-3,-2,-3,-2,-3,-2,-3,-2,-3,-2,-3,-2,-3],rfl⟩

def bottomAt (high : Bool) (time : Nat) : Int := (bottoms high).get (phase high time)

private def verticalMask (high : Bool) (t : Fin (settles high+2)) (p : Point) : Bool :=
  decide (InStrip (bandHeight high) (bottomAt high t.val) (swapAxes p))

private def soloBox : PlanarRaster := ⟨(-8,-6),19,16⟩

set_option maxHeartbeats 8000000 in
private theorem verticalPrefix (high : Bool) (glyph : Glyph) :
    soloBox.checksPhaseContained high (settles high+1) glyph.cells
      (show 0 < settles high+2 by omega) (verticalMask high) = true := by
  obtain ⟨a,b⟩ := glyph
  cases high <;> cases a <;> cases b <;> decide +kernel

private theorem prefixBound (high : Bool) (glyph : Glyph) (t : Nat) (early : t ≤ settles high+1)
    (p : Point) (lit : evolve (rule high) t glyph.seed p = true) :
    InStrip (bandHeight high) (bottomAt high t) (swapAxes p) := by
  have read := PlanarRaster.checksPhaseContained_sound (verticalPrefix high glyph) t early p lit
  change decide (InStrip (bandHeight high) (bottomAt high (t%(settles high+2))) (swapAxes p)) = true at read
  rw [Nat.mod_eq_of_lt (show t < settles high+2 by omega)] at read
  exact of_decide_eq_true read

theorem live_in_row (high : Bool) (glyph : Glyph) (t : Nat) (p : Point)
    (lit : evolve (rule high) t glyph.seed p = true) :
    InStrip (bandHeight high) (bottomAt high t) (swapAxes p) := by
  by_cases early : t ≤ settles high+1
  · exact prefixBound high glyph t early p lit
  · let cycle := settles high+(t-settles high)%2
    have late : settles high ≤ t := by omega
    have phaseEq : phase high cycle = phase high t := by
      have fits : settles high ≤ cycle := by dsimp [cycle]; omega
      apply Fin.ext
      simp [phase,Nat.min_eq_right late,Nat.min_eq_right fits]
    have also := prefixBound high glyph cycle (by dsimp [cycle]; omega) p
      (by rwa [glyph.evolve_tail_phase high t late] at lit)
    simpa only [bottomAt,phaseEq] using also

def shiftedRowCells (distance : Nat) (glyph : Glyph) : List Point :=
  glyph.cells.map (fun p => add p (0,(distance : Int)))

theorem shiftedRowCells_exact (distance : Nat) (glyph : Glyph) :
    finitePattern (shiftedRowCells distance glyph) = shift (0,(distance : Int)) glyph.seed :=
  translate_finitePattern glyph.cells _

private def pairBox : PlanarRaster := ⟨(-8,-6),19,26⟩

set_option maxHeartbeats 18000000 in
private theorem highPairChecked (lower upper : Glyph) :
    pairBox.checksPairSteps true 41 lower.cells (shiftedRowCells 11 upper) = true := by
  obtain ⟨a,b⟩ := lower
  obtain ⟨c,d⟩ := upper
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem high_pair_step (lower upper : Glyph) (t : Nat) :
    PlanarRaster.PairStep (rule true) (evolve (rule true) t lower.seed)
      (shift (0,11) (evolve (rule true) t upper.seed)) := by
  have earlySound (time : Nat) (early : time < 41) :
      PlanarRaster.PairStep (rule true) (evolve (rule true) time lower.seed)
        (shift (0,11) (evolve (rule true) time upper.seed)) := by
    have pass := PlanarRaster.checksPairSteps_sound (highPairChecked lower upper) time early
    rw [shiftedRowCells_exact,evolve_shift] at pass
    exact pass
  by_cases early : t < 41
  · exact earlySound t early
  · have late : settles true ≤ t := by change 39 ≤ t; omega
    rw [lower.evolve_tail_phase true t late,upper.evolve_tail_phase true t late]
    exact earlySound _ (by change 39+(t-39)%2 < 41; omega)

/-- At spacing eleven both blocks contribute to a single Moore stencil. -/
theorem high_row_mixed_stencil :
    ∃ a b : Glyph, ¬ StencilSeparate (evolve (rule true) 22 a.seed)
      (shift (0,11) (evolve (rule true) 22 b.seed)) := by
  let joint : Glyph := ⟨true,true⟩
  have left : soloBox.checksReading true 22 joint.cells (-1,5) true = true := by decide +kernel
  have right : soloBox.checksReading true 22 joint.cells (-1,-4) true = true := by decide +kernel
  refine ⟨joint,joint,fun apart => apart (-1,5) (-1,7) ?_ ?_ (by decide)⟩
  · exact PlanarRaster.checksReading_sound left
  · exact PlanarRaster.checksReading_sound right

theorem separated_row_pair_step (high : Bool) (distance : Nat) (safe : bandHeight high+2 ≤ distance)
    (lower upper : Glyph) (t : Nat) :
    PlanarRaster.PairStep (rule high) (evolve (rule high) t lower.seed)
      (shift (0,(distance : Int)) (evolve (rule high) t upper.seed)) := by
  apply step_configOr_of_separate (quiescent high)
  intro p q left right near
  have top := (live_in_row high lower t p left).2
  have bot := (live_in_row high upper t (sub q (0,(distance : Int))) right).1
  change p.2 < bottomAt high t + (bandHeight high : Int) at top
  change bottomAt high t ≤ q.2-(distance : Int) at bot
  omega

theorem row_pair_step (high : Bool) (distance : Nat) (safe : rowPeriod high ≤ distance)
    (lower upper : Glyph) (t : Nat) :
    PlanarRaster.PairStep (rule high) (evolve (rule high) t lower.seed)
      (shift (0,(distance : Int)) (evolve (rule high) t upper.seed)) := by
  cases high
  · exact separated_row_pair_step false distance safe lower upper t
  · by_cases exactSpacing : distance = 11
    · subst distance
      exact high_pair_step lower upper t
    · exact separated_row_pair_step true distance (by change 12 ≤ distance; change 11 ≤ distance at safe; omega)
        lower upper t

end CVLab.DelayedBlocks
