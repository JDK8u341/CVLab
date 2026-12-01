import CVLab.DelayedBlockSpacing
import CVLab.DelayedBlockRows
import CVLab.PackedPairReplay

namespace CVLab.DelayedBlocks.Dense

def dx (high : Bool) : Nat := if high then 13 else 11

def dy (high : Bool) : Nat := if high then 11 else 12

def horizontal (high : Bool) (a b : Glyph) : Bool :=
  !(b.below && b.above && a.above && (a.below == high))

def vertical (high : Bool) (a b : Glyph) : Bool :=
  high || !(a.below && a.above && b.below && !b.above)

def frame (high : Bool) (t : Nat) (glyph : Glyph) : Config :=
  evolve (rule high) t glyph.seed

private theorem pair_forever (high : Bool) (a b : Glyph) (d : Point)
    (early : ∀ t < settles high+2, PlanarRaster.PairStep (rule high)
      (frame high t a) (shift d (frame high t b))) (t : Nat) :
    PlanarRaster.PairStep (rule high) (frame high t a) (shift d (frame high t b)) := by
  by_cases first : t < settles high+2
  · exact early t first
  · unfold frame
    rw [a.evolve_tail_phase high t (by omega),b.evolve_tail_phase high t (by omega)]
    exact early _ (by omega)

private def columnBox : PlanarRaster := ⟨(-8,-6),32,16⟩
private def rowBox : PlanarRaster := ⟨(-8,-6),19,28⟩

set_option maxHeartbeats 30000000 in
private theorem horizontalChecked (high : Bool) (a b : Glyph) (ok : horizontal high a b = true) :
    columnBox.checksPairSteps high (settles high+2) a.cells (translatedCells (dx high) b) = true := by
  obtain ⟨a₁,a₂⟩ := a
  obtain ⟨b₁,b₂⟩ := b
  cases high <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [horizontal] at ok <;> decide +kernel

set_option maxHeartbeats 18000000 in
private theorem verticalChecked (a b : Glyph) (ok : vertical false a b = true) :
    rowBox.checksPairSteps false (settles false+2) a.cells (shiftedRowCells (dy false) b) = true := by
  obtain ⟨a₁,a₂⟩ := a
  obtain ⟨b₁,b₂⟩ := b
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [vertical] at ok <;> decide +kernel

theorem horizontal_step (high : Bool) (a b : Glyph) (ok : horizontal high a b = true) (t : Nat) :
    PlanarRaster.PairStep (rule high) (frame high t a) (shift ((dx high : Int),0) (frame high t b)) := by
  apply pair_forever
  intro time bound
  have pass := PlanarRaster.checksPairSteps_sound (horizontalChecked high a b ok) time bound
  have translated : finitePattern (translatedCells (dx high) b) = shift ((dx high : Int),0) b.seed :=
    translate_finitePattern b.cells _
  rw [translated,evolve_shift] at pass
  exact pass

theorem vertical_step (high : Bool) (a b : Glyph) (ok : vertical high a b = true) (t : Nat) :
    PlanarRaster.PairStep (rule high) (frame high t a) (shift (0,(dy high : Int)) (frame high t b)) := by
  cases high
  · apply pair_forever
    intro time bound
    have pass := PlanarRaster.checksPairSteps_sound (verticalChecked a b ok) time bound
    rw [shiftedRowCells_exact,evolve_shift] at pass
    exact pass
  · exact high_pair_step a b t

def horizontalTime (high : Bool) : Nat := if high then 24 else 22
def horizontalSite (high : Bool) : Point := if high then (6,0) else (4,2)
def verticalTime : Nat := 25
def verticalSite : Point := (0,8)

/-- A bad edge disagrees in one step of the independently evolved inputs. -/
def ConflictAt (high : Bool) (d : Point) (a b : Glyph) (t : Nat) (p : Point) : Prop :=
  step (rule high) (configOr (frame high t a) (shift d (frame high t b))) p ≠
    configOr (step (rule high) (frame high t a)) (step (rule high) (shift d (frame high t b))) p

theorem horizontal_conflict (high : Bool) (a b : Glyph) (bad : horizontal high a b = false) :
    ConflictAt high ((dx high : Int),0) a b (horizontalTime high) (horizontalSite high) := by
  have tested : columnBox.checksPairConflict high (horizontalTime high) a.cells
      (translatedCells (dx high) b) (horizontalSite high) = true := by
    obtain ⟨a₁,a₂⟩ := a
    obtain ⟨b₁,b₂⟩ := b
    cases high <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      simp [horizontal] at bad <;> decide +kernel
  have check := PlanarRaster.checksPairConflict_sound tested
  have translated : finitePattern (translatedCells (dx high) b) = shift ((dx high : Int),0) b.seed :=
    translate_finitePattern b.cells _
  simp only [translated,evolve_shift] at check
  exact check

theorem vertical_conflict (high : Bool) (a b : Glyph) (bad : vertical high a b = false) :
    ConflictAt high (0,(dy high : Int)) a b verticalTime verticalSite := by
  cases high
  · have tested : rowBox.checksPairConflict false verticalTime a.cells
        (shiftedRowCells (dy false) b) verticalSite = true := by
      obtain ⟨a₁,a₂⟩ := a
      obtain ⟨b₁,b₂⟩ := b
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [vertical] at bad <;> decide +kernel
    have check := PlanarRaster.checksPairConflict_sound tested
    simp only [shiftedRowCells_exact,evolve_shift] at check
    exact check
  · contradiction

end CVLab.DelayedBlocks.Dense
