import CVLab.RepeatedGliderRelay

namespace CVLab.RelayReturnStop

open RepeatedGliderRelay

private abbrev rule := PlanarRaster.rasterRule

/-- A reflected diagonal eater placed behind the normalized relay contact. -/
def stopCells : List Point := diagonalEater.map fun p => (-11-p.2,-4-p.1)

def stoppedGate (payload receiver : Bool) : List Point :=
  stopCells ++ (if payload then (glider false).piece.cells else []) ++
    (if receiver then (glider true).piece.cells else [])

private def box : PlanarRaster := ⟨(-22,-15),54,49⟩

private def shiftedLead (anchor : Point) : List Point := (glider false).piece.cells.map (fun p => add p anchor)

private theorem decoded (anchor : Point) :
    finitePattern (stopCells ++ shiftedLead anchor) = configOr (finitePattern stopCells) (signal anchor) := by
  unfold signal
  rw [← translate_finitePattern]
  funext p
  apply Bool.eq_iff_iff.mpr
  simp [configOr,finitePattern,shiftedLead,List.contains_iff_mem,List.mem_append]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
private theorem checked : ∀ high : Bool,
    box.checksEvolution high 1 stopCells stopCells = true ∧
    box.checksEvolution high 71 (stoppedGate true true) (stopCells ++ shiftedLead (15,21)) = true ∧
    box.checksEvolution high 136 (stoppedGate false true) stopCells = true ∧
    box.checksEvolution high 136 (stoppedGate true false) (stopCells ++ shiftedLead (34,34)) = true := by
  decide +kernel

theorem stopStill (high : Bool) : step (rule high) (finitePattern stopCells) = finitePattern stopCells :=
  PlanarRaster.checksEvolution_sound (checked high).1

/-- A successful contact hands off the usual carrier and restores the eater. -/
theorem pass (high : Bool) :
    evolve (rule high) 71 (finitePattern (stoppedGate true true)) =
      configOr (finitePattern stopCells) (signal (15,21)) :=
  (PlanarRaster.checksEvolution_sound (checked high).2.1).trans (decoded (15,21))

/-- When the forward carrier is absent, the unused receiver is absorbed. -/
theorem absorb (high : Bool) :
    evolve (rule high) 136 (finitePattern (stoppedGate false true)) = finitePattern stopCells :=
  PlanarRaster.checksEvolution_sound (checked high).2.2.1

/-- When the receiver is absent, the original forward carrier passes the eater. -/
theorem bypass (high : Bool) :
    evolve (rule high) 136 (finitePattern (stoppedGate true false)) =
      configOr (finitePattern stopCells) (orbit false (0,0) 136) := by
  rw [PlanarRaster.checksEvolution_sound (checked high).2.2.2,decoded]
  rfl

end CVLab.RelayReturnStop
