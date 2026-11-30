import CVLab.FiveInputStoppedRelay

namespace CVLab.ParallelFiveInputSources
open GuardedGliderOutput FiveInputStoppedRelay

private def sourceA := FiveInput.stoppedInitial 128 [] true false false false false
private def sourceB := FiveInput.stoppedInitial 128 [] false false false false true
private def shiftB : Point := (263,237)
private def site : Point := (256,249)

private def viewA (time : Nat) := queryAt true 128 [] true false false false false time
private def viewB (time : Nat) := shift shiftB (queryAt true 128 [] false false false false true time)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem highLifeSlice :
    step highLife (configOr (viewA 16) (viewB 16)) site = true ∧
      viewA 17 site = false ∧ viewB 17 site = false := by
  decide +kernel

/-- A transverse stride of 26 does not keep these two HighLife sources
    independent. The local contradiction is between generations 16 and 17. -/
theorem stride26_mixes_highLife :
    let first := FiveInput.stoppedInitial 128 [] true false false false false
    let second := shift (263,237) (FiveInput.stoppedInitial 128 [] false false false false true)
    ¬ ∀ time, evolve highLife time (configOr first second) =
      configOr (evolve highLife time first) (evolve highLife time second) := by
  change ¬ ∀ time, evolve highLife time (configOr sourceA (shift shiftB sourceB)) =
    configOr (evolve highLife time sourceA) (evolve highLife time (shift shiftB sourceB))
  intro independent
  have aTrace (time : Nat) : evolve highLife time sourceA = viewA time :=
    queryAt_exact true 128 [] true false false false false (by decide) time
  have bTrace (time : Nat) : evolve highLife time (shift shiftB sourceB) = viewB time := by
    have trace : evolve highLife time sourceB = queryAt true 128 [] false false false false true time :=
      queryAt_exact true 128 [] false false false false true (by decide) time
    exact (evolve_shift highLife time sourceB shiftB).trans (congrArg (shift shiftB) trace)
  have agreement := congrFun (independent 17) site
  change step highLife (evolve highLife 16 (configOr sourceA (shift shiftB sourceB))) site = _ at agreement
  rw [independent 16,aTrace,bTrace,highLifeSlice.1,aTrace,bTrace] at agreement
  simp [configOr,highLifeSlice.2.1,highLifeSlice.2.2] at agreement

end CVLab.ParallelFiveInputSources
