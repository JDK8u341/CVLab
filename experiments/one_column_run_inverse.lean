import CVLab.OneColumnCompactInverse
import CVLab.OneColumnTemporalConflict
import CVLab.BlankWestSharedEast

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut
open CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns
open CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse

private def frontRequests (word : List Bool) : List Check :=
  word.map fun bit => fun seen => seen.1 == bit

private def exactPair (a b : Bool) : Check := fun observed => observed == (a,b)

#guard (solve 0 [exactPair false true,exactPair false false]) == some [true,false]
#guard !(solve 0 [exactPair true false]).isSome
#guard (solve 5 [exactPair true false]).isSome
#guard (solve 11 [exactPair true true]).isSome

#guard !(solve 2 (frontRequests (OneColumnTwoStep.SharedEast.BlankWest.obstruction 1))).isSome
#guard (solve 2 (frontRequests (OneColumnTwoStep.SharedEast.BlankWest.obstruction 1).tail)).isSome
#guard (solve 2 (frontRequests (OneColumnTwoStep.SharedEast.BlankWest.obstruction 1).dropLast)).isSome

private def joint : List Check :=
  [fun pair => pair.1 == pair.2,exactPair true false,fun pair => !(pair.1 && pair.2)]

#guard (solve 5 joint).isSome

example (high : Bool) (column origin : Int) (time : Nat) (checks : List Check)
    (seed : List Bool) (reported : solve time checks = some seed) :
    checkRows (physicalTracks high (installs column (tape (origin-(time : Int)) seed)) column time)
      origin checks = true :=
  solve_replays high column time origin checks seed reported

#guard (seen (phasePredict 4000005 0 8000006) 4000003) == (true,false)
#guard (seen (phasePredict 4000005 0 8000005) 4000003) == (false,false)
#guard (seen (phasePredict 4000005 0 8000050) 4000025) == (true,true)

#print axioms phasePredict_exact
#print axioms derives_iff_fits
#print axioms solve_physical
#print axioms solve_replays

private def compactInterval (time : Nat) (requests : List Check) : Bool :=
  match solveCompact time 0 requests with
  | some (.interval lo hi) => checkRows (phasePredict time lo hi) 0 requests
  | _ => false

#guard candidateCount 1 == 136
#guard compactInterval 4000005 [exactPair true false]
#guard !(solveCompact 4000006 0 [exactPair true true]).isSome
#guard !(solveCompact 4000005 0 [exactPair false true]).isSome
#guard (solveCompact 4000006 (-32) [exactPair false true]).isSome

example (high : Bool) (grid : Config) (column row : Int)
    (eastBlank : ∀ p, column+1 < p.1 → grid p = false)
    (westBlank : ∀ y, grid (column,y) = false)
    (lit : (physicalTracks high grid column 19).2 row = true) :
    seen (physicalTracks high grid column 8) (row+7) = (false,true) :=
  physical_forced_under_live_outer high grid column eastBlank westBlank 19 8 row (row+7) lit
    (by omega) (by omega)

#print axioms solveCompact_physical
#print axioms solveCompact_replays_planar
#print axioms physical_forced_under_live_outer

example (cycles : Nat) (row : Int) :
    ¬ ∃ east : Line, (run (4*cycles+3) empty east).2 row = true ∧
      (run (4*cycles+4) empty east).1 row = true ∧ (run (4*cycles+5) empty east).1 row = false :=
  Temporal.no_first_second_without_third cycles row

#print axioms Temporal.physical_third
#print axioms Temporal.omit_first
#print axioms Temporal.omit_second
#print axioms Temporal.omit_third

example (high : Bool) (copies : Nat) :
    PhysicalFits high 0 (17+4*copies) 0 phaseSeparator ∧
      ¬ PhysicalFits high 0 (19+4*copies) 0 phaseSeparator :=
  period_two_fails high 0 copies

#guard (solveCompact 4000017 0 phaseSeparator).isSome
#guard !(solveCompact 4000019 0 phaseSeparator).isSome

#print axioms physical_period_four
#print axioms period_two_fails
