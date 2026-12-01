import CVLab.OneColumnRunSolver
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
