import CVLab.MovingBandCompactSeam
import CVLab.MovingBandLateSeams

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut (MovingBand)
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand

private def emptyCost (rule : Rule) (width : Nat) : Bool × Nat × Nat :=
  let empty : MovingBand width := fun _ _ => false
  let cache := makeCompactSeamProfile rule empty 1000000000000
  let compared := cache.compare rule cache
  (compared.accepted,compared.checks,cache.payloadBytes)

#guard emptyCost life 0 == (true,0,0)
#guard emptyCost life 1 == (true,2,2)
#guard emptyCost highLife 2 == (true,7,7)
#guard emptyCost life 8 == (true,79,79)
#guard emptyCost highLife 32 == (true,1087,1087)

private def refusesWithoutReads (rule : Rule) : Bool :=
  let live : MovingBand 5 := fun y x => y == 0 && x.val == 0
  let empty : MovingBand 5 := fun _ _ => false
  let report := (makeCompactSeamProfile rule live 0).compare rule (makeCompactSeamProfile rule empty 0)
  !report.accepted && report.checks == 0

#guard refusesWithoutReads life && refusesWithoutReads highLife

private def catchesLate (rule : Rule) (k : Nat) : Bool :=
  let a := makeCompactSeamProfile rule (lateLow k) 0
  let b := makeCompactSeamProfile rule (lateHigh k) 0
  let result := a.compare rule b
  a.quiet && b.quiet && !result.accepted && result.checks > 0 &&
    result.checks ≤ directionalEntries (2*k+1) && result.accepted == checkPair rule 0 (lateLow k) (lateHigh k)

#guard (List.range 12).all (catchesLate life)
#guard (List.range 12).all (catchesLate highLife)
