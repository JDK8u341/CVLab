import CVLab.MovingBandBitSeam
import CVLab.MovingBandLateSeams

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut (MovingBand)
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand

private def emptyCost (rule : Rule) (width : Nat) : Bool × Nat × Nat × Nat :=
  let empty : MovingBand width := fun _ _ => false
  let cache := makeCompactSeamProfile rule empty 1000000000000
  let compared := cache.compare rule cache
  let birth := cache.compareBirth rule cache
  (compared.accepted && birth.accepted,compared.checks,birth.checks,cache.payloadBytes)

#guard emptyCost life 0 == (true,0,0,0)
#guard emptyCost life 1 == (true,2,1,2)
#guard emptyCost highLife 2 == (true,7,4,7)
#guard emptyCost life 8 == (true,79,64,79)
#guard emptyCost highLife 32 == (true,1087,1024,1087)

private def refusesWithoutReads (rule : Rule) : Bool :=
  let live : MovingBand 5 := fun y x => y == 0 && x.val == 0
  let empty : MovingBand 5 := fun _ _ => false
  let a := makeCompactSeamProfile rule live 0
  let b := makeCompactSeamProfile rule empty 0
  let report := a.compare rule b
  let birth := a.compareBirth rule b
  !report.accepted && report.checks == 0 && !birth.accepted && birth.checks == 0

#guard refusesWithoutReads life && refusesWithoutReads highLife

private def catchesLate (rule : Rule) (k : Nat) : Bool :=
  let a := makeCompactSeamProfile rule (lateLow k) 0
  let b := makeCompactSeamProfile rule (lateHigh k) 0
  let result := a.compare rule b
  let birth := a.compareBirth rule b
  a.quiet && b.quiet && !result.accepted && result.checks > 0 &&
    result.checks ≤ directionalEntries (2*k+1) &&
    result.accepted == checkPair rule 0 (lateLow k) (lateHigh k) &&
    birth.accepted == result.accepted && birth.checks > 0 && birth.checks ≤ (2*k+1)^2

#guard (List.range 12).all (catchesLate life)
#guard (List.range 12).all (catchesLate highLife)

private def lane (position : Nat) (count : Fin 4) (i : Fin 75) : Fin 4 :=
  if i.val == position then count else 0

private def pulse (high : Bool) (position : Nat) (a b : Fin 4) : Bool :=
  PackedCounts.acceptBlocks (n := 75) high (PackedCounts.blocks (lane position a))
    (PackedCounts.blocks (lane position b))

#guard [63,64,74].all fun i => !(pulse false i 1 2) && pulse false i 3 3 && !(pulse true i 3 3)
#guard pulse true 75 3 3

private def reusePacked (high : Bool) : Bool :=
  let empty : MovingBand 32 := fun _ _ => false
  let a := prepareBirthSide high (lateLow 5) 0 false
  let test (b : MovingBand 11) := a.data.accept high (prepareBirthSide high b 0 true).data
  let clean : MovingBand 11 := fun _ _ => false
  let wide := prepareBirthSide high empty (-1000000000000) false
  let mate := prepareBirthSide high empty (-1000000000000) true
  a.data.blocks.toArray.size == 2 && test clean && !(test (lateHigh 5)) &&
    wide.data.blocks.toArray.size == 16 && wide.data.accept high mate.data

#guard reusePacked false && reusePacked true
