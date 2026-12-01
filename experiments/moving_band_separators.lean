import CVLab.MovingBandSeparatorExamples

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut (MovingBand)
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand

private def randomBits : Nat → Nat → List Bool
  | 0, _ => []
  | count+1, word =>
    let next := (1664525*word+1013904223) % 4294967296
    (next/65536%4 < 2) :: randomBits count next

private def bandAt (width seed : Nat) (cut : Int) : MovingBand width :=
  let bits := (randomBits ((width+1)*13) seed).toArray
  fun y x =>
    if cut-6 ≤ y ∧ y ≤ cut+6 then
      let row := (y-(cut-6)).toNat
      if y = cut && seed%7 ≠ 0 then false
      else bits[row*(width+1)+x.val]?.getD false
    else false

private def widthThree : MovingBand 3 := fun y x =>
  [(1,3),(2,-4),(2,-1),(2,1),(2,5),(3,-3),(3,-2),(3,-1),
    (3,1),(3,2),(3,3),(3,5)].contains (x.val,y)

private def survives (rule : Rule) (band : MovingBand width) (horizon : Nat) : Bool :=
  (List.range (horizon+1)).all fun time =>
    (List.range (width+1)).all fun col => !(band.run rule time).read col 0

#guard survives life delayedSeparatorFailure 2
#guard survives highLife delayedSeparatorFailure 2
#guard !(delayedSeparatorFailure.checkSeparator life 0)
#guard !(delayedSeparatorFailure.checkSeparator highLife 0)
#guard survives life widthThree 4
#guard !(widthThree.checkSeparator life 0)
#guard (show MovingBand 9 from fun _ _ => false).checkSeparator highLife (-2000000000000)

def main : IO Unit := do
  for i in List.range 128 do
    let seed := i+1
    let width := seed%6
    let cut : Int := (seed : Int)-70
    let band := bandAt width seed cut
    let result := [band.checkSeparator life cut,band.checkSeparator highLife cut]
    IO.println (String.mk (result.map fun dark => if dark then '1' else '0'))
