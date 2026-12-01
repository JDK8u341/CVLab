import CVLab.MovingBandSeamCapacity
import CVLab.MovingBandLateSeams

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut (MovingBand)
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand

private def printBits (bits : List Bool) : String :=
  String.mk (bits.map fun bit => if bit then '1' else '0')

private def bitReplies (rule : Rule) (m : Nat) : List Bool :=
  let width := 3*m-1
  (List.range (2^m)).flatMap fun word =>
    let lower := bitDonor width word.testBit
    (List.range m).map fun i => checkPair rule 0 lower (bitTest width i)

private def lateTrace (rule : Rule) (k : Nat) : List Bool :=
  let low := lateLow k
  let high := lateHigh k
  let band := stitch 0 low high
  let time := k+1
  let layers := trace rule 1 time (sample band (1+2*time) (-(time : Int)))
  [low.checkSeparator rule 0,high.checkSeparator rule 0,checkPair rule 0 low high] ++
    (List.finRange (time+1)).map fun t =>
      (List.finRange (2*k+1+1)).any fun x => (layer layers t)[0][x.val]

#guard lateTrace life 11 == [true,true,false] ++ List.replicate 12 false ++ [true]
#guard lateTrace highLife 11 == [true,true,false] ++ List.replicate 12 false ++ [true]

def main : IO Unit := do
  for i in List.range 5 do
    IO.println (printBits (bitReplies life (i+1)))
    IO.println (printBits (bitReplies highLife (i+1)))
  for k in List.range 12 do
    IO.println (printBits (lateTrace life k))
    IO.println (printBits (lateTrace highLife k))
