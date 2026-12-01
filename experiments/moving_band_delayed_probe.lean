import CVLab.MovingBandDelayedProbe

open CVLab.CausalColumnSeam.ExteriorCut.MovingBand
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand.DelayedProbe

private def printBits (bits : List Bool) : String :=
  String.mk (bits.map fun bit => if bit then '1' else '0')

private def replies (high : Bool) (m : Nat) : List Bool :=
  (List.finRange (2^(m+1))).flatMap fun word =>
    let band := decode m word
    let packed := encode m band
    (packed == word) :: (List.finRange (m+1)).flatMap fun i =>
      let above := context m i
      let joined := stitch 0 band above
      checkPair (rule high) 0 band above :: readWord m packed i ::
        (List.range 3).flatMap fun t =>
          (List.range (width m+1)).map fun x => (joined.run (rule high) t).read x 0

set_option exponentiation.threshold 8192 in
#guard readWord 4096 ⟨2^4096+1,by
  have step : 2^(4096+1) = 2^4096 * 2 := Nat.pow_succ _ _
  rw [step]
  omega⟩ ⟨4096,by decide⟩

def main : IO Unit := do
  for m in List.range 5 do
    IO.println (printBits (replies false m))
    IO.println (printBits (replies true m))
