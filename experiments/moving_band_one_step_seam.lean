import CVLab.MovingBandOneStepExamples

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand.OneStepSeam

private def word (width number : Nat) (x : Nat) : Bool :=
  x ≤ width && number.testBit x

private def legal (width number : Nat) : Bool :=
  (List.range (width+1)).all fun x =>
    decide (tripleCount (word width number x) (word width number (x+1)) (word width number (x+2)) ≤ 2)

private def regression (width a b : Nat) : IO Unit := do
  let codeA := contextCode width (word width a)
  let codeB := contextCode width (word width b)
  let same := codeA == codeB
  match distinguish width (word width a) (word width b) with
  | none =>
    unless same do
      throw (IO.userError "Canonical codes disagree for equivalent donors")
    IO.println s!"{width},{a},{b},-"
  | some (side,bits) =>
    unless bits.length == width+3 && !(bits.getD (width+1) true) && !(bits.getD (width+2) true) do
      throw (IO.userError "Invalid padding")
    let readProbe := (bits.toArray[·]?.getD false)
    unless !same && contextAccept codeA readProbe == side && contextAccept codeB readProbe == !side do
      throw (IO.userError "Canonical codes disagree with the distinguishing row")
    let probe := String.mk ((bits.take (width+1)).map fun bit => if bit then '1' else '0')
    IO.println s!"{width},{a},{b},{if side then 1 else 0},{probe}"

def main : IO Unit := do
  for width in List.range' 1 6 do
    let words := (List.range (2^(width+1))).filter (legal width)
    for a in words do
      for b in words do
        if width < 4 || (a*59+b*71) % 67 == 0 then
          regression width a b
  regression 7 35 37
  regression 7 49 50
