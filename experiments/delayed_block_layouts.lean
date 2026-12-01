import CVLab.DelayedBlockExpressions
import CVLab.DelayedBlockSpacing

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Expressions

private def empty : Glyph := ⟨false,false⟩
private def low : Glyph := ⟨true,false⟩
private def up : Glyph := ⟨false,true⟩
private def both : Glyph := ⟨true,true⟩

private def casesToTest : List Layout :=
  [.finite (-3) #[both,low,up,empty,both],.periodic #[both,low,up,empty] (by decide),
   .finite 0 #[]]

private def samples (high : Bool) : List Point :=
  let gap := bandWidth high+2
  (List.range (6*gap+8)).flatMap fun col : Nat =>
    (List.range 14).map fun row : Nat => ((col : Int)-3*(gap : Int)-3,(row : Int)-5)

private def printBits (bits : List Bool) : String :=
  String.mk (bits.map fun bit => if bit then '1' else '0')

private def distant (high : Bool) : List Bool :=
  let stride := IndexedStrips.stride (bandWidth high)
  let a : Point := (-1000000000000*stride-2,4)
  let b : Point := (1000000000000*stride,0)
  let layout := Layout.periodic #[both] (by decide)
  (queryPair layout 1000000000000001 a b).eval (interpret high) .nil

#guard distant false == [false,false]
#guard distant true == [true,false]

def main : IO Unit := do
  for high in [false,true] do
    let atlas := Atlas.build high
    let sites := samples high
    for layout in casesToTest do
      for t in List.range 45 do
        let state := (State.initial high layout).advance t
        IO.println (printBits (state.readWindow atlas sites))
