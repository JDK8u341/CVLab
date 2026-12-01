import CVLab.DelayedGridExpressions
import CVLab.DelayedBlockRowSpacing

open CVLab CVLab.DelayedBlocks

private def low : Glyph := ⟨true,false⟩
private def up : Glyph := ⟨false,true⟩
private def both : Glyph := ⟨true,true⟩

private def finiteRow : Layout := .finite (-2) #[both,low,up,Glyph.blank,both]
private def otherRow : Layout := .finite 1 #[up,both]
private def repeatRow : Layout := .periodic #[up,both,low] (by decide)

private def layouts : List GridLayout :=
  [.finite (-2) #[finiteRow,otherRow,finiteRow],.finite 1 #[repeatRow],
   .periodic #[repeatRow,.periodic #[low,both] (by decide)] (by decide)]

private def samples (high : Bool) : List Point :=
  let dx := bandWidth high+2
  let dy := rowPeriod high
  (List.range (4*dx+7)).flatMap fun x : Nat =>
    (List.range (4*dy+11)).map fun y : Nat => ((x : Int)-2*(dx : Int)-3,(y : Int)-2*(dy : Int)-5)

private def printBits (bits : List Bool) : String :=
  String.mk (bits.map fun bit => if bit then '1' else '0')

private def sharedDistant (high : Bool) : List Bool :=
  let first : Int := -1000000000000
  let col : Int := 1000000000000
  let row := GridExpressions.rowExpr (Layout.periodic #[both] (by decide))
  let grid := GridExpressions.shareRow row first
  let sites := [tilePoint high first col (-2,4), tilePoint high (first+1) col (-2,4),
    tilePoint high (first+2) col (-2,4)]
  let query := GridExpressions.window (GridExpressions.advance grid 1000000000000002) sites
  query.eval (GridExpressions.interpret high) .nil

#guard sharedDistant false == [false,false,false]
#guard sharedDistant true == [true,true,false]

def main : IO Unit := do
  for high in [false,true] do
    let atlas := Atlas.build high
    let sites := samples high
    for layout in layouts do
      for t in List.range 45 do
        let state := (GridState.initial high layout).advance t
        IO.println (printBits (state.readWindow atlas sites))
