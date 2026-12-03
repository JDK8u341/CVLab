import CVLab.DelayedBlockRectangleRuleCapacity
import CVLab.DelayedBlockRectangleStream

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open LifeHistory LifeHistory.RectangleCover

private abbrev Index := Fin 8

-- Names 0 and 2 select distinct intermediate names. They both reach 6 through
-- separate continuations; names 4 and 0 distinguish the two source choices.
private def expression (chosen : List Index) : Expr [] (.axis 8) :=
  let seed : Slice 8 := ⟨chosen.flatMap fun i => (singleton i).runs⟩
  let shared := ofArcs ([(0,1),(2,3)] : BooleanMatrix.Arcs 8 8)
  let left := ofArcs ([(1,4),(3,6),(0,7)] : BooleanMatrix.Arcs 8 8)
  let right := ofArcs ([(1,6),(3,0),(2,7)] : BooleanMatrix.Arcs 8 8)
  branches seed shared left right

private def origin (high : Bool) (row col : Int) : Point :=
  IndexedStrips.Tight2.translation (dx high) (dy high) (row,col)

-- Independently assemble the expected finite initial grid from its literal
-- four horizontal live cells per selected output name.
private def expectedSeed (high : Bool) (names : List Index) : Config :=
  let start : List Point := [(0,2),(1,2),(2,2),(3,2)]
  finitePattern (names.flatMap fun i => start.map fun pt => add pt (origin high (3*(i.val : Int)) 0))

private def earlySites (high : Bool) : List Point :=
  let offsets : List Point := [(-1,1),(0,2),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,2),(4,2)]
  let inside := (List.finRange 8).flatMap fun i => offsets.map fun pt => add pt (origin high (3*(i.val : Int)) 0)
  inside ++ [add (0,2) (origin high 1 0), add (0,2) (origin high 0 1), (-120,30)]

private def runRule (high : Bool) (atlas : Atlas high) : IO Unit := do
  let cases : List (List Index × List Index) := [([],[]),([0],[4,6]),([2],[0,6]),([0,2,0],[0,4,6])]
  let sites := earlySites high
  let mut early := 0
  let mut late := 0
  for (inputs,outputs) in cases do
    let scene := Scene.mk (expression inputs) 0
    let axis := (Stream.evalAxis scene.expr).val
    let word := RuleCapacity.pack (member axis)
    let direct := expectedSeed high outputs
    unless (List.finRange 8).all (fun i => member axis i == outputs.contains i) do
      throw (IO.userError s!"wrong shared-branch identities {inputs}")
    for t in [:4] do
      let s := scene.advance t
      let reference := sites.map (evolve (rule high) t direct)
      unless s.windowRule atlas sites == reference && Stream.windowFor atlas s sites == reference &&
          Stream.windowDirect high s sites == reference && sites.map (RuleCapacity.readWord high word t) == reference &&
          sites.map (RuleCapacity.readClock high (RuleCapacity.clockLabel word t)) == reference do
        throw (IO.userError s!"early reference mismatch for rule {high}, input {inputs}, generation {t}")
      early := early + sites.length
    for t in [10^15+1,10^30+2,10^30+3] do
      let points := (List.finRange 8).flatMap fun i =>
        let row := 3*(i.val : Int)
        [markerSite high t i,add (localMarker t) (origin high (row+1) 0),add (localMarker t) (origin high row 1)]
      let expected := (List.finRange 8).flatMap fun i => [outputs.contains i,false,false]
      let s := scene.advance t
      unless s.windowRule atlas points == expected && Stream.windowFor atlas s points == expected &&
          Stream.windowDirect high s points == expected &&
          points.map (RuleCapacity.readClock high (RuleCapacity.clockLabel word t)) == expected do
        throw (IO.userError s!"late name or adjacent blank mismatch for rule {high}, input {inputs}, generation {t}")
      late := late + points.length
  let name := if high then "HighLife" else "Life"
  IO.println s!"{name}: {early} cell-evolution comparisons, {late} late marker/adjacent blank comparisons"

-- Exercise both round trips, including the single label of a zero-name layout.
private def checkLabels (n : Nat) : IO Unit := do
  for w in List.finRange (2^n) do
    unless RuleCapacity.pack (member (RuleCapacity.wordSlice w)) == w do
      throw (IO.userError s!"word round trip failed at {n}, {w}")
  for c in List.finRange (RuleCapacity.clockClasses n) do
    unless RuleCapacity.clockLabel (RuleCapacity.labelWord c) (RuleCapacity.labelTime c) == c do
      throw (IO.userError s!"clock label round trip failed at {n}, {c}")

def main : IO Unit := do
  runRule false (Atlas.build false)
  runRule true (Atlas.build true)
  for n in [0,1,5] do checkLabels n
  IO.println "round trips for 35 words and 99 clock labels across 0, 1 and 5 names"
