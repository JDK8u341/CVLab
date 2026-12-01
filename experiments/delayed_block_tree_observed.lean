import CVLab.DelayedBlockTreeObserved

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open CVLab.DelayedBlocks.Dense.Named.TreeEncoding
open CVLab.NamedTreeCounts (Counted)

private def chain : Nat → Shape
  | 0 => .empty
  | n+1 => .branch (chain n) .empty

private def shapes : List Shape :=
  [.empty,.star 4,chain 4,.branch (.star 2) (.star 1),
   .branch (.star 2) (.branch (.star 2) .empty)]

private def late : Nat := 1000000000000001

private def scenarios (high : Bool) (vertices : List Point) (edges : Nat) : List (List Observation) :=
  let root := vertices.headD (1,0)
  let rootOn : Observation := ⟨2,root,true⟩
  let rootOff : Observation := ⟨2,root,false⟩
  let basic := [[],[rootOn],[rootOff],[⟨late,(-900,-900),true⟩],[⟨late,(-900,-900),false⟩],
    [rootOn,rootOff],[rootOn,rootOn]]
  match vertices with
  | _::child::_ =>
    let childOn : Observation := ⟨2,child,true⟩
    let rootSeed : Observation := ⟨0,(if high then 0 else 11,-2),true⟩
    let common := [[rootOn,childOn],[childOn],[rootSeed],[rootSeed,rootOff]]
    if high then basic ++ common
    else
      let laterUp : Observation := ⟨late,(0,2),true⟩
      let down : Observation := ⟨0,(0,(36*edges+12 : Nat)-2),true⟩
      basic ++ common ++ [[laterUp],[down],[laterUp,down],[rootOff,down]]
  | _ => basic

private def showBits (bits : List Bool) : String :=
  String.mk (bits.map fun b => if b then '1' else '0')

private def emit {A : Type} {problem : Problem n} {high : Bool} (catalog : Counted A)
    (program : A → Program problem high) (atlas : Atlas high) (requests : List Observation)
    (vertices aux : List Point) : IO Unit := do
  let first := catalog.first?
  unless first.isSome == (catalog.count > 0) do
    throw (IO.userError "first witness disagrees with count")
  IO.println catalog.count
  for k in List.finRange catalog.count do
    let witness := catalog.code.unrank k
    let p := program witness
    unless catalog.code.rank witness == k do
      throw (IO.userError "conditional rank differs after unrank")
    unless requests.all (fun obs => p.readWindow atlas obs.time [obs.site] == [obs.value]) do
      throw (IO.userError "conditional witness fails an observation in readWindow")
    IO.println (showBits (p.readWindow atlas 2 vertices ++ p.readWindow atlas 0 aux))

def main : IO Unit := do
  let atlasHigh := Atlas.build true
  let atlasLife := Atlas.build false
  for f in shapes do
    let es := f.edges
    let names := List.finRange (f.size+1)
    let highSites := names.map fun i => outputSite true (IndependentEncoding.address es.toList i)
    let lifeSites := names.map fun i => outputSite false (LifeIndependent.address es i)
    let auxSites := (List.finRange es.size).map fun i => ((0,(36*i.val : Nat)+2) : Point)
    for requests in scenarios true highSites es.size do
      emit (highObserved f atlasHigh requests) Subtype.val atlasHigh requests highSites []
    for requests in scenarios false lifeSites es.size do
      emit (lifeObserved f atlasLife requests) Subtype.val atlasLife requests lifeSites auxSites
      emit (canonicalObserved f atlasLife requests) (fun p => p.val.val) atlasLife requests lifeSites auxSites

  let m := 4096
  let f := Shape.star m
  let es := f.edges
  let lifeRootOff : Observation := ⟨2,outputSite false (LifeIndependent.address es 0),false⟩
  let laterUp : Observation := ⟨late,(0,2),true⟩
  let down : Observation := ⟨0,(0,(36*m+12 : Nat)-2),true⟩
  let rawUp := (lifeObserved f atlasLife [laterUp]).count
  let visibleUp := (canonicalObserved f atlasLife [laterUp]).count
  let rawDown := (lifeObserved f atlasLife [lifeRootOff,down]).count
  let visibleDown := (canonicalObserved f atlasLife [lifeRootOff,down]).count
  let conflict := (lifeObserved f atlasLife [laterUp,down]).count
  IO.println rawUp
  IO.println visibleUp
  IO.println rawDown
  IO.println visibleDown
  IO.println conflict
