import CVLab.DelayedBlockTreeObserved
import CVLab.DelayedBlockTreeConditionAccess

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open CVLab.DelayedBlocks.Dense.Named.TreeEncoding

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

private def emit {A : Type} {problem : Problem n} {high : Bool}
    (program : A → Program problem high) (ready : OrdinalCatalog high (fun a => (program a).decode))
    (atlas : Atlas high) (requests : List Observation) (vertices aux : List Point) : IO Unit := do
  let catalog := ready.catalog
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
    unless requests.all (fun obs => ready.view.readWindow atlas k obs.time [obs.site] == [obs.value]) do
      throw (IO.userError "direct view fails an observation")
    let probes := vertices ++ aux ++ [(0,2),(0,-2),(-900,-900)]
    let times := [0,2,25,late]
    let mut result := []
    for time in times do
      let direct := ready.view.readWindow atlas k time probes
      let shared := ready.view.readWindowShared atlas k time probes
      unless direct == p.readWindow atlas time probes && direct == shared.cells do
        throw (IO.userError "direct and shared views must agree with full witness decoding")
      result := result ++ direct
    let batch := ready.view.readWindowsShared atlas k (times.map fun t => (t,probes))
    unless batch.cells == result do
      throw (IO.userError "cross-time memoization changed the reads")
    IO.println (showBits (p.readWindow atlas 2 vertices ++ p.readWindow atlas 0 aux) ++
      " " ++ showBits result)

private def checkAuxiliary {Up Down : Type} {upDecode : Up → Config} {downDecode : Down → Config}
    (rawUp : OrdinalCatalog false upDecode) (rawDown : OrdinalCatalog false downDecode)
    (atlasLife : Atlas false) (laterUp : Observation) (far lastAux : Int) (lastChild : Point) : IO Unit := do
  let probes : List Point := [(0,2),(0,-2),(0,far+2),(0,far-2)]
  if upNonempty : 0 < rawUp.catalog.count then
    let first : Fin rawUp.catalog.count := ⟨0,upNonempty⟩
    let last : Fin rawUp.catalog.count := ⟨rawUp.catalog.count-1,Nat.sub_lt upNonempty Nat.one_pos⟩
    let windows := [(0,(List.replicate 5000 probes).flatten),(25,[]),(late,List.replicate 20000 laterUp.site)]
    let expected := (List.replicate 5000 [true,false,true,false]).flatten ++ List.replicate 20000 true
    for key in [first,last] do
      let read := rawUp.view.readWindowsShared atlasLife key windows
      unless read.names == 1 && read.cells == expected do
        throw (IO.userError "queries across slots and frames must share one lookup")
    let lastSlots := [(0,[(0,lastAux+2),(0,lastAux-2)]),(2,[lastChild])]
    unless (rawUp.view.readWindowsShared atlasLife first lastSlots).cells == [false,true,false] &&
        (rawUp.view.readWindowsShared atlasLife last lastSlots).cells == [true,false,true] do
      throw (IO.userError "last-sibling reads disagree with their mixed-radix endpoints")
    if second : 1 < rawUp.catalog.count then
      unless (rawUp.view.readWindowsShared atlasLife ⟨1,second⟩ lastSlots).cells == [true,false,false] do
        throw (IO.userError "the last sibling's independent auxiliary choice was lost")
  else
    throw (IO.userError "first auxiliary up condition must have witnesses")
  if downNonempty : 0 < rawDown.catalog.count then
    let read := rawDown.view.readWindowShared atlasLife ⟨0,downNonempty⟩ 0 probes
    unless read.names == 1 && read.cells == [false,true,false,true] do
      throw (IO.userError "misread conditioned auxiliary ordinal")
  else
    throw (IO.userError "first auxiliary down condition must have witnesses")

private def checkStarIndex (m : Nat) (comparePath : Bool) : IO Unit := do
  let f := Shape.star m
  let pins : Fin (f.size+1) → Fin 2 → Bool := fun _ _ => true
  let links : EdgeTests f := fun _ _ _ _ => true
  let index := prepareIndexedCondition true f pins links
  if atEnd : m-1 < f.size then
    let endEdge : Fin f.size := ⟨m-1,atEnd⟩
    for rank in [0,1,2] do
      if inside : rank < index.catalog.count then
        let label := index.read ⟨rank,inside⟩ endEdge.succ
        let expected := if rank == 2 then (1,0) else (0,rank)
        unless (label.state.val,label.mark) == expected && label.depth == 1 do
          throw (IO.userError "last child should be one edge away with an unchanged mixed-radix digit")
    if comparePath then
      let path := prepareConditionAccess true f pins links
      if available : 1 < path.catalog.count then
        let key : Fin path.catalog.count := ⟨1,available⟩
        let vertex := path.readVertex key endEdge.succ
        let mark := path.readMark key endEdge
        unless vertex.value == 0 && mark.value == 1 && vertex.visits == m+2 && mark.visits == m+1 do
          throw (IO.userError "unexpected lookup result along the reference sibling chain")
      else
        throw (IO.userError "expected a second witness")
  else
    throw (IO.userError "expected a nonempty star")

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
      emit Subtype.val (highObservedView f atlasHigh requests) atlasHigh requests highSites []
    for requests in scenarios false lifeSites es.size do
      emit Subtype.val (lifeObservedView f atlasLife requests) atlasLife requests lifeSites auxSites
      let physical (p : {p : CanonicalProgram f // p.val.Matches requests}) : LifeProgram f := p.val.val
      emit physical (canonicalObservedView f atlasLife requests) atlasLife requests lifeSites auxSites

  let m := 4096
  let f := Shape.star m
  let es := f.edges
  let lifeRootOff : Observation := ⟨2,outputSite false (LifeIndependent.address es 0),false⟩
  let laterUp : Observation := ⟨late,(0,2),true⟩
  let down : Observation := ⟨0,(0,(36*m+12 : Nat)-2),true⟩
  let rawUp := lifeObservedView f atlasLife [laterUp]
  let visibleUp := (canonicalObserved f atlasLife [laterUp]).count
  let rawDown := lifeObservedView f atlasLife [lifeRootOff,down]
  let visibleDown := (canonicalObserved f atlasLife [lifeRootOff,down]).count
  let conflict := (lifeObserved f atlasLife [laterUp,down]).count
  IO.println rawUp.catalog.count
  IO.println visibleUp
  IO.println rawDown.catalog.count
  IO.println visibleDown
  IO.println conflict
  if lastChild : m < f.size+1 then
    let site := outputSite false (LifeIndependent.address es ⟨m,lastChild⟩)
    checkAuxiliary rawUp rawDown atlasLife laterUp (36*m+12 : Nat) (36*(m-1) : Nat) site
  else
    throw (IO.userError "expected a last child")
  checkStarIndex 256 true
  checkStarIndex 4096 false
