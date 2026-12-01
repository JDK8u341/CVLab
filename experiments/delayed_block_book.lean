import CVLab.DelayedBlockBookPrograms
import CVLab.DelayedBlockSeparatorObserved

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding
open CVLab.NamedTreeCounts (Counted)

private def times : List Nat := [0,2,25,1000000000000001]

private def showBits (bits : List Bool) : String :=
  String.mk (bits.map fun b => if b then '1' else '0')

private def scenarios (high : Bool) (pages copies : Nat) (vertices : List Point) : List (List Observation) :=
  let a := vertices.headD (1,0)
  let b := (vertices.drop 1).headD (1,0)
  let child := (vertices.drop 2).headD a
  let aOn : Observation := ⟨2,a,true⟩
  let bOn : Observation := ⟨2,b,true⟩
  let aOff : Observation := ⟨2,a,false⟩
  let childOn : Observation := ⟨2,child,true⟩
  let external : Observation := ⟨1000000000000001,(-900,-900),true⟩
  let common := [[],[aOn],[bOn],[aOn,bOn],[aOn,aOff],[aOff,childOn],[external]]
  if high || copies == 0 then common else
    let up : Observation := ⟨1000000000000001,(0,(36*(2*pages)+2 : Nat)),true⟩
    let down : Observation := ⟨0,(0,(36*(4*pages+copies)+10 : Nat)),true⟩
    let other : Observation := ⟨0,(0,(36*(4*pages+copies+1)+10 : Nat)),true⟩
    common ++ [[up],[down],[up,down]] ++ if copies > 1 then [[up,other]] else []

private def emit {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (catalog : Counted W) (atlas : Atlas high)
    (requests : List Observation) (vertices aux probes : List Point) : IO Unit := do
  unless catalog.first?.isSome == (catalog.count > 0) do
    throw (IO.userError "conditioned catalogue and first witness disagree")
  IO.println catalog.count
  for k in List.finRange catalog.count do
    let witness := catalog.code.unrank k
    unless catalog.code.rank witness == k do
      throw (IO.userError "graph program did not round-trip")
    let p := physical witness
    unless requests.all (fun req => p.readWindow atlas req.time [req.site] == [req.value]) do
      throw (IO.userError "conditioned decode disagrees with a physical read")
    let label := showBits (p.readWindow atlas 2 vertices ++ p.readWindow atlas 0 aux)
    IO.println (label ++ " " ++ showBits (times.flatMap fun t => p.readWindow atlas t probes))

private def runBook (pages copies : Nat) (highAtlas : Atlas true) (lifeAtlas : Atlas false) : IO Unit := do
  let shape := Book.shape pages copies
  let es := edges shape
  let names := List.finRange (2+(pages+0))
  let highSites := names.map fun i => outputSite true (IndependentEncoding.address es.toList i)
  let lifeSites := names.map fun i => outputSite false (LifeIndependent.address es i)
  let edgesCount := 2*pages+copies
  let aux := (List.range edgesCount).map fun i => ((0,(36*i+2 : Nat)) : Point)
  let mirror := (List.range edgesCount).map fun i => ((0,(36*(edgesCount+i)+10 : Nat)) : Point)
  let outside : List Point := [(-900,-900)]
  IO.println s!"{pages} {copies}"
  for requests in scenarios true pages copies highSites do
    let high := highObserved shape highAtlas requests
    if requests.isEmpty then
      unless high.count == Book.count false pages copies && high.count == (highCatalog shape).count do
        throw (IO.userError "unconditional HighLife count changed")
    emit Subtype.val high highAtlas requests highSites [] (highSites ++ outside)
  for requests in scenarios false pages copies lifeSites do
    let life := lifeObserved shape lifeAtlas requests
    if requests.isEmpty then
      unless life.count == Book.count true pages copies && life.count == (lifeCatalog shape).count do
        throw (IO.userError "unconditional Life count changed")
    emit Subtype.val life lifeAtlas requests lifeSites aux (lifeSites ++ aux ++ mirror ++ outside)

private def countParallel (pages : Nat) (atlas : Atlas false) : IO Unit := do
  let e := Book.shape pages 2
  let up : Observation := ⟨1000000000000001,(0,(36*(2*pages)+2 : Nat)),true⟩
  let sameDown : Observation := ⟨0,(0,(36*(4*pages+2)+10 : Nat)),true⟩
  let otherDown : Observation := ⟨0,(0,(36*(4*pages+3)+10 : Nat)),true⟩
  IO.println ((lifeObserved e atlas [up,otherDown]).count)
  IO.println ((lifeObserved e atlas [up,sameDown]).count)

def main : IO Unit := do
  let atlasHigh := Atlas.build true
  let atlasLife := Atlas.build false
  let isolated := NamedSeparatorGlue.Expression.introduce
    (.hide (.introduce (.empty : NamedSeparatorGlue.Expression 0 0 0)))
  unless (highCatalog isolated).count == 4 && (lifeCatalog isolated).count == 4 do
    throw (IO.userError "introduced isolated names must keep their separate identities")
  let es := edges isolated
  let highSite := outputSite true (IndependentEncoding.address es.toList 1)
  let lifeSite := outputSite false (LifeIndependent.address es 1)
  let highOnly := highObserved isolated atlasHigh [⟨2,highSite,true⟩]
  let lifeOnly := lifeObserved isolated atlasLife [⟨2,lifeSite,true⟩]
  unless highOnly.count == 2 && lifeOnly.count == 2 do
    throw (IO.userError "the private isolated name was not constrained by its observation")
  let highConflict := highObserved isolated atlasHigh [⟨2,highSite,true⟩,⟨2,highSite,false⟩]
  let lifeConflict := lifeObserved isolated atlasLife [⟨2,lifeSite,true⟩,⟨2,lifeSite,false⟩]
  unless highConflict.count == 0 && lifeConflict.count == 0 do
    throw (IO.userError "the private isolated name accepted conflicting observations")
  for pages in List.range 4 do
    for copies in List.range 3 do
      runBook pages copies atlasHigh atlasLife
  IO.println (Book.count false 4096 1)
  IO.println (Book.count true 4096 1)
  IO.println (Book.count true 4096 2)
  countParallel 512 atlasLife
