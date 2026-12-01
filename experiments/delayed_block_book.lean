import CVLab.DelayedBlockBookPrograms

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding
open CVLab.NamedTreeCounts (Counted)

private def times : List Nat := [0,2,25,1000000000000001]

private def showBits (bits : List Bool) : String :=
  String.mk (bits.map fun b => if b then '1' else '0')

private def emit {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (catalog : Counted W) (atlas : Atlas high)
    (vertices aux probes : List Point) : IO Unit := do
  IO.println catalog.count
  for k in List.finRange catalog.count do
    let witness := catalog.code.unrank k
    unless catalog.code.rank witness == k do
      throw (IO.userError "graph program did not round-trip")
    let p := physical witness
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
  let high := highCatalog shape
  let life := lifeCatalog shape
  unless high.count == Book.count false pages copies && life.count == Book.count true pages copies do
    throw (IO.userError "the compact count disagrees with the graph catalogue")
  IO.println s!"{pages} {copies}"
  emit id high highAtlas highSites [] (highSites ++ outside)
  emit id life lifeAtlas lifeSites aux (lifeSites ++ aux ++ mirror ++ outside)

def main : IO Unit := do
  let atlasHigh := Atlas.build true
  let atlasLife := Atlas.build false
  let isolated := NamedSeparatorGlue.Expression.introduce
    (.hide (.introduce (.empty : NamedSeparatorGlue.Expression 0 0 0)))
  unless (highCatalog isolated).count == 4 && (lifeCatalog isolated).count == 4 do
    throw (IO.userError "introduced isolated names must keep their separate identities")
  for pages in List.range 4 do
    for copies in List.range 3 do
      runBook pages copies atlasHigh atlasLife
  IO.println (Book.count false 4096 1)
  IO.println (Book.count true 4096 1)
  IO.println (Book.count true 4096 2)
