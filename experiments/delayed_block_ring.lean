import CVLab.DelayedBlockRingObserved

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open CVLab.DelayedBlocks.Dense.Named.RingEncoding
open CVLab.NamedTreeCounts (Counted)

open CVLab.NamedBoundaryChain in
private def link := Chart.local (TreeEncoding.weight false)

-- The two free names exchange their position in the mixed-radix order.
private def leftAssoc := (link.join link).join link
private def rightAssoc := link.join (link.join link)

private def leftOne := (leftAssoc.code 0 0).unrank ⟨1,by decide +kernel⟩
private def rightOne := (rightAssoc.code 0 0).unrank ⟨1,by decide +kernel⟩

example : (leftOne.2.1.1.val,leftOne.1.val) = (1,0) := by decide +kernel
example : (rightOne.1.val,rightOne.2.2.1.val) = (0,1) := by decide +kernel
example : ((link.assocCode link link 0 0).rank ⟨1,by decide +kernel⟩).val = 2 := by decide +kernel

private def late : Nat := 1000000000000001

private def times : List Nat := [0,2,25,late]

private def showBits (bits : List Bool) : String :=
  String.mk (bits.map fun b => if b then '1' else '0')

private def casesFor (high : Bool) (m : Nat) (vertices : List Point) : List (List Observation) :=
  let root := vertices.headD (1,0)
  let last := vertices.getLastD root
  let a : Observation := ⟨2,root,true⟩
  let b : Observation := ⟨2,last,true⟩
  let outside : Observation := ⟨late,(-900,-900),true⟩
  let common := [[],[a],[b],[a,b],[outside],[a,⟨2,root,false⟩]]
  if high then common else
    let closeUp : Observation := ⟨late,(0,(36*(m-1)+2 : Nat)),true⟩
    let closeDown : Observation := ⟨0,(0,(36*(m+(m-1))+10 : Nat)),true⟩
    common ++ [[closeUp],[closeDown],[closeUp,closeDown],[a,closeUp]]

private def emit {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (catalog : Counted W) (atlas : Atlas high)
    (requests : List Observation) (vertices aux probes : List Point) : IO Unit := do
  unless catalog.first?.isSome == (catalog.count > 0) do
    throw (IO.userError "first witness does not agree with the count")
  IO.println catalog.count
  for k in List.finRange catalog.count do
    let witness := catalog.code.unrank k
    let p := physical witness
    unless catalog.code.rank witness == k do
      throw (IO.userError "a ring program did not round-trip")
    unless requests.all (fun req => p.readWindow atlas req.time [req.site] == [req.value]) do
      throw (IO.userError "a decoded ring program violates a joint observation")
    let label := showBits (p.readWindow atlas 2 vertices ++ p.readWindow atlas 0 aux)
    let points := times.flatMap fun t => p.readWindow atlas t probes
    IO.println (label ++ " " ++ showBits points)

private def runRing (n : Nat) (highAtlas : Atlas true) (lifeAtlas : Atlas false) : IO Unit := do
  let es := edges n
  let names := List.finRange (n+1)
  let highSites := names.map fun i => outputSite true (IndependentEncoding.address es.toList i)
  let lifeSites := names.map fun i => outputSite false (LifeIndependent.address es i)
  let aux := names.map fun i => ((0,(36*i.val+2 : Nat)) : Point)
  let mirror := names.map fun i => ((0,(36*((n+1)+i.val)+10 : Nat)) : Point)
  let blank := [(-900,-900)]
  for requests in casesFor true (n+1) highSites do
    let catalog := highObserved n highAtlas requests
    if requests.isEmpty then
      unless count false n == catalog.count && (highCatalog n).count == catalog.count do
        throw (IO.userError "fast and conditioned HighLife counts differ")
    emit Subtype.val catalog highAtlas requests highSites [] (highSites ++ blank)
  for requests in casesFor false (n+1) lifeSites do
    let catalog := lifeObserved n lifeAtlas requests
    if requests.isEmpty then
      unless count true n == catalog.count && (lifeCatalog n).count == catalog.count do
        throw (IO.userError "fast and conditioned Life counts differ")
    emit Subtype.val catalog lifeAtlas requests lifeSites aux (lifeSites ++ aux ++ mirror ++ blank)

private def checkLastTicket (n : Nat) (atlas : Atlas false) : IO Unit := do
  let catalog := lifeCatalog n
  if inside : 1 < catalog.count then
    let p := catalog.code.unrank ⟨1,inside⟩
    unless p.readWindow atlas 0 [(0,(36*n+2 : Nat)),(0,(36*n : Nat)-2)] == [true,false] do
      throw (IO.userError "rank one must change only the last auxiliary choice")
  else
    throw (IO.userError "expected a second ring witness")

def main (args : List String) : IO Unit := do
  let highAtlas := Atlas.build true
  let lifeAtlas := Atlas.build false
  if let some size := args.head?.bind String.toNat? then
    checkLastTicket (size-1) lifeAtlas
    return
  for n in List.range 6 do
    runRing n highAtlas lifeAtlas
  checkLastTicket 1023 lifeAtlas
  IO.println (count false 4095)
  IO.println (count true 4095)
