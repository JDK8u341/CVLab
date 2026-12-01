import CVLab.DelayedBlockBookPrograms
import CVLab.DelayedBlockInputGraph
import CVLab.NamedSeparatorWidth

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding
open CVLab.DelayedBlocks.Dense.Named.GraphEncoding (IndexMap Relabeling)
open CVLab.NamedSeparatorGlue (Expression)
open CVLab.NamedTreeCounts (Counted)

private def expression : Expression 3 2 6 := (Book.shape 2 2).introduce

-- This list is supplied independently of the decomposition.
private def target : LifeIndependent.Edges 5 :=
  #[(2,0),(0,3),(3,1),(1,0),(3,2),(0,3)]

private def vertexMap : IndexMap 5 5 :=
  ⟨#v[3,0,4,2,1],#v[1,4,3,0,2]⟩

private def edgeMap : IndexMap 6 target.size :=
  (show 6 = target.size from rfl) ▸ (⟨#v[4,0,2,3,5,1],#v[1,5,2,3,0,4]⟩ : IndexMap 6 6)

private def late : Nat := 1000000000000001

private def showBits (bits : List Bool) : String :=
  String.mk (bits.map fun b => if b then '1' else '0')

private def requests (high : Bool) (sites : Fin 5 → Point) : List (List Observation) :=
  let a : Observation := ⟨2,sites 3,true⟩
  let b : Observation := ⟨2,sites 0,true⟩
  let isolated : Observation := ⟨2,sites 4,true⟩
  let common := [[],[a],[b],[a,b],[isolated],[⟨late,(-900,-900),true⟩]]
  if high then common else
    let up : Observation := ⟨late,(0,36*5+2),true⟩
    let ownDown : Observation := ⟨0,(0,36*(6+5)+10),true⟩
    let otherDown : Observation := ⟨0,(0,36*(6+1)+10),true⟩
    common ++ [[up],[ownDown],[up,ownDown],[up,otherDown],[up,otherDown,isolated]]

private def emit {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (catalog : Counted W) (atlas : Atlas high)
    (vertices aux probes : List Point) (observations : List Observation) : IO Unit := do
  IO.println catalog.count
  unless catalog.first?.isSome == (catalog.count > 0) do
    throw (IO.userError "a rejected target catalogue produced a witness")
  for i in List.finRange catalog.count do
    let witness := catalog.code.unrank i
    let p := physical witness
    unless catalog.code.rank witness == i do
      throw (IO.userError "input witness failed a rank round trip")
    unless observations.all (fun obs => p.readWindow atlas obs.time [obs.site] == [obs.value]) do
      throw (IO.userError "target-layout observations were not preserved")
    let label := showBits (p.readWindow atlas 2 vertices ++ p.readWindow atlas 0 aux)
    let cells := [0,2,25,late].flatMap fun t => p.readWindow atlas t probes
    IO.println (label ++ " " ++ showBits cells)

private def rejectionChecks : IO Unit := do
  let mergedVertex : IndexMap 5 5 := ⟨#v[3,0,3,2,1],vertexMap.toSource⟩
  let repeated : Vector (Fin 6) 6 := #v[4,0,2,3,5,5]
  let mergedArc : IndexMap 6 target.size :=
    ⟨(show 6 = target.size from rfl) ▸ repeated,edgeMap.toSource⟩
  let wrongDirection : LifeIndependent.Edges 5 := #[(2,0),(3,0),(3,1),(1,0),(3,2),(0,3)]
  unless (verifyInput expression target mergedVertex edgeMap).isNone do
    throw (IO.userError "the isolated vertex was merged")
  unless (verifyInput expression target vertexMap mergedArc).isNone do
    throw (IO.userError "parallel edges were merged")
  unless (verifyInput expression wrongDirection vertexMap edgeMap).isNone do
    throw (IO.userError "an edge's orientation was reversed")

private def reversal (n : Nat) : IndexMap n n :=
  let indices := Vector.ofFn (fun i : Fin n => i.rev)
  ⟨indices,indices⟩

private def checkMany (pages : Nat) (atlas : Atlas false) : IO Unit := do
  let e := Book.shape pages 2
  let old := edges e
  let ports (j : Fin (2*pages+2)) : Fin (2+(pages+0)) × Fin (2+(pages+0)) :=
    let i : Fin old.size := edgeIndex e j.rev
    let edge := old[i.val]
    (edge.1.rev,edge.2.rev)
  let graph := Array.ofFn ports
  have length : graph.size = 2*pages+2 := Array.size_ofFn
  let arcs : IndexMap (2*pages+2) graph.size := length.symm ▸ reversal (2*pages+2)
  let some map := verifyInput e graph (reversal (2+(pages+0))) arcs
    | throw (IO.userError "large reverse indexing was rejected")
  unless e.width == 3 do
    throw (IO.userError "shared-edge expression should have width three")
  let up : Observation := ⟨late,(0,38),true⟩
  let otherDown : Observation := ⟨0,(0,(36*(2*pages+2)+10 : Nat)),true⟩
  let ownDown : Observation := ⟨0,(0,(36*(2*pages+3)+10 : Nat)),true⟩
  IO.println (lifeInputObserved e map atlas [up,otherDown]).count
  IO.println (lifeInputObserved e map atlas [up,ownDown]).count

def main : IO Unit := do
  rejectionChecks
  let some map := verifyInput expression target vertexMap edgeMap
    | throw (IO.userError "the declared input multigraph was rejected")
  let high := Atlas.build true
  let life := Atlas.build false
  let highSite := fun i => outputSite true (IndependentEncoding.address target.toList i)
  let lifeSite := fun i => outputSite false (LifeIndependent.address target i)
  let names := List.finRange 5
  let h := names.map highSite
  let l := names.map lifeSite
  let aux := (List.range 6).map fun i => ((0,(36*i+2 : Nat)) : Point)
  let mirrors := (List.range 6).map fun i => ((0,(36*(6+i)+10 : Nat)) : Point)
  let outside : List Point := [(-900,-900)]
  for wanted in requests true highSite do
    let ready := highInputObserved expression map high wanted
    if wanted.isEmpty && ready.count != (highInputCatalog expression map).count then
      throw (IO.userError "target HighLife count changed without observations")
    emit Subtype.val ready high h [] (h ++ outside) wanted
  for wanted in requests false lifeSite do
    let ready := lifeInputObserved expression map life wanted
    if wanted.isEmpty && ready.count != (lifeInputCatalog expression map).count then
      throw (IO.userError "target Life count changed without observations")
    emit Subtype.val ready life l aux (l ++ aux ++ mirrors ++ outside) wanted
  checkMany 512 life
