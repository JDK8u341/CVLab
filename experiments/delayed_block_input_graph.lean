import CVLab.DelayedBlockBookPrograms
import CVLab.DelayedBlockBagPrograms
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

private def decomposition : BagTree 5 6 :=
  .node #[3,4,0] [5,1] (.cons (.node #[2,0,3] [4,0] .nil)
    (.cons (.node #[0,1,3] [2,3] .nil) .nil))

private def malformed : List (BagTree 5 6) :=
  [.node #[3,3,4,0] [5,1] children,
   .node #[3,4] [5,1] children,
   .node #[3,4,0] [5,5] children,
   .node #[3,4,0] [5] children,
   .node #[3,0] [5,1] children,
   .node #[3,4,0] [5,1] (.cons (.node #[] [] (.cons left .nil)) (.cons right .nil))]
where
  left := .node (n := 5) (m := 6) #[2,0,3] [4,0] .nil
  right := .node (n := 5) (m := 6) #[0,1,3] [2,3] .nil
  children := .cons left (.cons right .nil)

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
    (physical : W → Program problem high)
    (prepared : TreeEncoding.OrdinalCatalog high (fun w : W => (physical w).decode))
    (reference : Counted W) (atlas : Atlas high)
    (vertices aux probes : List Point) (observations : List Observation) : IO Bool := do
  let catalog := prepared.catalog
  IO.println catalog.count
  unless catalog.first?.isSome == (catalog.count > 0) do
    throw (IO.userError "a rejected target catalogue produced a witness")
  unless catalog.count == reference.count do
    throw (IO.userError "bag compilation and hand-written decomposition disagree on capacity")
  let mut changed := false
  for i in List.finRange catalog.count do
    let witness := catalog.code.unrank i
    let previous := reference.code.rank witness
    unless catalog.code.rank (reference.code.unrank previous) == i do
      throw (IO.userError "translation to the hand-written decomposition changed a witness")
    changed := changed || previous.val != i.val
    let p := physical witness
    unless catalog.code.rank witness == i do
      throw (IO.userError "input witness failed a rank round trip")
    unless observations.all (fun obs => p.readWindow atlas obs.time [obs.site] == [obs.value]) do
      throw (IO.userError "target-layout observations were not preserved")
    let label := showBits (p.readWindow atlas 2 vertices ++ p.readWindow atlas 0 aux)
    let windows := [0,2,25,late].map fun t => (t,probes)
    let direct := prepared.view.readWindowsShared atlas i windows
    let cells := windows.flatMap fun (t,sites) => p.readWindow atlas t sites
    unless direct.cells == cells do
      throw (IO.userError "direct ordinal windows disagree with full decoding")
    IO.println (label ++ " " ++ showBits direct.cells)
  return changed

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

private def timeProbes (read : Nat → List Bool) : IO Nat := do
  let start ← IO.monoNanosNow
  for i in [:48] do
    unless read i == [true] do
      throw (IO.userError "the benchmark probe should be lit")
  return (← IO.monoNanosNow) - start

private def checkMany (pages : Nat) (atlas : Atlas false) (benchmark : Bool := false) : IO Unit := do
  let vertex (i : Nat) (valid : i < 2+pages) := (⟨i,valid⟩ : Fin (2+pages)).rev
  let source := vertex 0 (by omega)
  let dest := vertex 1 (by omega)
  let inside (i : Fin pages) := vertex (i.val+2) (by have := i.isLt; omega)
  let ports (j : Fin (2*pages+2)) :=
    if arm : j.val < 2*pages then
      let name := inside ⟨j.val/2,by omega⟩
      if j.val % 2 == 0 then (source,name) else (name,dest)
    else (dest,source)
  let graph : LifeIndependent.Edges (2+pages) := Array.ofFn fun j => ports j.rev
  have length : graph.size = 2*pages+2 := Array.size_ofFn
  let arc (i : Nat) (valid : i < 2*pages+2) := Fin.cast length.symm (Fin.rev ⟨i,valid⟩)
  let children := (List.finRange pages).foldr (fun i rest =>
    .cons (.node #[inside i,source,dest]
      [arc (2*i.val) (by have := i.isLt; omega),arc (2*i.val+1) (by have := i.isLt; omega)] .nil) rest)
    (BagForest.nil (n := 2+pages) (m := graph.size))
  let tree := BagTree.node #[dest,source] [arc (2*pages) (by omega),arc (2*pages+1) (by omega)] children
  let some plan := compileBags graph tree
    | throw (IO.userError "the large reverse-numbered decomposition was rejected")
  unless plan.expression.width == 3 do
    throw (IO.userError "the compiled 512-page expression should have width three")
  let up : Observation := ⟨late,(0,38),true⟩
  let otherDown : Observation := ⟨0,(0,(36*(2*pages+2)+10 : Nat)),true⟩
  let ownDown : Observation := ⟨0,(0,(36*(2*pages+3)+10 : Nat)),true⟩
  let ready := plan.lifeObservedView atlas [up,otherDown]
  IO.println ready.catalog.count
  IO.println (plan.lifeObservedView atlas [up,ownDown]).catalog.count
  if positive : 0 < ready.catalog.count then
    let key (i : Nat) : Fin ready.catalog.count := ⟨ready.catalog.count-i-1,by omega⟩
    if benchmark then
      let direct ← timeProbes (fun i => ready.view.readWindow atlas (key i) late [up.site])
      let full ← timeProbes (fun i => (ready.catalog.code.unrank (key i)).val.readWindow atlas late [up.site])
      IO.println s!"{pages} pages, 48 probes, direct {direct} ns, full decoding {full} ns"
    let last := key 0
    let probes := [(late,List.replicate 4096 up.site),(0,List.replicate 4096 otherDown.site),
      (late,List.replicate 4096 up.site)]
    let read := ready.view.readWindowsShared atlas last probes
    unless read.names == 2 && read.cells.length == 12288 && read.cells.all id do
      throw (IO.userError "large input graph did not share both auxiliary names")
  else
    throw (IO.userError "separate edge observations should admit a witness")

def main (args : List String) : IO Unit := do
  let life := Atlas.build false
  if args == ["benchmark"] then
    checkMany 32 life true
    checkMany 512 life true
    return
  rejectionChecks
  for invalid in malformed do
    unless (compileBags target invalid).isNone do
      throw (IO.userError "invalid named bag data accepted")
  unless (compileBags target (.node #[] [] (.cons decomposition .nil))).isSome do
    throw (IO.userError "the compiler could not close all names below an empty root bag")
  let some compiled := compileBags target decomposition
    | throw (IO.userError "the named bag tree was rejected")
  unless compiled.expression.width == 3 && compiled.boundaryCount == 3 && compiled.privateCount == 2 do
    throw (IO.userError "bag compilation changed the separator width or number of names")
  let some map := verifyInput expression target vertexMap edgeMap
    | throw (IO.userError "the declared input multigraph was rejected")
  let high := Atlas.build true
  let highSite := fun i => outputSite true (IndependentEncoding.address target.toList i)
  let lifeSite := fun i => outputSite false (LifeIndependent.address target i)
  let names := List.finRange 5
  let h := names.map highSite
  let l := names.map lifeSite
  let aux := (List.range 6).map fun i => ((0,(36*i+2 : Nat)) : Point)
  let mirrors := (List.range 6).map fun i => ((0,(36*(6+i)+10 : Nat)) : Point)
  let outside : List Point := [(-900,-900)]
  let mut renumbered := false
  for wanted in requests true highSite do
    let ready := compiled.highObservedView high wanted
    if wanted.isEmpty && ready.catalog.count != (highInputCatalog expression map).count then
      throw (IO.userError "target HighLife count changed without observations")
    let changed ← emit Subtype.val ready (highInputObserved expression map high wanted)
      high h [] (h ++ outside) wanted
    renumbered := renumbered || changed
  for wanted in requests false lifeSite do
    let ready := compiled.lifeObservedView life wanted
    if wanted.isEmpty && ready.catalog.count != (lifeInputCatalog expression map).count then
      throw (IO.userError "target Life count changed without observations")
    let changed ← emit Subtype.val ready (lifeInputObserved expression map life wanted)
      life l aux (l ++ aux ++ mirrors ++ outside) wanted
    renumbered := renumbered || changed
  unless renumbered do
    throw (IO.userError "the fixture should exercise witnesses whose ordinal changes")
  checkMany 512 life
