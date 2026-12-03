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
    (reference previous : Counted W) (atlas : Atlas high)
    (vertices aux probes : List Point) (observations : List Observation) : IO Bool := do
  let catalog := prepared.catalog
  IO.println catalog.count
  unless catalog.first?.isSome == (catalog.count > 0) do
    throw (IO.userError "a rejected target catalogue produced a witness")
  unless catalog.count == reference.count && catalog.count == previous.count do
    throw (IO.userError "bag compilation and hand-written decomposition disagree on capacity")
  let mut changed := false
  for i in List.finRange catalog.count do
    let witness := catalog.code.unrank i
    unless (previous.code.rank witness).val == i.val do
      throw (IO.userError "balanced decomposition changed an existing ordinal")
    let old := reference.code.rank witness
    unless catalog.code.rank (reference.code.unrank old) == i do
      throw (IO.userError "translation to the hand-written decomposition changed a witness")
    changed := changed || old.val != i.val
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

private def probeSample (read : Nat → List Bool) : IO (List (List Bool) × Nat) := do
  let start ← IO.monoNanosNow
  let mut result := []
  for i in [:48] do
    let values := read i
    result := values :: result
  return (result,(← IO.monoNanosNow) - start)

private def namedBook (pages : Nat) :
    (graph : LifeIndependent.Edges (2+pages)) × BagTree (2+pages) graph.size :=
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
  ⟨graph,tree⟩

private def checkMany (pages : Nat) (atlas : Atlas false) (benchmark : Bool := false) : IO Unit := do
  let ⟨graph,tree⟩ := namedBook pages
  let some plan := compileBags graph tree
    | throw (IO.userError "the large reverse-numbered decomposition was rejected")
  let some chain := compileBagsLinear graph tree
    | throw (IO.userError "the reference chain was rejected")
  unless plan.expression.width == 3 && chain.expression.width == 3 do
    throw (IO.userError "the two expressions should have width three")
  unless plan.expression.depth ≤ tree.depthBound && plan.expression.depth < chain.expression.depth do
    throw (IO.userError "the balanced expression did not shorten the longest dependency")
  (← IO.getStderr).putStrLn s!"{pages} pages, depths {plan.expression.depth} and {chain.expression.depth}"
  let up : Observation := ⟨late,(0,38),true⟩
  let otherDown : Observation := ⟨0,(0,(36*(2*pages+2)+10 : Nat)),true⟩
  let ownDown : Observation := ⟨0,(0,(36*(2*pages+3)+10 : Nat)),true⟩
  let ready := plan.lifeObservedView atlas [up,otherDown]
  let older := chain.lifeObservedView atlas [up,otherDown]
  unless ready.catalog.count == older.catalog.count do
    throw (IO.userError "balancing changed the large conditioned capacity")
  IO.println ready.catalog.count
  IO.println (plan.lifeObservedView atlas [up,ownDown]).catalog.count
  if positive : 0 < ready.catalog.count ∧ 0 < older.catalog.count then
    let key (i : Nat) : Fin ready.catalog.count := ⟨ready.catalog.count-i-1,by omega⟩
    let oldKey (i : Nat) : Fin older.catalog.count := ⟨older.catalog.count-i-1,by omega⟩
    let distant : Point := (0,36*2+2)
    let fast := fun i => ready.view.readWindow atlas (key i) late [distant]
    let slow := fun i => older.view.readWindow atlas (oldKey i) late [distant]
    if benchmark then
      let (balancedValues,balancedTime) ← probeSample fast
      let (linearValues,linearTime) ← probeSample slow
      unless balancedValues == linearValues && balancedValues.contains [true] && balancedValues.contains [false] do
        throw (IO.userError "rewriting changed reads from the last sibling")
      IO.println s!"{pages} pages, 48 far-sibling probes, balanced {balancedTime} ns, chain {linearTime} ns"
    else
      for i in [0,1,17,42] do
        unless fast i == slow i do
          throw (IO.userError "rewriting changed reads from the last sibling")
    let last := key 0
    let probes := [(late,List.replicate 4096 up.site),(0,List.replicate 4096 otherDown.site),
      (late,List.replicate 4096 up.site)]
    let read := ready.view.readWindowsShared atlas last probes
    unless read.names == 2 && read.cells.length == 12288 && read.cells.all id do
      throw (IO.userError "large input graph did not share both auxiliary names")
  else
    throw (IO.userError "separate edge observations should admit a witness")

private def checkBinderOrder (atlas : Atlas true) : IO Unit := do
  let graph : LifeIndependent.Edges 2 := #[]
  let sites := (List.finRange 2).map fun i => outputSite true (IndependentEncoding.address graph.toList i)
  for (names,expected) in [(#[0,1],[true,false]),(#[1,0],[false,true])] do
    let tree := BagTree.node #[] [] (.cons (.node names [] .nil) .nil)
    let some plan := compileBags graph tree
      | throw (IO.userError "the two isolated names should be admitted")
    let ready := plan.highObservedView atlas []
    unless ready.catalog.count == 4 do
      throw (IO.userError "both binder orders should have capacity four")
    if legal : 1 < ready.catalog.count then
      unless ready.view.readWindow atlas ⟨1,legal⟩ 2 sites == expected do
        throw (IO.userError "the two binder orders should exchange which name ordinal one enables")
    else
      throw (IO.userError "ordinal one should exist in both binder orders")

private def checkScale (pages : Nat) (atlas : Atlas false) : IO Unit := do
  let ⟨graph,tree⟩ := namedBook pages
  let some plan := compileBags graph tree
    | throw (IO.userError "the 4,096-page decomposition was rejected")
  let up : Observation := ⟨late,(0,38),true⟩
  let down : Observation := ⟨0,(0,36*(2*pages+2)+10),true⟩
  let ready := plan.lifeObservedView atlas [up,down]
  if positive : 0 < ready.catalog.count then
    unless ready.catalog.count == 5^pages && plan.expression.depth == 20 do
      throw (IO.userError "unexpected capacity or depth for the 4,096-page instance")
    let last : Fin ready.catalog.count := ⟨ready.catalog.count-1,by omega⟩
    unless ready.view.readWindow atlas last late [up.site,(0,36*2+2)] == [true,false] do
      throw (IO.userError "the last ordinal's near and far auxiliary probes disagree")
    IO.println s!"{pages} pages, depth {plan.expression.depth}, count bits {ready.catalog.count.log2+1}"
  else throw (IO.userError "the scale fixture should have a witness")

private def checkNested : IO Unit := do
  let tree : BagTree 5 6 :=
    .node #[] [] (.cons (.node #[4,0,3] [] (.cons decomposition .nil)) .nil)
  let some balanced := compileBags target tree
    | throw (IO.userError "the nested decomposition failed balanced compilation")
  let some linear := compileBagsLinear target tree
    | throw (IO.userError "the nested decomposition failed linear compilation")
  let highWanted : List Observation := [⟨2,outputSite true (IndependentEncoding.address target.toList 4),true⟩]
  let lifeWanted : List Observation := [⟨late,(0,36*5+2),true⟩,⟨0,(0,36*(6+1)+10),true⟩]
  let compare {W : Type} (first second : Counted W) : IO Unit := do
    unless first.count == second.count && first.count > 0 do
      throw (IO.userError "nested decomposition changed or lost all solutions")
    for ordinal in List.finRange first.count do
      unless (second.code.rank (first.code.unrank ordinal)).val == ordinal.val do
        throw (IO.userError "nested decomposition changed an existing ordinal")
  let high := Atlas.build true
  let life := Atlas.build false
  compare (balanced.highObserved high highWanted) (linear.highObserved high highWanted)
  compare (balanced.lifeObserved life lifeWanted) (linear.lifeObserved life lifeWanted)

/-- Compare the recursive compiler with literal paths in a four-bag tree.
    The graph has two parallel directed edges and one loop. -/
private def checkAcceptance : IO Unit := do
  let graph : LifeIndependent.Edges 2 := #[(0,1),(0,1),(0,0)]
  let choices : List (Array (Fin 2)) := [#[],#[0],#[1],#[1,0]]
  let bagIds := List.finRange 4
  let vertices := List.finRange 2
  let onPath : List (Fin 4 × Fin 4 × List (Fin 4)) :=
    [(0,1,[]),(0,2,[]),(0,3,[1]),(1,2,[0]),(1,3,[]),(2,3,[0,1])]
  let mut checked := 0
  let mut admitted := 0
  for root in choices do
    for west in choices do
      for east in choices do
        for bottom in choices do
          let bags : Vector (Array (Fin 2)) 4 := #v[root,west,east,bottom]
          let contains (bag : Fin 4) (name : Fin 2) := (bags.get bag).contains name
          let connected := vertices.all fun v =>
            bagIds.any (contains · v) && onPath.all (fun (a,b,middle) =>
              !(contains a v && contains b v) || middle.all (contains · v))
          for first in bagIds do
            for second in bagIds do
              for third in bagIds do
                let owners : Vector (Fin 4) 3 := #v[first,second,third]
                let edgesAt (i : Fin 4) := (List.finRange 3).filter fun j => owners.get j == i
                let endpoints := contains first 0 && contains first 1 && contains second 0 &&
                  contains second 1 && contains third 0
                let tree : BagTree 2 3 := .node root (edgesAt 0)
                  (.cons (.node west (edgesAt 1) (.cons (.node bottom (edgesAt 3) .nil) .nil))
                    (.cons (.node east (edgesAt 2) .nil) .nil))
                let expected := connected && endpoints
                unless (compileBags graph tree).isSome == expected &&
                    (compileBagsLinear graph tree).isSome == expected do
                  throw (IO.userError "tree-path acceptance disagrees with the compiler")
                checked := checked+1
                if expected then admitted := admitted+1
  (← IO.getStderr).putStrLn s!"{checked} candidate decompositions, {admitted} accepted by both compilers"

private def checkLoop (high : Atlas true) (life : Atlas false) : IO Unit := do
  let graph : LifeIndependent.Edges 1 := #[(0,0)]
  let tree : BagTree 1 1 := .node #[] [] (.cons (.node #[0] [0] .nil) .nil)
  let some plan := compileBags graph tree
    | throw (IO.userError "a single loop with one owner must be admitted")
  let highOutput := outputSite true (IndependentEncoding.address graph.toList 0)
  let lifeOutput := outputSite false (LifeIndependent.address graph 0)
  let highCatalog := plan.highObserved high []
  let lifeCatalog := plan.lifeObserved life []
  let highActive := plan.highObserved high [⟨2,highOutput,true⟩]
  let lifeActive := plan.lifeObserved life [⟨2,lifeOutput,true⟩]
  unless highCatalog.count == 1 && lifeCatalog.count == 2 &&
      highActive.count == 0 && lifeActive.count == 0 do
    throw (IO.userError "loop semantics or its auxiliary choices changed")

def main (args : List String) : IO Unit := do
  let life := Atlas.build false
  if args == ["scale"] then
    return ← checkScale 4096 life
  if args == ["benchmark"] then
    checkMany 32 life true
    checkMany 512 life true
    return
  rejectionChecks
  checkAcceptance
  checkNested
  for invalid in malformed do
    unless (compileBags target invalid).isNone && (compileBagsLinear target invalid).isNone do
      throw (IO.userError "invalid named bag data accepted")
  unless (compileBags target (.node #[] [] (.cons decomposition .nil))).isSome do
    throw (IO.userError "the compiler could not close all names below an empty root bag")
  let some compiled := compileBags target decomposition
    | throw (IO.userError "the named bag tree was rejected")
  unless compiled.expression.width == 3 && compiled.boundaryCount == 3 && compiled.privateCount == 2 do
    throw (IO.userError "bag compilation changed the separator width or number of names")
  let some older := compileBagsLinear target decomposition
    | throw (IO.userError "the reference chain on the small graph was rejected")
  let some map := verifyInput expression target vertexMap edgeMap
    | throw (IO.userError "the declared input multigraph was rejected")
  let high := Atlas.build true
  checkBinderOrder high
  checkLoop high life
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
      (older.highObserved high wanted) high h [] (h ++ outside) wanted
    renumbered := renumbered || changed
  for wanted in requests false lifeSite do
    let ready := compiled.lifeObservedView life wanted
    if wanted.isEmpty && ready.catalog.count != (lifeInputCatalog expression map).count then
      throw (IO.userError "target Life count changed without observations")
    let changed ← emit Subtype.val ready (lifeInputObserved expression map life wanted)
      (older.lifeObserved life wanted) life l aux (l ++ aux ++ mirrors ++ outside) wanted
    renumbered := renumbered || changed
  unless renumbered do
    throw (IO.userError "the fixture should exercise witnesses whose ordinal changes")
  checkMany 512 life
