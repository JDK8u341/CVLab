import CVLab.DelayedBlockPersistentObservations
import CVLab.DelayedBlockBookPrograms

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding

private def late := 1000000000000001

private def checkSmall (atlas : Atlas false) : IO Unit := do
  let e := Book.shape 2 2
  let other : Observation := ⟨0,(0,36*(6+5)+10),true⟩
  let own : Observation := ⟨0,(0,36*(6+4)+10),true⟩
  let up : Observation := ⟨late,(0,36*4+2),true⟩
  let outside : Observation := ⟨late,(-900,-900),true⟩
  let vertex : Observation := ⟨2,outputSite false (LifeIndependent.address (edges e) 0),true⟩
  let selected : Fin 6 := 4
  unless (prepareObservedAux e atlas [outside] selected).isNone do
    throw (IO.userError "an impossible empty-site read was accepted")
  let mut keys := 0
  let mut emptyCount := 0
  let mut cells := 0
  for prior in [[],[other],[own],[vertex],[up,own]] do
    let some prepared := prepareObservedAux e atlas prior selected
      | throw (IO.userError "a named conflict should reach the zero-capacity catalog")
    for miss in [other,outside,vertex] do
      unless (prepared.query miss).isNone do throw (IO.userError "unrelated name hit the selected edge")
    for next in [up,{up with value := false},own,{own with value := false}] do
      let some certified := prepared.query next | throw (IO.userError "missed the selected auxiliary")
      let fast := certified.val
      let fresh := lifeObserved e atlas (prior ++ [next])
      unless fast.catalog.count == fresh.count do throw (IO.userError "capacity mismatch")
      if fast.catalog.count == 0 then emptyCount := emptyCount+1
      let probes := [up.site,own.site,other.site,vertex.site]
      for i in List.finRange fast.catalog.count do
        let p := fast.catalog.code.unrank i
        let j := fresh.code.rank p
        unless j.val == i.val && fast.catalog.code.rank (fresh.code.unrank j) == i do
          throw (IO.userError "ordinal mismatch")
        for time in [0,2,late] do
          unless fast.view.readWindow atlas i time probes == (fresh.code.unrank j).val.readWindow atlas time probes do
            throw (IO.userError "window mismatch")
          cells := cells + probes.length
        keys := keys+1
  unless emptyCount > 0 && keys > 0 do throw (IO.userError "expected both empty and nonempty branches")
  IO.println s!"20 branches, {emptyCount} empty, {keys} ordinal round trips, {cells} cells"

private def checkEveryEdge (atlas : Atlas false) : IO Unit := do
  let shape := Book.shape 2 2
  let e := (shape.introduce.reindex (fun i => i)).hide
  let mut cases := 0
  let mut deepest := 0
  for i in List.finRange 6 do
    let some prepared := prepareObservedAux e atlas [] i
      | throw (IO.userError "failed to build a cache for an interior edge")
    deepest := max deepest (e.edgeRoute i)
    let site : Point := (0,(36*i.val+2 : Nat))
    let mirror : Point := (0,(36*(6+i.val)+10 : Nat))
    for bit in [false,true] do
      let obs : Observation := ⟨late,site,bit⟩
      let some result := prepared.query obs | throw (IO.userError "failed to route to an interior edge")
      let fresh := lifeObserved e atlas [obs]
      if h : 0 < result.val.catalog.count then
        let key : Fin result.val.catalog.count := ⟨result.val.catalog.count-1,by omega⟩
        let witness := result.val.catalog.code.unrank key
        let direct := result.val.view.readWindowsShared atlas key [(late,[site]),(0,[mirror])]
        unless result.val.catalog.count == fresh.count && (fresh.code.rank witness).val == key.val &&
            direct.cells == [bit,!bit] && direct.names == 1 do
          throw (IO.userError "a shared name or its ordinal changed along a nested branch")
      else throw (IO.userError "expected both glyphs on each unconstrained auxiliary")
      cases := cases+1
  IO.println s!"{cases} branches on all six edge paths through nested binders, longest route {deepest}"

private def scale (pages : Nat) (atlas : Atlas false) : IO Unit := do
  let e := Book.shape pages 2
  let edge : Fin (2*pages+2) := ⟨2*pages,by omega⟩
  let other : Observation := ⟨0,(0,(36*(4*pages+3)+10 : Nat)),true⟩
  let site : Point := (0,(36*(2*pages)+2 : Nat))
  let cases : List Observation := (List.range 12).map fun i => ⟨late,site,i%2 == 0⟩
  let start ← IO.monoNanosNow
  let some prepared := prepareObservedAux e atlas [other] edge
    | throw (IO.userError "expected a branchable history")
  let init ← IO.monoNanosNow
  let mut cached := #[]
  for next in cases do
    let some result := prepared.query next | throw (IO.userError "missing edge")
    cached := cached.push result.val.catalog.count
  let updated ← IO.monoNanosNow
  let fresh := cases.toArray.map fun next => (lifeObserved e atlas [other,next]).count
  unless fresh == cached && cached[0]? == some (5^pages) do throw (IO.userError "wrong parallel-edge count")
  let rebuilt ← IO.monoNanosNow
  let some last := prepared.query ⟨late,site,true⟩ | throw (IO.userError "lost repeated branch")
  let count := last.val.catalog.count
  if pos : 0 < count then
    let window := last.val.view.readWindowsShared atlas ⟨count-1,by omega⟩ [(late,[site]),(0,[other.site])]
    unless window.cells == [true,true] && window.names == 2 do throw (IO.userError "wrong last ordinal")
  else throw (IO.userError "expected a nonempty branch")
  IO.println s!"{pages} pages, {e.nodes} nodes, route {e.edgeRoute edge}, count bits {((5^pages : Nat).log2)+1}"
  let (shared,freshRows) := e.edgeWork 2 edge
  IO.println s!"{shared} shared table units, {freshRows} recomputed per change"
  IO.println s!"preparation {init-start} ns, 12 cached counts {updated-init} ns, 12 fresh counts {rebuilt-updated} ns"

def main (args : List String) : IO Unit := do
  let atlas := Atlas.build false
  checkSmall atlas
  checkEveryEdge atlas
  if args == ["benchmark"] then
    for pages in [32,128,256] do scale pages atlas
