import CVLab.DelayedBlockLifeHistoryCatalog
import CVLab.DelayedBlockLifeHistoryStar

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open CVLab.NamedSeparatorGlue (Expression)
open SeparatorEncoding (BagTree compileBags edges)
open HistoryResidual

private def allGraphs (n : Nat) : IO Unit := do
  let names := List.finRange n
  let pairs := names.flatMap fun u => (names.filter (u ≤ ·)).map (u,·)
  for mask in [:2^pairs.length] do
    let graph := (pairs.zipIdx.filterMap fun (pair,i) => if mask.testBit i then some pair else none).toArray
    let tree := BagTree.node names.reverse.toArray (List.finRange graph.size).reverse .nil
    let some plan := compileBags graph tree | throw (IO.userError "single-bag graph rejected")
    IO.println s!"{n} {mask} {(inputCatalog plan).count}"

private def graph : LifeIndependent.Edges 4 := #[(0,1),(1,0),(2,2),(0,1)]

private def small (atlas : Atlas true) : IO Unit := do
  let tree : BagTree 4 4 := .node #[3,1,0] [3,0]
    (.cons (.node #[0,1] [1] .nil) (.cons (.node #[2] [2] .nil) .nil))
  let some plan := compileBags graph tree | throw (IO.userError "multigraph rejected")
  let c := inputCatalog plan
  let codec := residualCode c.code
  let view := inputView plan
  let mut histories := #[]
  for raw in [:82] do
    let digits := fun (i : Fin 4) => (⟨raw / 3^i.val % 3,Nat.mod_lt _ (by decide)⟩ : Fin 3)
    let xs := if raw < 81 then graphHistoryOf graph.toList digits else
      [graphProbe graph.toList (3 : Fin 4) false,graphProbe graph.toList 3 true]
    let accepted := (List.range 16).filter fun bits => raw < 81 &&
      graph.all (fun (u,v) => !(bits.testBit u.val && bits.testBit v.val)) &&
      (List.finRange 4).all (fun i => allows (digits i) (bits.testBit i.val))
    let s := graphSummary graph.toList atlas xs
    let key := codec.rank s
    unless s.isSome == !accepted.isEmpty do throw (IO.userError "wrong class of physical history")
    for i in List.finRange 4 do
      for b in [false,true] do
        unless view.reply key i b == accepted.any (fun bits => bits.testBit i.val == b) do
          throw (IO.userError "projected ordinal disagrees with surviving assignments")
    histories := histories.push (s,accepted)
  for (p,left) in histories do
    for (q,right) in histories do
      let expected := left.filter right.contains
      let merged := meet p q
      unless merged.isSome == !expected.isEmpty do throw (IO.userError "inconsistent joint witnesses")
      for i in List.finRange 4 do
        for b in [false,true] do
          unless bitResponse merged i b == expected.any (fun bits => bits.testBit i.val == b) do
            throw (IO.userError "merge changed a reachable marginal")
  for key in List.finRange (c.count+1) do
    let recovered := codec.unrank key
    unless codec.rank (graphSummary graph.toList atlas (witnessHistory 0 recovered)) == key do
      throw (IO.userError "ordinal failed to survive physical history replay")
  unless c.count == 18 do throw (IO.userError "wrong multigraph count")
  -- The leaf ports start distinct, then refer to the same external variable.
  let loop : Expression 1 0 1 := (Expression.edge (0 : Fin 2) 1).reindex (fun _ => 0)
  unless (expressionCatalog loop).count == 1 do throw (IO.userError "identified ports lost their loop")
  IO.println s!"multigraph: {c.count+1} labels, {histories.size^2} common-witness merges, all ordinals replayed"

private abbrev Segment := (r : Nat) × (m : Nat) × Expression 2 r m

-- Join disjoint path interiors by making their touching endpoints the same hidden name.
private def joinPath (left right : Segment) : Segment :=
  let a := left.2.2.reindex (fun i => if i.val == 0 then (0 : Fin 3) else 2)
  let b := right.2.2.reindex (fun i => if i.val == 0 then (2 : Fin 3) else 1)
  ⟨_,_,(a.combine b).hide⟩

private def path (length : Nat) : Segment :=
  if length ≤ 1 then ⟨0,1,.edge 0 1⟩ else
    joinPath (path (length/2)) (path (length-length/2))
termination_by length
decreasing_by all_goals omega

private def pathScale (length : Nat) (atlas : Atlas true) : IO Unit := do
  let ⟨r,m,e⟩ := path length
  let graph := (edges e).toList
  let catalog := expressionCatalog e
  let view := expressionView e
  let codec := residualCode catalog.code
  let left := (⟨0,by omega⟩ : Fin (2+r))
  let right := (⟨1,by omega⟩ : Fin (2+r))
  let xs := [graphProbe graph left true,graphProbe graph right false]
  let key := codec.rank (graphSummary graph atlas xs)
  let some incident := graph.find? (fun (u,v) => u == left || v == left)
    | throw (IO.userError "missing first path edge")
  let neighbor := if incident.1 == left then incident.2 else incident.1
  unless m == length && 2+r == length+1 && e.width == 3 &&
      view.reply key left true && !(view.reply key left false) &&
      view.reply key right false && !(view.reply key right true) &&
      view.reply key neighbor false && !(view.reply key neighbor true) && codec.rank (view.expand key) == key do
    throw (IO.userError "path shape or ordinal failed")
  IO.println s!"path {2+r} {e.width} {e.nodes} {catalog.count} {catalog.count.log2+1}"

-- Read the actual Life vertex and auxiliary templates in complete physical programs.
private def lifeSeeds (name : String) (g : LifeIndependent.Edges n) (atlas : Atlas false) : IO Unit := do
  let tree := BagTree.node (List.finRange n).reverse.toArray (List.finRange g.size) .nil
  let some plan := compileBags g tree | throw (IO.userError "Life probe layout rejected")
  let c := plan.lifeObserved atlas []
  let sites := (List.finRange n).map fun i => outputSite false (LifeIndependent.address g i)
  let aux := (List.range g.size).map fun j => ((0,(36*j+2 : Nat)) : Point)
  for key in List.finRange c.count do
    let p := (c.code.unrank key).val
    let bits := p.readWindow atlas 2 sites ++ p.readWindow atlas 0 aux
    let mask := bits.zipIdx.foldl (fun value (on,i) => if on then value+2^i else value) 0
    IO.println s!"{name} {mask}"

private def lifeTables (n : Nat) : IO Unit := do
  let vs := List.finRange n
  let arcs := vs.flatMap fun u => vs.map (u,·)
  let graphs := [[]] ++ arcs.map ([·]) ++ arcs.flatMap (fun a => arcs.map (fun b => [a,b]))
  for (pairs,idx) in graphs.zipIdx do
    let g := pairs.toArray
    let tree := BagTree.node vs.reverse.toArray (List.finRange g.size).reverse .nil
    let some plan := compileBags g tree | throw (IO.userError "Life factor decomposition rejected")
    IO.println s!"{n} {idx} {(LifeHistory.inputCatalog plan).count+1}"

private def lifeHistoryCheck (atlas : Atlas false) : IO Unit := do
  let g : LifeIndependent.Edges 2 := #[(0,1),(0,1)]
  let tree : BagTree 2 2 := .node #[1,0] [1] (.cons (.node #[0,1] [0] .nil) .nil)
  let some plan := compileBags g tree | throw (IO.userError "parallel Life bag rejected")
  let c := LifeHistory.inputCatalog plan
  let codec := c.code.withNone
  let view := LifeHistory.inputView plan
  let physical := plan.lifeObserved atlas []
  let programs := (List.finRange physical.count).map fun k => (physical.code.unrank k).val
  let names : List (NamedDownwardFactors.Name 2 g.size) :=
    (List.finRange 2).map Sum.inl ++ (List.finRange g.size).map Sum.inr
  let mut entries := #[]
  for raw in [:82] do
    let word (i : NamedDownwardFactors.Name 2 g.size) :=
      let pos := Sum.elim Fin.val (fun j => 2+j.val) i
      (⟨raw / 3^pos % 3,Nat.mod_lt _ (by decide)⟩ : Fin 3)
    let xs := if raw < 81 then LifeHistory.historyOf g word else
      [LifeHistory.probe g (.inl 0) false,LifeHistory.probe g (.inl 0) true]
    let accepted := programs.map fun w => xs.all fun obs => w.readWindow atlas obs.time [obs.site] == [obs.value]
    let possible := (programs.zip accepted).filterMap fun (w,ok) => if ok then some w else none
    let r := LifeHistory.summary g atlas xs
    let key := codec.rank r
    for i in names do
      for b in [false,true] do
        unless view.reply key i b == possible.any (fun w => LifeHistory.reading w i == b) do
          throw (IO.userError "Life probe lost a shared vertex or an auxiliary")
    entries := entries.push (r,accepted.toArray)
  for (a,left) in entries do
    for (b,right) in entries do
      let merged := LifeHistory.meet a b
      let commonModels := (programs.zipIdx.filter fun (_,i) => left[i]! && right[i]!).map Prod.fst
      unless merged.isSome == !commonModels.isEmpty do throw (IO.userError "wrong joint Life feasibility")
      for i in names do
        for bit in [false,true] do
          unless NamedDownwardFactors.response merged i bit == commonModels.any (fun w => LifeHistory.reading w i == bit) do
            throw (IO.userError "merge lost a joint physical completion")
  for key in List.finRange (c.count+1) do
    let xs := LifeHistory.witnessHistory (.inl 0) (codec.unrank key)
    unless codec.rank (LifeHistory.summary g atlas xs) == key do throw (IO.userError "Life history round trip")
  -- Direct late-time reads can constrain an auxiliary that also occurs at time zero.
  for bit in [false,true] do
    let late : Observation := ⟨1000000000000001,(0,2),bit⟩
    let xs := [late,LifeHistory.probe g (.inr ⟨1,by decide⟩) true]
    let r := LifeHistory.summary g atlas xs
    let survivors := programs.filter fun w => xs.all fun obs => w.readWindow atlas obs.time [obs.site] == [obs.value]
    for i in names do
      for b in [false,true] do
        unless view.reply (codec.rank r) i b == survivors.any (fun w => LifeHistory.reading w i == b) do
          throw (IO.userError "mixed-time Life replay disagrees with a suffix")
  IO.println s!"{entries.size^2} Life merges, {c.count+1} ordinals, {physical.count} physical programs"

private def lifeScale (length : Nat) (atlas : Atlas false) : IO Unit := do
  let ⟨r,m,e⟩ := path length
  let g := edges e
  let c := LifeHistory.expressionCatalog e
  let view := LifeHistory.expressionView e
  let left : Fin (2+r) := ⟨0,by omega⟩
  let right : Fin (2+r) := ⟨1,by omega⟩
  let some j := (List.finRange g.size).find? (fun i => g[i.val].1 == left) | throw (IO.userError "missing first edge")
  let xs := [LifeHistory.probe g (.inl left) true,LifeHistory.probe g (.inl right) false]
  let key := c.code.withNone.rank (LifeHistory.summary g atlas xs)
  let probe := view.reply key
  unless m == length && e.width == 3 && (probe (.inl left) true) && !(probe (.inl right) true) &&
      !(probe (.inl g[j.val].2) true) && (probe (.inr j) false) && !(probe (.inr j) true) do
    throw (IO.userError "path failed at a vertex or its forced auxiliary")
  IO.println s!"{2+r} {m} {e.width} {e.nodes} {c.count} {c.count.log2+1}"

-- Actual projections changed by one initial-cell observation around a star.
private def starUpdates (leaves : Nat) (atlas : Atlas false) : IO Unit := do
  let root : Fin (leaves+1) := 0
  let g := LifeHistory.Star.graph leaves
  let empty := LifeHistory.summary g atlas []
  let observe bit := LifeHistory.summary g atlas [LifeHistory.probe g (.inl root) bit]
  let yes := observe true
  let no := observe false
  let names : List (NamedDownwardFactors.Name (leaves+1) g.size) :=
    (List.finRange (leaves+1)).map Sum.inl ++ (List.finRange g.size).map Sum.inr
  let changed (r : NamedDownwardFactors.Residual (LifeHistory.system g)) := names.countP fun i =>
    [false,true].any fun b => NamedDownwardFactors.response r i b != NamedDownwardFactors.response empty i b
  for (selected,r) in [(none,empty),(some true,yes),(some false,no)] do
    for name in names do
      for bit in [false,true] do
        unless allows (LifeHistory.Star.digits leaves selected name) bit == NamedDownwardFactors.response r name bit do
          throw (IO.userError "direct star read differs from its physical history")
  let whenOn := changed yes
  let whenOff := changed no
  unless whenOn == 2*leaves+1 && whenOff == 1 do throw (IO.userError "star changed unexpected names")
  IO.println s!"{leaves}-leaf Life star: {whenOn} names change when the center is on, {whenOff} when off"

def main (args : List String) : IO Unit := do
  if args == ["life-tables"] then
    for n in [1,2,3] do lifeTables n
  else if args == ["life-scale"] then lifeScale 1023 (Atlas.build false)
  else if args == ["life-histories"] then
    let atlas := Atlas.build false
    lifeHistoryCheck atlas
    starUpdates 512 atlas
  else if args == ["tables"] then
    for n in [1,2,3,4] do allGraphs n
  else if args == ["life"] then
    let atlas := Atlas.build false
    lifeSeeds "single" (n := 2) #[(0,1)] atlas
    lifeSeeds "parallel" (n := 2) #[(0,1),(0,1)] atlas
    lifeSeeds "loop" (n := 1) #[(0,0)] atlas
    lifeSeeds "reverse" (n := 2) #[(0,1),(1,0)] atlas
    lifeSeeds "fork" (n := 3) #[(2,1),(2,0)] atlas
  else if args == ["scale"] then pathScale 1023 (Atlas.build true)
  else small (Atlas.build true)
