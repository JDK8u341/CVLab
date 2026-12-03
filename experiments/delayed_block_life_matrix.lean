import CVLab.DelayedBlockLifeBooleanMatrix

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open LifeHistory NamedDownwardFactors
open LifeHistory.BooleanMatrix (Arcs)

private def selected (n mask : Nat) : List (Fin n) := (List.finRange n).filter fun i => mask.testBit i.val

private def matrices (atlas : Atlas false) : IO Unit := do
  let mut pairs := 0
  let mut windows := 0
  let mut coordinates := 0
  for word in List.finRange 64 do
    let matrix := BooleanMatrix.unpack 2 3 word
    let g := BooleanMatrix.layout (BooleanMatrix.padded matrix)
    let sparse : Arcs 2 3 := (List.finRange 2).flatMap fun u =>
      ((List.finRange 3).filter fun v => matrix u v).map (u,·)
    let graph := BooleanMatrix.layout sparse
    let prepared := Incremental.build graph
    let ix := ReverseIndex.buildIndex prepared.index 1
    let empty := ReverseIndex.start ix (summary graph atlas [])
    for u in List.finRange 2 do
      for v in List.finRange 3 do
        let actual := (summary g atlas (BooleanMatrix.pairQuery u v)).isSome
        unless actual == !(matrix u v) do throw (IO.userError "shared physical pair decoded a wrong layout bit")
        pairs := pairs+1
    for left in [:4] do
      let us := selected 2 left
      let cache := ReverseIndex.replay prepared ix atlas empty (BooleanMatrix.history sparse us [])
      for v in List.finRange 3 do
        let actual := BooleanMatrix.column sparse cache v
        unless actual == us.any (fun u => matrix u v) do throw (IO.userError "Boolean product differs from matrix entry OR")
        coordinates := coordinates+1
      for right in [:8] do
        let vs := selected 3 right
        let suffix := BooleanMatrix.history sparse [] vs
        let after := ReverseIndex.replay prepared ix atlas cache suffix
        let joint := !(us.any fun u => vs.any fun v => matrix u v)
        unless after.isSome == joint && (summary graph atlas (BooleanMatrix.history sparse us vs)).isSome == joint do
          throw (IO.userError "joint rectangular support test")
        windows := windows+1
  IO.println s!"64 matrices: {pairs} fixed physical pairs, {coordinates} product bits, {windows} joint windows"

-- The query column has k inactive neighbors, while k unrelated centers are
-- active. Each left vertex already has k incident ballast columns.
private def misses (k : Nat) (atlas : Atlas false) : IO Unit := do
  let common := (List.finRange (2*k)).flatMap fun u =>
    (List.finRange k).map fun j => (u,j.castSucc)
  let extra := (List.finRange k).map fun i =>
    ((⟨k+i.val,by omega⟩ : Fin (2*k)),Fin.last k)
  let arcs : Arcs (2*k) (k+1) := common ++ extra
  let g := BooleanMatrix.layout arcs
  let prep := Incremental.build g
  let ix := ReverseIndex.buildIndex prep.index (k-1)
  let us := (List.finRange k).map (fun i => (⟨i.val,by omega⟩ : Fin (2*k)))
  let cache := ReverseIndex.replay prep ix atlas (ReverseIndex.start ix (summary g atlas [])) (BooleanMatrix.history arcs us [])
  let some c := cache | throw (IO.userError "independent left vertices rejected")
  let name : Name (2*k+(k+1)) g.size := .inl ((Fin.last k).natAdd (2*k))
  let cost := ReverseIndex.probes ix c.data name
  unless c.data.active.size == k && cost == k && ReverseIndex.read ix c.data name == 0 &&
      !(BooleanMatrix.column arcs cache (Fin.last k)) do throw (IO.userError "disjoint nonempty search")
  IO.println s!"{arcs.length} edges, query row {(ReverseIndex.row ix name).size}, {c.data.active.size} active sources: {cost} inspections on a miss"

private def parallelRows (copies : Nat) (atlas : Atlas false) : IO Unit := do
  let g : LifeIndependent.Edges 2 := Array.replicate copies (0,1)
  let prep := Incremental.build g
  let ix := ReverseIndex.buildIndex prep.index 0
  let name : Name 2 g.size := .inl 1
  let base := ReverseIndex.start ix (summary g atlas [])
  let some c := ReverseIndex.push ix prep.index base (.inl 0,true) | throw (IO.userError "source pin")
  let cost := ReverseIndex.probes ix c.data name
  unless (ReverseIndex.row ix name).size == 2 && cost == 1 && ReverseIndex.read ix c.data name == 1 do
    throw (IO.userError "parallel arcs duplicated a source")
  for j in List.finRange g.size do
    unless ReverseIndex.read ix c.data (.inr j) == 1 do throw (IO.userError "private edge name lost")
  IO.println s!"{copies} parallel edges: target row has two entries, all {copies} private names read separately"

private def emptyDimensions (atlas : Atlas false) : IO Unit := do
  let arcs : Arcs 0 3 := []
  let g := BooleanMatrix.layout arcs
  let r := Incremental.build g
  let ix := ReverseIndex.buildIndex r.index 0
  let root := ReverseIndex.start ix (summary g atlas [])
  for v in List.finRange 3 do
    unless !(BooleanMatrix.column arcs root v) do throw (IO.userError "empty Boolean OR")
  let right := BooleanMatrix.history arcs [] ((List.finRange 3) ++ [1,1])
  unless (ReverseIndex.replay r ix atlas root right).isSome do throw (IO.userError "no-row joint window")
  let other : Arcs 3 0 := []
  unless (summary (BooleanMatrix.layout other) atlas (BooleanMatrix.history other [0,1,0,2] [])).isSome do
    throw (IO.userError "no-column joint window")
  IO.println "zero-row and zero-column layouts accept repeated vertex probes"

def main : IO Unit := do
  let atlas := Atlas.build false
  emptyDimensions atlas
  matrices atlas
  misses 48 atlas
  parallelRows 2048 atlas
