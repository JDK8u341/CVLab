import CVLab.DelayedBlockRectangleRuns

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open LifeHistory
open LifeHistory.RectangleCover

private def span (lo hi : Int) : Slice n :=
  if h : lo ≤ hi then ⟨[⟨lo,hi,h⟩]⟩ else ⟨[]⟩

private def selected (n mask : Nat) : Slice n :=
  ⟨((List.finRange n).filter fun i => mask.testBit i.val).flatMap fun i => (singleton i).runs⟩

private def small (atlas : Atlas false) : IO Unit := do
  for w in List.finRange 64 do
    let matrix := BooleanMatrix.unpack 2 3 w
    let graph : BooleanMatrix.Arcs 2 3 := (List.finRange 2).flatMap fun u =>
      ((List.finRange 3).filter fun v => matrix u v).map (u,·)
    let c := ofArcs graph
    let physical := BooleanMatrix.layout graph
    for left in [:4] do
      let a := selected 2 left
      let columns := project a c
      for v in List.finRange 3 do
        unless member columns v == (List.finRange 2).any (fun u => left.testBit u.val && matrix u v) do
          throw (IO.userError "projected an incorrect column")
      for right in [:8] do
        let b := selected 3 right
        let actual := (summary physical atlas (BooleanMatrix.history graph (names a) (names b))).isSome
        unless clear a b c == actual do throw (IO.userError "rectangle query lost a common physical witness")
  -- Clipped runs, duplicate covers and deliberately overlapping intervals.
  let smallBox : Cover 4 5 := [⟨span (-99) 1,span 2 99⟩,⟨span 1 2,span (-7) 2⟩]
  for u in List.finRange 4 do
    for v in List.finRange 5 do
      let ref := (u.val ≤ 1 && 2 ≤ v.val) || (1 ≤ u.val && u.val ≤ 2 && v.val ≤ 2)
      unless entry (smallBox ++ smallBox) u v == ref do throw (IO.userError "clipping or duplicate support")
  unless !(overlap (span (-5) (-1) : Slice 7) (span (-8) 3)) &&
      !(overlap (span 0 50 : Slice 0) (span (-8) 20)) do throw (IO.userError "overlap outside named axis")
  IO.println "64 supports, 768 projected bits and 2048 joint windows agree with materialized Life histories"

private def product (atlas : Atlas false) : IO Unit := do
  let make := fun (w : Fin 16) => ofArcs <| (List.finRange 2).flatMap fun u =>
    ((List.finRange 2).filter fun v => w.val.testBit (2*u.val+v.val)).map (u,·)
  for a in List.finRange 16 do
    for b in List.finRange 16 do
      let p := make a
      let q := make b
      let c := compose p q
      for u in List.finRange 2 do
        for v in List.finRange 2 do
          let expected := (List.finRange 2).any fun j => a.val.testBit (2*u.val+j.val) && b.val.testBit (2*j.val+v.val)
          unless entry c u v == expected do throw (IO.userError "wrong intermediate name in relation composition")
      let z : Cover 2 2 := [⟨span 1 1,span 0 1⟩]
      let seed := singleton (0 : Fin 2)
      let expr := branches seed p q z
      let explicit := arcs (c ++ compose p z)
      for v in List.finRange 2 do
        let possible := (summary (BooleanMatrix.layout explicit) atlas (BooleanMatrix.history explicit [0] [v])).isSome
        unless trace expr v == !possible do throw (IO.userError "shared program or physical product")
  IO.println "256 Boolean products, 1024 entries and 512 shared-program physical probes agree"

private def wide (atlas : Atlas false) : IO Unit := do
  let n := 10^12
  let full : Slice n := span 0 (n-1 : Nat)
  let chosen : Slice n := span 1 1
  let p : Cover n n := [⟨full,full⟩]
  let q : Cover n n := [⟨span 0 0,span 10 20⟩]
  let z : Cover n n := [⟨span (n-1 : Nat) (n-1 : Nat),span (n-3 : Nat) (n-1 : Nat)⟩]
  let expr := branches chosen p q z
  let values := expr.eval (Value := Value) interpret .nil
  let ids := [0,9,10,15,20,21,n-4,n-3,n-2,n-1]
  let points := ids.map fun (i : Nat) =>
    add (0,2) (IndexedStrips.Tight2.translation (dx false) (dy false) (3*(i : Int),0))
  let outputs := ids.map fun (i : Nat) => (10 ≤ i && i ≤ 20) || n-3 ≤ i
  let seed := Scene.mk expr 0
  let future := seed.advance (10^15+1)
  let laterSites := ids.map fun (i : Nat) => add (1,3) (IndexedStrips.Tight2.translation (dx false) (dy false) (3*(i : Int),0))
  let early := seed.window atlas points
  let later := future.window atlas laterSites
  let expected := outputs.map (fun on_ =>
    let frame := atlas.atTime future.time
    let glyph := outputGlyph on_
    let localSite := (1,3)
    frame.read glyph localSite)
  unless expr.nodes == 8 && expr.edges == 8 && values.runs.length == 2 && early == outputs &&
      later == expected && later.any id && !(clear chosen full p) do throw (IO.userError "wide shared decoder or late frame")
  let physicalPrefix := seed.window atlas points
  unless physicalPrefix == early do throw (IO.userError "reading a different time changed the parent")
  IO.println s!"axis {n}, first relation {n*n} pairs, {expr.nodes} nodes, {expr.edges} references, {values.runs.length} output runs"
  IO.println s!"initial window {early}, time {future.time} window {later}"

-- Compare early generations with ordinary cell-by-cell Life evolution of
-- an independently assembled finite list of live cells.
private def directLife (atlas : Atlas false) : IO Unit := do
  let identity : Cover 4 4 := ofArcs ((List.finRange 4).map fun i => (i,i))
  let expr := applyCover (append (span 0 0) (span 2 2)) identity
  let origins := ([0,2] : List Int).map fun i => IndexedStrips.Tight2.translation (dx false) (dy false) (3*i,0)
  let seed := finitePattern (origins.flatMap fun d => CausalColumnSeam.ExteriorCut.MovingBand.DelayedProbe.upper.map fun pt => add pt d)
  let offsets : List Point := [(-2,0),(-1,1),(0,1),(0,2),(1,1),(1,2),(1,3),(2,1),(2,3),(3,2),(4,4)]
  let sites := origins.flatMap fun d => offsets.map fun pt => add pt d
  for t in [:4] do
    unless (Scene.mk expr t).window atlas sites == sites.map (evolve (rule false) t seed) do
      throw (IO.userError "ordinary cell evolution differs from rectangle decoder")
  IO.println "88 early space-time reads agree with direct evolution of a finite Life seed"

private def normalForms : IO Unit := do
  let runs : List (Slice 4) := [span (-9) (-1),span (-8) 0,span 1 1,span 2 5,
    span 4 12,span 1 3,span 0 0,span 3 3,span (-3) 9]
  let mut checked := 0
  for a in runs do
    for b in runs do
      for c in runs do
        let input := append a (append b c)
        let reduced := normalize input
        for i in List.finRange 4 do
          unless member reduced i == member input i do throw (IO.userError "normalization changed membership")
        unless (reduced.runs.map fun x => (x.lo,x.hi)) == ((normalize reduced).runs.map fun x => (x.lo,x.hi)) do
          throw (IO.userError "normalization not stable")
        checked := checked+1
  IO.println s!"{checked} clipped/overlapping/adjacent run families: membership and repeated normalization agree"

private def growth : IO Unit := do
  let depth := 14
  let c := duplicateSquare depth
  let output := (c.map fun b => b.right.runs.length).sum
  unless c.length == 2 && output == 2^(depth+1) && entry c 0 0 do
    throw (IO.userError "duplicate square growth")
  let clean := (List.range 100).foldl (fun c _ => composeReduced c c) (duplicateSquare 0)
  let finalRuns := (clean.map fun b => b.right.runs.length).sum
  unless finalRuns == 2 && entry clean 0 0 do throw (IO.userError "reduced self-composition grew")
  IO.println s!"100 self-compositions with normalization: {finalRuns} right intervals"
  IO.println s!"two boxes on one name: depth {depth}, {output} right intervals, one observable pair"

def main : IO Unit := do
  let atlas := Atlas.build false
  small atlas
  product atlas
  wide atlas
  directLife atlas
  normalForms
  growth
