import CVLab.DelayedBlockRectangleStreamCost

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open LifeHistory LifeHistory.RectangleCover

private def span (lo hi : Int) : Slice n :=
  if h : lo ≤ hi then ⟨[⟨lo,hi,h⟩]⟩ else ⟨[]⟩

private def endpoints (a : Slice n) :=
  a.runs.map fun p => (p.lo,p.hi)

-- Out-of-range sentinels, repeated pieces, and descending input order exercise
-- normalization without changing which named positions a mask denotes.
private def maskAxis (n mask : Nat) : Slice n :=
  let selected := (List.finRange n).reverse.filter fun i => mask.testBit i.val
  let pieces := selected.flatMap fun i => (singleton i).runs
  ⟨(span (-9) (-1) : Slice n).runs ++ pieces ++ pieces ++ (span n (n+5) : Slice n).runs⟩

private def byRows (l r word : Nat) : Cover l r :=
  (List.finRange l).map fun u => ⟨singleton u,maskAxis r (word / 2^(u.val*r))⟩

private def projectSmall : IO Unit := do
  let mut checked := 0
  for word in [:64] do
    let c := byRows 3 2 word
    let tiles := Stream.prepareCover c
    for mask in [:8] do
      let s := maskAxis 3 mask
      let out := (Stream.project (Stream.Axis.prepare s) tiles).val
      unless endpoints out == endpoints (normalize (project s c)) do
        throw (IO.userError s!"projection endpoint mismatch at {word}, {mask}")
      for v in List.finRange 2 do
        let expected := (List.finRange 3).any fun u => mask.testBit u.val && word.testBit (2*u.val+v.val)
        unless member out v == expected do throw (IO.userError "projection changed the Boolean image")
      checked := checked+1
  let empty : Cover 0 3 := [⟨span (-5) 5,span 0 2⟩]
  let noOutput : Cover 3 0 := [⟨span 0 2,span (-5) 5⟩]
  unless ((Stream.project (Stream.Axis.prepare (span 0 2)) (Stream.prepareCover empty)).val.runs.isEmpty &&
      (Stream.project (Stream.Axis.prepare (span 0 2)) (Stream.prepareCover noOutput)).val.runs.isEmpty) do
    throw (IO.userError "zero-dimensional projection acquired an interval")
  IO.println s!"{checked} projections agree on endpoints and every named bit; empty axes accepted"

private def composeSmall : IO Unit := do
  let mut checked := 0
  for a in [:64] do
    let c := byRows 3 2 a
    let first := Stream.prepareCover c
    for b in [:16] do
      let d := byRows 2 2 b
      let actual := Stream.rawCover (Stream.compose first (Stream.prepareCover d))
      let old := composeReduced c d
      let shape := fun (tiles : Cover 3 2) => tiles.map fun box => (endpoints box.left, endpoints box.right)
      unless shape actual == shape old do throw (IO.userError s!"composed endpoints at {a}, {b}")
      for u in List.finRange 3 do
        for v in List.finRange 2 do
          let expected := (List.finRange 2).any fun j =>
            a.testBit (2*u.val+j.val) && b.testBit (2*j.val+v.val)
          unless entry actual u v == expected do throw (IO.userError "composed intermediate identity")
      checked := checked+1
  IO.println s!"{checked} compositions agree on full output boxes and all {6*checked} product bits"

private def squareExpr (axis : Slice n) (c : Cover n n) : Expr [] (.axis n) :=
  .node (.constant axis) .nil <| .node (.literal c) .nil <|
  .node .chain (.cons .here (.cons .here .nil)) <|
  .node .mul (.cons (.there (.there .here)) (.cons .here .nil)) (.ret .here)

private def disjointExpr (a b : Slice n) : Expr [] .bit :=
  .node (.constant a) .nil <| .node (.constant b) .nil <|
  .node .disjoint (.cons (.there .here) (.cons .here .nil)) (.ret .here)

private def programs (atlas : Atlas false) : IO Unit := do
  let p : Cover 4 5 := ofArcs [(0,1),(2,3),(1,4)]
  let q : Cover 5 6 := ofArcs [(1,0),(3,4)]
  let z : Cover 5 6 := ofArcs [(1,2),(4,5)]
  let choose := maskAxis 4 5
  let expr := branches choose p q z
  let out := (Stream.evalAxis expr).val
  unless endpoints out == [(0,0),(2,2),(4,4)] do throw (IO.userError "shared projections or join")
  let permutation : Cover 5 5 := ofArcs [(0,1),(1,2),(2,3),(3,4),(4,0)]
  let square := squareExpr (maskAxis 5 17) permutation
  unless endpoints (Stream.evalAxis square).val == [(1,2)] do throw (IO.userError "shared relation self-composition")
  for a in [:16] do
    for b in [:16] do
      unless Stream.evalBit (disjointExpr (maskAxis 4 a) (maskAxis 4 b)) == (a &&& b == 0) do
        throw (IO.userError "disjoint expression disagrees with bitwise intersection")
  -- The seed for this oracle is constructed from the three independently
  -- determined output indices, with no call to either expression evaluator.
  let origins := ([0,2,4] : List Int).map fun i =>
    IndexedStrips.Tight2.translation (dx false) (dy false) (3*i,0)
  let seed := finitePattern (origins.flatMap fun pt =>
    CausalColumnSeam.ExteriorCut.MovingBand.DelayedProbe.upper.map fun offset => add offset pt)
  let offsets : List Point := [(-2,2),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2),(4,4)]
  let sites := origins.flatMap fun pt => offsets.map (fun offset => add offset pt)
  for t in [:4] do
    unless Stream.window atlas ⟨expr,t⟩ sites == sites.map (evolve (rule false) t seed) do
      throw (IO.userError s!"streamed finite window differs from direct Life at {t}")
  let time := 10^15+1
  unless Stream.window atlas ⟨expr,time⟩ sites == (Scene.mk expr time).window atlas sites do
    throw (IO.userError "long-time window differs from established trajectory decoder")
  IO.println s!"shared branches, shared relation, 256 Boolean outputs, {4*sites.length} direct Life reads and {sites.length} late reads agree"

private def sparseAxis (n count offset : Nat) : Slice n :=
  ⟨(List.range count).flatMap fun j => (span (2*j+offset : Nat) (2*j+offset : Nat) : Slice n).runs⟩

-- Each right operand is already prepared. This intentionally unbalanced
-- version exposes the cost of repeatedly merging a growing accumulator.
private def leftFold (s : Slice l) (tiles : List (Stream.Tile l r)) : Slice r :=
  tiles.foldl (fun out tile =>
    if scanOverlap s tile.left.val then unionRuns out tile.right.val else out) (⟨[]⟩ : Slice r)

private def benchCase (label : String) (s : Slice l) (c : Cover l r)
    (expected : List (Int × Int)) (queries : List (Fin r)) : IO Unit := do
  let t₀ ← IO.monoNanosNow
  let a := Stream.Axis.prepare s
  let prepared := Stream.prepareCover c
  let t₁ ← IO.monoNanosNow
  let buffered := normalize (project s c)
  let t₂ ← IO.monoNanosNow
  let flat := leftFold a.val prepared
  let t₃ ← IO.monoNanosNow
  let streamed := (Stream.project a prepared).val
  let t₄ ← IO.monoNanosNow
  let results := queries.map (member streamed)
  let t₅ ← IO.monoNanosNow
  -- Explicit Boolean-matrix image on a bounded common set of output names.
  -- Limiting both reads to the same sample keeps this intentionally direct
  -- baseline affordable even for the case with 36,864 raw right occurrences.
  let sample := queries.take 16
  let t₆ ← IO.monoNanosNow
  let rowReads := sample.map fun v => (List.finRange l).any fun u => member s u && entry c u v
  let t₇ ← IO.monoNanosNow
  let axisReads := sample.map (member streamed)
  let t₈ ← IO.monoNanosNow
  let oracle := queries.map fun i => expected.any fun (lo,hi) => lo ≤ (i.val : Int) && (i.val : Int) ≤ hi
  unless endpoints buffered == expected && endpoints flat == expected && endpoints streamed == expected &&
      results == oracle && rowReads == oracle.take 16 && axisReads == rowReads do
    throw (IO.userError s!"benchmark mismatch: {label}")
  -- Count the input lists the old projection would concatenate, outside all timing sections.
  let rawHits := c.filter fun tile => overlap s tile.left
  let written := (rawHits.map fun tile => tile.right.runs.length).sum
  IO.println s!"{label}: {c.length} boxes, {rawHits.length} hits, {written} matching raw right runs, {expected.length} output runs, {queries.length} reads"
  IO.println s!"microseconds: prepare {(t₁-t₀)/1000}, buffered {(t₂-t₁)/1000}, left-fold {(t₃-t₂)/1000}, streamed {(t₄-t₃)/1000}, read {(t₅-t₄)/1000}"
  IO.println s!"{sample.length} identical sample reads (microseconds): explicit source rows {(t₇-t₆)/1000}, prepared output axis {(t₈-t₇)/1000}"

-- Pass the axis dimension and time as function arguments so the compiler
-- cannot pre-evaluate the closed expression before its timed section.
@[noinline] private def physicalReads (atlas : Atlas false) (n phase : Nat) : IO Unit := do
  let full : Slice n := span 0 (n-1 : Nat)
  let p : Cover n n := [⟨full,full⟩]
  let q : Cover n n := [⟨span 0 0,span 100 199⟩]
  let z : Cover n n := [⟨span (n-1 : Nat) (n-1 : Nat),span 751 1250⟩]
  let indices := List.range 2048
  let coordinate := fun (i : Nat) =>
    add (1,3) (IndexedStrips.Tight2.translation (dx false) (dy false) (3*(i : Int),0))
  let sites := indices.map coordinate
  let t₁ ← IO.monoNanosNow
  let expr := branches (span 1 1) p q z
  let scene := (Scene.mk expr 0).advance phase
  let t₂ ← IO.monoNanosNow
  let axis := (Stream.evalAxis expr).val
  let t₃ ← IO.monoNanosNow
  let frame := atlas.atTime scene.time
  let view := IndexedStrips.Tight2.view (dx false) (dy false) frame.left (bottomAt false scene.time)
    (fun b => frame.read (lanes axis b))
  let t₄ ← IO.monoNanosNow
  let point := view (coordinate 751)
  let t₅ ← IO.monoNanosNow
  let retained := sites.map view
  let t₆ ← IO.monoNanosNow
  let whole := Stream.window atlas scene sites
  let t₇ ← IO.monoNanosNow
  let old := scene.window atlas sites
  let t₈ ← IO.monoNanosNow
  let direct := Stream.windowDirect false scene sites
  let t₉ ← IO.monoNanosNow
  let glyphRead := fun bit => (atlas.atTime phase).read (outputGlyph bit) (1,3)
  let expected := indices.map fun i => glyphRead ((100 ≤ i && i ≤ 199) || (751 ≤ i && i ≤ 1250))
  unless endpoints axis == [(100,199),(751,1250)] && point && retained == expected &&
      whole == expected && old == expected && direct == expected && (whole.filter id).length == 600 do
    throw (IO.userError "prepared and one-shot physical windows differ from the named-slot oracle")
  IO.println s!"Life at {phase}, {n} slots, {sites.length} queried cells, 600 live"
  IO.println s!"nanoseconds with existing atlas and literals: DAG and future scene {t₂-t₁}, evaluate DAG {t₃-t₂}, prepare frame {t₄-t₃}, read one prepared point {t₅-t₄}"
  IO.println s!"window microseconds: reuse evaluated view {(t₆-t₅)/1000}, public streamed {(t₇-t₆)/1000}, original {(t₈-t₇)/1000}, atlas-free {(t₉-t₈)/1000}"

private def benchmarks : IO Unit := do
  let k := 96
  let n := 2*k
  let even := sparseAxis n k 0
  let odd := sparseAxis n k 1
  let blocked : Cover n 3 := List.replicate 64 ⟨odd,span 0 2⟩ ++ [⟨even,span 1 1⟩]
  benchCase "interleaved misses" even blocked [(1,1)] (List.finRange 3)
  let shape : Slice 2048 := sparseAxis 2048 96 0
  let boxes : Cover 1 2048 := List.replicate 384 ⟨span 0 0,shape⟩
  let separated := (List.range 96).map fun (i : Nat) => ((2*(i : Int)), 2*(i : Int))
  benchCase "repeated images" (span 0 0) boxes separated (List.finRange 2048)
  let count := 768
  -- Interleaving output addresses makes repeated left-fold merging expensive.
  let scrambled := (List.range count).map fun i => 2*((i*193)%count)
  let disjoint : Cover 1 (2*count) := scrambled.map fun (i : Nat) => ⟨span 0 0,span i i⟩
  let expected := (List.range count).map fun (i : Nat) => ((2*(i : Int)), 2*(i : Int))
  benchCase "disjoint images" (span 0 0) disjoint expected (List.finRange (2*count))
  physicalReads (Atlas.build false) (10^12) (10^15+1)

-- Each hit contributes one isolated output run. None can be absorbed, so the
-- merge-input charge at a power of two can also be checked on actual tiles.
private def checkMergeWork : IO Unit := do
  let input := Stream.Axis.prepare (span (n := 1) 0 0)
  let none : List (Stream.Tile 1 0) := []
  unless Stream.projectCharge input Stream.Axis.runCount [] none == 0 do
    throw (IO.userError "empty projection incurred merge work")
  for k in [:7] do
    let h := 2^k
    let tiles : List (Stream.Tile 1 (2*h)) := (List.range h).map fun i =>
      ⟨input,Stream.Axis.prepare (span (2*i : Nat) (2*i : Nat))⟩
    unless Stream.projectCharge input Stream.Axis.runCount [] tiles == k*h &&
        Stream.projectCharge input (fun _ => 1) [] tiles == 2*(h-1) &&
        (Stream.project input tiles).runCount == h do
      throw (IO.userError s!"isolated-run charge mismatch for {h} hits")
  IO.println "empty charge and seven power-of-two projections agree with exact merge-input counts"

def main (args : List String) : IO Unit := do
  if args == ["bench"] then return ← benchmarks
  checkMergeWork
  projectSmall
  composeSmall
  programs (Atlas.build false)
