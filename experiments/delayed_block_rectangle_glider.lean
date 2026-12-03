import CVLab.DelayedBlockRectangleGlider

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open LifeHistory LifeHistory.RectangleCover

private def span (lo hi : Int) : Slice n :=
  if h : lo ≤ hi then ⟨[⟨lo,hi,h⟩]⟩ else ⟨[]⟩

private def literal (c : Cover l r) : Expr [] (.relation l r) :=
  .node (.literal c) .nil (.ret .here)

-- Both operands of chain refer to the one literal node.
private def squared (c : Cover n n) : Expr [] (.relation n n) :=
  .node (.literal c) .nil (.node .chain (.cons .here (.cons .here .nil)) (.ret .here))

private def origin (lane row : Int) : Point := (7*lane+4*row,4*row)

private def phaseCells : Nat → List Point
  | 0 => [(1,0),(2,1),(0,2),(1,2),(2,2)]
  | 1 => [(0,1),(1,2),(1,3),(2,1),(2,2)]
  | 2 => [(0,2),(1,3),(2,1),(2,2),(2,3)]
  | _ => [(1,1),(1,3),(2,2),(2,3),(3,2)]

private abbrev Cells := Std.HashSet Point

private def offsets : List Point :=
  [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]

-- Literal B3/S23 or B36/S23. Only the support and its one-cell
-- neighborhood can contain a live cell at the next generation.
private def nextCells (high : Bool) (cells : Cells) : Cells := Id.run do
  let mut candidates := cells
  for p in cells do
    for delta in offsets do candidates := candidates.insert (add p delta)
  let mut out : Cells := {}
  for p in candidates do
    let count := (offsets.filter fun delta => cells.contains (add p delta)).length
    if count == 3 || (cells.contains p && count == 2) || (!cells.contains p && high && count == 6) then
      out := out.insert p
  return out

-- Check a point against the five possible local cells. Invert the two
-- integer equations separately for each cell; no production phase-key routine.
private def phaseReference (active : Int → Int → Bool) (t : Nat) (site : Point) : Bool :=
  let d : Int := t/4
  (phaseCells (t%4)).any fun q =>
    let y := site.2 - d - q.2
    let x := site.1 - d - q.1 - y
    y%4 == 0 && x%7 == 0 && active (x/7) (y/4)

private def rectWindow (lo hi bottom top : Int) : List Point :=
  (List.range (hi-lo+1).toNat).flatMap fun (x : Nat) =>
    (List.range (top-bottom+1).toNat).map fun (y : Nat) => (lo+(x : Int),bottom+(y : Int))

private def checkSmall (name : String) (expr : Expr [] (.relation l r)) (activeSlots : List Point) : IO Unit := do
  let active := fun lane row => activeSlots.contains (lane,row)
  let compiled := Glider.compile expr
  let initial : Cells := Std.HashSet.ofList (activeSlots.flatMap fun slot =>
    (phaseCells 0).map fun q => add (origin slot.1 slot.2) q)
  let sites := rectWindow (-3) (7*l+4*r+5) (-3) (4*r+5)
  let mut count := 0
  for u in List.finRange l do
    for v in List.finRange r do
      unless entry compiled u v == active u.val v.val do throw (IO.userError s!"{name}: wrong compiled arc ({u},{v})")
  for high in [false,true] do
    let mut state := initial
    for t in [:9] do
      let got := (Glider.prepare compiled t).window sites
      let expected := sites.map state.contains
      unless got == expected && sites.map (phaseReference active t) == expected do
        throw (IO.userError s!"{name}: cell mismatch at generation {t}, HighLife={high}")
      unless state.size == 5*activeSlots.length do throw (IO.userError s!"{name}: wrong live count")
      count := count+sites.length
      state := nextCells high state
  IO.println s!"{name}: {activeSlots.length} occupied slots, {count} Life/HighLife site-generation checks"

private def sparseLarge : IO Unit := do
  let l : Nat := 10^37+3
  let r : Nat := 10^41+7
  let a : Int := l
  let b : Int := r
  let c : Cover l r := [
    ⟨span (-1) 1,span (b-3) (b+6)⟩,
    ⟨span (a-3) (a-1),span 1 3⟩,
    ⟨span (a-2) (a+1),span 2 4⟩]
  let expr := literal c
  let compiled := Glider.compile expr
  let active (u v : Int) := decide (0 ≤ u ∧ u < a ∧ 0 ≤ v ∧ v < b ∧
    ((u ≤ 1 ∧ b-3 ≤ v) ∨ (a-3 ≤ u ∧ 1 ≤ v ∧ v ≤ 3) ∨ (a-2 ≤ u ∧ 2 ≤ v ∧ v ≤ 4)))
  let slots : List Point :=
    [(0,b-1),(1,b-3),(2,b-1),(-1,b-1),(0,b),(a-3,1),(a-2,3),(a-1,4),(a,2),(a-3,4),(a-1,-1)]
  let offsetsWindow := rectWindow (-1) 4 (-1) 4
  let mut count := 0
  for phase in [:4] do
    let t : Nat := 4*10^70+phase
    let d : Int := t/4
    let sites := slots.flatMap fun slot =>
      offsetsWindow.map fun localSite => add (add (origin slot.1 slot.2) (d,d)) localSite
    let expected := sites.map (phaseReference active t)
    let view := Glider.prepare compiled t
    unless view.window sites == expected && Glider.window expr t sites == expected do
      throw (IO.userError s!"large sparse window at phase {phase}")
    for slot in slots do
      unless view.read (Glider.marker t slot.1 slot.2) == active slot.1 slot.2 do
        throw (IO.userError s!"large marker at {slot}, phase {phase}")
    count := count+sites.length
  IO.println s!"three clipped rectangles on {l} by {r}: {count} distant window readings and {4*slots.length} markers"

def main : IO Unit := do
  let rect : Cover 3 4 := [⟨span 0 1,span 1 2⟩,⟨span 1 2,span 2 3⟩]
  checkSmall "overlapping 3 by 4 cover" (literal rect) [(0,1),(0,2),(1,1),(1,2),(1,3),(2,2),(2,3)]
  let arcs : BooleanMatrix.Arcs 5 5 := [(0,1),(1,2),(2,3),(3,4),(4,0),(0,2)]
  checkSmall "shared two-step relation" (squared (ofArcs arcs)) [(0,2),(0,3),(1,3),(2,4),(3,0),(4,1),(4,2)]
  checkSmall "zero input axis" (literal ([] : Cover 0 3)) []
  sparseLarge
