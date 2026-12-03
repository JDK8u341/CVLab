import CVLab.TravelingReturnQueries
import CVLab.TravelingFrameAlgebra
import CVLab.HickersonFamilies

open CVLab TravelingReturnClock

private abbrev Cells := Std.HashSet Point

-- Decode raw component-table rows independently from StackAlphabet.render.
-- In the Hickerson source, bit zero is four columns left of each panel anchor.
private def hickCells (word : List Hickerson.Label) : Cells := Id.run do
  let mut cells : Cells := {}
  let mut col : Int := 0
  let mut row : Int := 0
  for label in word do
    let p := (Hickerson.component label).panel
    for bits in p.firstRow :: p.otherRows do
      for x in [:bits.log2+1] do
        if bits.testBit x then cells := cells.insert (col+(x : Int)-4,row)
      row := row+1
    col := col+(p.exitCode.val : Int)-2
  return cells

private def eight : List Point := [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]

private def next (high : Bool) (cells : Cells) : Cells := Id.run do
  let mut counts : Std.HashMap Point Nat := {}
  for p in cells do
    for delta in eight do
      let q := add p delta
      counts := counts.insert q (counts.getD q 0 + 1)
  let mut out : Cells := {}
  for (p,k) in counts do
    if k == 3 || (k == 2 && cells.contains p) || (high && k == 6 && !cells.contains p) then out := out.insert p
  return out

private def translated (cells : Cells) (v : Point) :=
  Std.HashSet.ofList (cells.toList.map (fun p => add p v))

-- Probe an entire finite support, nearby dead examples, distant exterior,
-- and the same site twice to check preservation of window order/duplication.
private def checkWindow (r : Rule) (period : Nat) (drift : Point) (z : Int)
    (source : Config) (cells : Cells) (anchor : Point) : IO Nat := do
  let support := cells.toList
  let extras := (support.take 12).flatMap fun p => eight.map (fun d => add p d)
  let points := anchor :: (support ++ extras ++ [add anchor (200,200),anchor])
  unless readWindow r period drift z source points == points.map cells.contains &&
      (readWindow r period drift z source []).isEmpty do
    throw (IO.userError s!"actual output window differs at signed time {z}")
  return points.length

-- Check the exact translated square, then mask out everything else in the
-- source and rerun the actual query. The square is a sufficient query set.
private def checkSites (r : Rule) (period residue : Nat) (drift dist p : Point) (z : Int)
    (source : Config) (expected : Bool) : IO Unit := do
  let center := (p.1-dist.1,p.2-dist.2)
  let edge := 2*residue+1
  let square := (List.range edge).flatMap fun (x : Nat) => (List.range edge).map fun (y : Nat) =>
    (center.1+(x : Int)-(residue : Int),center.2+(y : Int)-(residue : Int))
  let sites := oracleSites period drift z p
  let opened := Std.HashSet.ofList sites
  unless sites.length == edge^2 && opened.size == sites.length && square.all opened.contains do
    throw (IO.userError s!"oracle sites fail square, cardinality or distinctness at time {z}, site {p}")
  let isolated := fun q => opened.contains q && source q
  unless readWindow r period drift z isolated [p] == [expected] do
    throw (IO.userError "restriction to advertised input cells changed output bit")

-- The chosen live point lies alternately on the left, right, top and bottom
-- edge. Check every position of each nonsquare rectangle against the sparse state.
private def checkRects (r : Rule) (period : Nat) (drift : Point) (z : Int)
    (source : Config) (cells : Cells) (p : Point) : IO Unit := do
  for d in ([(0,1),(6,1),(3,0),(3,2)] : List Point) do
    let origin := (p.1-d.1,p.2-d.2)
    let patch := readRect r period drift z source origin 7 3
    for y in List.finRange 3 do
      for x in List.finRange 7 do
        let point := (origin.1+(x.val : Int),origin.2+(y.val : Int))
        unless patch[y][x] == cells.contains point do
          throw (IO.userError s!"7×3 window differs at {point} (origin {origin}, signed time {z})")

private def orbit (name : String) (high : Bool) (period : Nat) (drift : Point)
    (source : Config) (seed : Cells) : IO Unit := do
  let rule := if high then highLife else life
  let mut states := #[seed]
  let mut current := seed
  let mut reads := 0
  -- Ordinary step-by-step oracle covers three complete periods and their boundaries.
  for t in [:3*period+1] do
    if t > 0 then
      current := next high current
      states := states.push current
    reads := reads + (← checkWindow rule period drift (t : Int) source current (0,0))
  let back := translated seed drift
  unless states[period]!.size == back.size && states[period]!.toList.all back.contains do
    throw (IO.userError s!"independent finite evolution misses certified period for {name}")
  let large : Int := 10^40
  let mut cones := 0
  let mut rectangleCells := 0
  for q in ([-large,-2,-1,0,1,2,large] : List Int) do
    let dist := (q*drift.1,q*drift.2)
    for s in [:period] do
      -- Form z from an independently chosen quotient and residue; do not
      -- ask the implementation how many cycles or residual steps to expect.
      let z := q*(period : Int)+(s : Int)
      let cells := translated states[s]! dist
      reads := reads + (← checkWindow rule period drift z source cells dist)
      let points := cells.toList.take 1 ++ [add dist (200,200)]
      for p in points do
        checkSites rule period s drift dist p z source (cells.contains p)
        cones := cones+1
      if q == -large || q == large then
        let some p := cells.toList.head? | throw (IO.userError "missing live edge witness")
        checkRects rule period drift z source cells p
        rectangleCells := rectangleCells+4*7*3
  -- These two exact signed clocks also exercise residues other than zero
  -- for period three. The early prefix above supplies the residual states.
  for z in [-large,large] do
    let q := z/(period : Int)
    let s := (z%(period : Int)).toNat
    let dist := (q*drift.1,q*drift.2)
    let cells := translated states[s]! dist
    reads := reads + (← checkWindow rule period drift z source cells dist)
  IO.println s!"{name}: {seed.size} live seed cells, {3*period} direct steps, {reads} window bits, {cones} exact oracle squares, {rectangleCells} rectangular cells"

-- The minima specify the only possible displacement between two nonempty
-- finite supports. Sorting the full translated coordinates decides whether
-- any translation, of arbitrarily large magnitude, can identify the phases.
private def coordinates (cells : Cells) := cells.toList.mergeSort fun a b =>
  a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

private def relativeShape (cells : Cells) : List Point :=
  let pts := coordinates cells
  let anchor := pts.head!
  pts.map fun p => sub p anchor

private def sourceExample (name : String) (word : List Hickerson.Label) (population : Nat) : IO Unit := do
  let seed := hickCells word
  let source := Hickerson.alphabet.render (0,0) word
  let one := next false seed
  let two := next false one
  let phases := #[seed,one,two]
  let shapes := phases.toList.map relativeShape
  unless seed.size == population && shapes.eraseDups.length == 3 &&
      coordinates (next false two) == coordinates (translated seed (-1,0)) do
    throw (IO.userError s!"{name}: nonprimitive translation orbit or incorrect raw panels")
  let huge : Int := 10^40
  let mut placements : List (TravelingFrameAlgebra.Frame × Cells) := []
  for q in ([-huge,-2,0,3,huge] : List Int) do
    for s in [:3] do
      let k : Int := q+s
      -- Form three physically equivalent inputs explicitly. Also include a
      -- translated near miss and a translated copy of the next time phase.
      let inputs : List (Point × Int × Nat) := [((k,5),q,s),((k+1,5),q+1,s),
        ((k-huge,5),q-huge,s),((k+1,6),q+1,s),((k,5),q,(s+1)%3)]
      for (offset,cycles,residue) in inputs do
        let clock := 3*cycles+(residue : Int)
        let frame : TravelingFrameAlgebra.Frame := ⟨offset,clock⟩
        let displacement := (offset.1-cycles,offset.2)
        let cells := translated phases[residue]! displacement
        let actual := TravelingFrameAlgebra.act life 3 (-1,0) frame source
        let pts := cells.toList
        let sample := pts ++ (pts.take 4).flatMap (fun p => eight.map (add p)) ++ [(3*huge,7)]
        unless sample.all (fun p => actual p == cells.contains p) do
          throw (IO.userError s!"{name}: frame action differs from physical orbit at {clock}")
        placements := (frame,cells) :: placements
  let rows := placements.map fun (f,c) => (TravelingFrameAlgebra.normal 3 (-1,0) f,coordinates c)
  let mut equal := 0
  for (f,c) in rows do
    for (g,d) in rows do
      let physical := c == d
      unless physical == (f == g) do throw (IO.userError s!"{name}: frame equivalence lost a physical collision")
      if physical then equal := equal+1
  IO.println s!"{name}: phase populations {(phases.toList.map (·.size))}, all three distinct modulo arbitrary translation; {equal}/{rows.length^2} ordered frame pairs coincide"

def main : IO Unit := do
  for n in [0,2] do
    let word := Hickerson.familyWord n
    orbit s!"Hickerson familyWord {n}" false 3 (-1,0) (Hickerson.alphabet.render (0,0) word) (hickCells word)
  let glider : Cells := Std.HashSet.ofList [(1,0),(2,1),(0,2),(1,2),(2,2)]
  orbit "Life glider" false 4 (1,1) glider.contains glider
  orbit "HighLife glider" true 4 (1,1) glider.contains glider
  sourceExample "A0 E0 B0-" [0,24,7] 25
  sourceExample "C0 J0 C0-" [12,54,13] 88
