import CVLab.HickersonOrbitIdentity

open CVLab CVLab.Hickerson

private abbrev Cells := Std.HashSet Point

-- Decode the archived table directly: bit zero is column -4, otherRows are
-- consecutive rows, and the panel exit code stores horizontal carry plus two.
private def physical (origin : Point) (word : List Label) : Cells := Id.run do
  let mut x := origin.1
  let mut y := origin.2
  let mut cells : Cells := {}
  for label in word do
    let data := (component label).panel
    for row in data.firstRow :: data.otherRows do
      for i in [:row.log2+1] do
        if row.testBit i then cells := cells.insert (x+(i : Int)-4,y)
      y := y+1
    x := x+(data.exitCode.val : Int)-2
  return cells

-- A bounded test oracle following only real outgoing edges. It is not a
-- strategy for reading any of the words from its physical configuration.
private def completed : Nat → Label → List (List Label)
  | 0,_ => []
  | fuel+1,label =>
    let c := component label
    if c.finish then [[label]] else
      c.followers.flatMap fun next => (completed fuel next).map (label :: ·)

private def shortWords : List (List Label) := ((List.finRange 63).filter (fun i => (component i).start)).flatMap (completed 7)

private def lifeStep (seed : Cells) : Cells := Id.run do
  let mut counts : Std.HashMap Point Nat := {}
  for p in seed do
    for d in ([(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)] : List Point) do
      let q := add p d
      counts := counts.insert q (counts.getD q 0+1)
  let mut cells : Cells := {}
  for (p,around) in counts do
    if around == 3 || (around == 2 && seed.contains p) then cells := cells.insert p
  return cells


private def points (cells : Cells) : List Point :=
  cells.toList.mergeSort fun a b => a.2 < b.2 || (a.2 == b.2 && a.1 ≤ b.1)

private def canonicalShape (cells : Cells) : List Point :=
  let sorted := points cells
  sorted.map fun p => sub p sorted.head!

private def assertShapes : IO Unit := do
  let words := shortWords
  let mut shapes : Std.HashSet (List Point) := {}
  for w in words do
    let cells := physical (0,0) w
    unless !cells.isEmpty do throw (IO.userError "unexpected empty legal word")
    let key := canonicalShape cells
    if shapes.contains key then throw (IO.userError s!"two short words coincide up to arbitrary translation at {w}")
    shapes := shapes.insert key
  unless words.length == 207 && shapes.size == 207 do throw (IO.userError "missing short shape")
  IO.println "207 distinct absolute-support signatures after moving each word's first live cell to the origin"

private def placed (cells : Cells) (delta : Point) : Cells :=
  Std.HashSet.ofList (cells.toList.map fun p => add p delta)

-- Independently recover the origin of a different word for the next physical
-- phase. Both complete supports have to coincide after the computed translation.
private def phaseWord (w : List Label) (origin : Point) : IO (Point × List Label) := do
  let nextWord := w.map (fun a => (component a).nextPhase)
  let next := lifeStep (physical origin w)
  let form := physical (0,0) nextWord
  let anchor := sub (points next).head! (points form).head!
  unless nextWord != w && points next == points (physical anchor nextWord) do
    throw (IO.userError s!"archival next-phase witness failed for {w}")
  return (anchor,nextWord)

private structure Observation where
  origin : Point
  head : Label
  tail : List Label
  frame : TravelingFrameAlgebra.Frame
  code : Point × List Label
  cells : List Point

private def observe (origin : Point) (w : List Label) (offset : Point) (q : Int) (r : Nat) : IO Observation := do
  let a :: tail := w | throw (IO.userError "empty example")
  let seed := physical origin w
  let one := lifeStep seed
  let ordinary := #[seed,one,lifeStep one]
  let frame : TravelingFrameAlgebra.Frame := ⟨offset,3*q+(r : Int)⟩
  let actual := points (placed ordinary[r]! (offset.1-q,offset.2))
  let code := OrbitIdentity.normalize origin a tail frame
  unless points (physical code.1 code.2) == actual do
    throw (IO.userError s!"normal form changed physical support at {(w,origin,offset,frame.clock)}")
  return ⟨origin,a,tail,frame,code,actual⟩

private def checkActions : IO Unit := do
  let mut observations : List Observation := []
  let huge : Int := 10^40
  let origin : Point := (-17,12)
  let driftOrigin : Point := (-40,15)
  let mut examples : List (List Label) := [[0,24,7],[12,54,13]]
  for headId in ([4,10,14] : List Label) do
    let some sample := shortWords.find? (fun w => w.head? == some headId)
      | throw (IO.userError s!"missing requested start {headId}")
    examples := sample :: examples
  for w in examples do
    let (nextOrigin,nextWord) ← phaseWord w origin
    let mut positive := 0
    for q in ([-huge,-1,0,1,huge] : List Int) do
      let offset := (2*q+7,3-q)
      for r in [:3] do
        let base ← observe origin w offset q r
        let nextQ := if r == 0 then q-1 else q
        let alt ← observe nextOrigin nextWord offset nextQ ((r+2)%3)
        let differentOrigin ← observe driftOrigin w (add offset (sub origin driftOrigin)) q r
        let wrong ← observe driftOrigin nextWord offset q r
        unless base.cells == alt.cells && base.cells == differentOrigin.cells && base.cells != wrong.cells do
          throw (IO.userError s!"failed equivalent different history or nearby negative example for {w}")
        observations := base :: alt :: differentOrigin :: wrong :: observations
        positive := positive+1
    IO.println s!"word {w}: {positive} different-phase aliases and {positive} compensated origin changes"
  let mut hits := 0
  for a in observations do
    for b in observations do
      let physicalEq := a.cells == b.cells
      let decision := OrbitIdentity.sameOrbit a.origin b.origin a.head b.head a.tail b.tail a.frame b.frame
      unless physicalEq == (a.code == b.code) && decision == physicalEq do
        throw (IO.userError "different words/anchors/frames have incorrect identity decision")
      if physicalEq then hits := hits+1
  IO.println s!"{observations.length} framed histories, {observations.length^2} ordered checks, {hits} physical equalities"

def main : IO Unit := do
  assertShapes
  checkActions
