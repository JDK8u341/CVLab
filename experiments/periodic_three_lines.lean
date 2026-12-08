import CVLab.PeriodicThreeLines

open CVLab CVLab.PeriodicColumns CVLab.PeriodicColumns.ThreeLines

private abbrev Frame (p : Nat) := Row p × Row p × Row p × Row p

private def trace (p mask horizon : Nat) (rule : Rule) : Array (Frame p) := Id.run do
  let mut frame : Frame p := (fun i => mask.testBit i.val,fun _ => false,fun _ => false,fun _ => false)
  let mut frames := #[frame]
  let residues := (List.finRange (p+1)).toArray
  for _ in [:horizon] do
    let front := fun x => frame.1 (residue p x)
    let trail := fun x => frame.2.1 (residue p x)
    let inner := fun x => frame.2.2.1 (residue p x)
    let fourth := fun x => frame.2.2.2 (residue p x)
    let nextFront := residues.map fun i => rowErode front i.val
    let nextTrail := residues.map fun i => trailStep front trail i.val
    let nextInner := residues.map fun i => innerStep rule front trail inner i.val
    let nextFourth := residues.map fun i => innerStep rule trail inner fourth i.val
    frame := (fun i => nextFront[i.val]!,fun i => nextTrail[i.val]!,fun i => nextInner[i.val]!,
      fun i => nextFourth[i.val]!)
    frames := frames.push frame
  return frames

private def expectedRead (q : Reading) (frames : Array (Frame p)) : Bool :=
  let i := residue p q.column
  let state := frames[q.age]!
  match q with
  | .outer q => if q.query.trail then state.2.1 i else state.1 i
  | .inner .. => state.2.2.1 i
  | .fourth .. => state.2.2.2 i

private def phaseCheck (p : Nat) (masks : List Nat) : IO Nat := do
  let origin : Int := -26
  let mut checks := 0
  for mask in masks do
    let sparse := SparseRow.encode p (fun i => mask.testBit i.val)
    let program : FrontProgram p := ⟨sparse,origin,0⟩
    let lifeFrames := trace p mask 20 life
    let highFrames := trace p mask 20 highLife
    for i in List.finRange (p+1) do
      let x : Int := (i.val : Int)-3*(p+1 : Nat)
      let qs := (List.range 21).flatMap fun age =>
        [Reading.inner x age false (age%2 == 0),Reading.fourth x age false (age%2 == 1)]
      let bits := replayAt program x qs
      unless bits == qs.map (fun q => expectedRead q lifeFrames) && bits == qs.map (fun q => expectedRead q highFrames) do
        throw (IO.userError s!"An inner-line phase disagreed at period {p+1}, mask {mask}, column {x}")
      checks := checks+qs.length
  return checks

private def solveCheck (p : Nat) (fourth : Bool) : IO Nat := do
  let origin : Int := 12
  let reference := (List.range (2^(p+1))).map fun mask =>
    (FrontInverse.zeroCount (fun i : Fin (p+1) => mask.testBit i.val),trace p mask 9 life)
  let mut successes := 0
  for flags in [:128] do
    let x : Int := 3+2*(p+1 : Nat)
    let common : List Reading := [.outer ⟨-2,⟨0,false,flags.testBit 0,true⟩⟩,.inner 0 4 (flags.testBit 1) false,
      .outer ⟨0,⟨2,false,flags.testBit 2,true⟩⟩,.outer ⟨1,⟨2,true,flags.testBit 3,false⟩⟩]
    let qs := common ++ if fourth then
      [.fourth 3 5 (flags.testBit 4) true,.inner (-5) 2 (flags.testBit 5) false,
        .fourth x 2 (flags.testBit 6) false]
      else [.inner 3 5 (flags.testBit 4) true,.inner (-5) 2 (flags.testBit 5) false,
        .inner x 9 (flags.testBit 6) false]
    let expected := (reference.filterMap fun (count,frames) =>
      if qs.all fun q => expectedRead q frames == q.live then some count else none).min?
    unless solveHolesByRanges p qs == solveHoles p qs do
      throw (IO.userError s!"Range solver changed the chosen holes at period {p+1}, flags {flags}")
    let actual := compileDirect p origin qs
    unless actual.map (fun program => FrontInverse.zeroCount program.row.alive) == expected do
      throw (IO.userError s!"Mixed minimum disagreed at period {p+1}, fourth line {fourth}, flags {flags}")
    if let some program := actual then
      successes := successes+1
      for high in [false,true] do
        unless qs.all (fun q => (program.advance q.age).read high (q.site origin) == q.live) do
          throw (IO.userError "A mixed witness failed planar replay")
  return successes

private def terminalChecks : IO Unit := do
  let terminal : List Reading := [.outer ⟨-11,⟨2,false,true,false⟩⟩,.inner (-11) 4 true true]
  unless (solveHoles 5 terminal).map List.length == some 1 && (solveHoles 6 terminal).map List.length == some 2 do
    throw (IO.userError "The terminal observation must preserve coincident versus distinct endpoints")
  let liveLater : Reading := .outer ⟨-11,⟨3,false,true,false⟩⟩
  unless (solveHoles 6 [liveLater]).isSome && (solveHoles 6 (liveLater::terminal)).isNone do
    throw (IO.userError "The longer outer survival time must contradict the shared third-line terminal read")

private def fourthThresholdCheck : IO Unit := do
  let mut checks := 0
  for total in List.range' 2 63 do
    for left in List.range' 1 (total-1) do
      let right := total-left
      for age in [:81] do
        let expected := readFourthDistances left right age (-13)
        unless fourthDistanceRead left right age == expected do
          throw (IO.userError s!"Fourth-line cutoff changed the read at age {age}, distances {left}, {right}")
        checks := checks+1
  let k : Nat := 10^100
  let nearby := 4*k+3
  let survivor := 4*k+4
  let age := 4*k+9
  unless !(fourthDistanceRead nearby nearby age) && fourthDistanceRead survivor survivor age do
    throw (IO.userError "The large-clock fourth-line terminal pair must distinguish the two widths")
  IO.println s!"{checks} fourth-line cutoff reads matched the original interval reader. The terminal pair differed at age 4*10^100+9."

private def indexCheck (p : Nat) : IO Nat := do
  let first : List Reading := [.outer ⟨-2,⟨0,false,true,true⟩⟩,.inner 0 4 true false,
    .outer ⟨1,⟨2,true,false,false⟩⟩,.fourth 3 5 false true]
  let second : List Reading := [.inner (-5) 2 true false,.inner (3+2*(p+1 : Nat)) 9 false false,
    .fourth (-1) 3 false false]
  let mut checks := 0
  for start in List.finRange (p+1) do
    let a := GapIndex.prepare start first
    let b := GapIndex.prepare start second
    let joined := a.append b
    let direct := GapIndex.prepare start (first ++ second)
    unless joined.widths.size ≤ a.widths.size+b.widths.size do
      throw (IO.userError "Merging prepared widths increased their total count")
    for stop in List.finRange (p+1) do
      let expected := ThreeLines.allows (first ++ second) start stop
      unless joined.allows stop == expected && direct.allows stop == expected &&
          (a.allows stop && b.allows stop) == expected do
        throw (IO.userError s!"Composed width membership disagreed at period {p+1}, edge {start.val} → {stop.val}")
      if start.val < stop.val then
        unless joined.forward.any (·.contains stop.val) == expected &&
            direct.forward.any (·.contains stop.val) == expected do
          throw (IO.userError s!"Successor ranges disagreed at period {p+1}, edge {start.val} → {stop.val}")
      checks := checks+1
  return checks

private def fourthJointCheck : IO Unit := do
  let k : Nat := 10^100
  let age := 4*k+9
  let radius := 4*k+4
  let x : Int := -(10^140)
  let origin : Int := 10^110
  let live : Reading := .fourth x age true true
  let qs : List Reading := [.outer ⟨x,⟨radius-1,false,true,true⟩⟩,
    .outer ⟨x,⟨1,true,true,false⟩⟩,.inner x 1 true true,live]
  for (period,count) in [(2*radius,1),(2*radius+1,2)] do
    let p := period-1
    let start ← IO.monoNanosNow
    let some holes := solveHolesDirect p qs
      | throw (IO.userError "Expected a shared fourth-line terminal witness")
    let finished ← IO.monoNanosNow
    let required := [residue p (x-radius),residue p (x+radius)]
    unless holes.length == count && required.all holes.contains do
      throw (IO.userError "Fourth-line terminal witnesses must preserve coincident versus distinct endpoints")
    let program : FrontProgram p := ⟨SparseRow.ofZeros p holes,origin,0⟩
    unless replayAt program x qs == qs.map Reading.live do
      throw (IO.userError "Shared four-line replay disagreed with the requested values")
    for high in [false,true] do
      unless qs.all (fun q => (program.advance q.age).read high (q.site origin) == q.live) do
        throw (IO.userError "Fourth-line terminal witness failed planar replay")
    let conflicts := Reading.outer ⟨x,⟨radius,false,true,false⟩⟩
    unless (solveHolesDirect p [conflicts]).isSome && (solveHolesDirect p (conflicts::qs)).isNone do
      throw (IO.userError "A conflicting fourth-line terminal observation must fail joint admission")
    IO.println s!"Four-line terminal at 4*10^100+9 with period 8*10^100+{period-8*k}: {(directCandidates p qs).length} candidates, {count} dead residues, {(finished-start)/1000} μs."

private def hugeCheck (copies : Nat) : IO Unit := do
  let period : Nat := 2^90
  let p := period-1
  let k := period/32
  let x : Int := -(period : Int)*10^61
  let y : Int := x+(period/2 : Nat)
  let origin : Int := -(10^75)
  let radius := 4*k+3
  let qs : List Reading := [.outer ⟨x,⟨4*k+2,false,true,true⟩⟩,.inner x (4*k+4) true false,
    .outer ⟨y,⟨4*k+2,false,true,false⟩⟩,.inner y (4*k+4) true true,
    .outer ⟨x,⟨4*k+3,true,true,false⟩⟩,.inner x (10^100+1) false true,
    .inner (y+(period : Int)*10^52) (4*k+4) true true]
  let repeated := List.replicate copies (Reading.inner x (10^100+1) false true) ++ qs
  let start ← IO.monoNanosNow
  let old := solveHoles p repeated
  let afterMatrix ← IO.monoNanosNow
  let some holes := solveHolesByRanges p repeated
    | throw (IO.userError "The large three-line request should have a sparse joint witness")
  let done ← IO.monoNanosNow
  unless old == some holes do
    throw (IO.userError "The range solver changed the large witness")
  let directStart ← IO.monoNanosNow
  let direct := solveHolesDirect p repeated
  let directDone ← IO.monoNanosNow
  unless direct == some holes do
    throw (IO.userError "The direct directory did not recover the four forced endpoints")
  let forced := [residue p (x-radius),residue p (x+radius),residue p (y-radius),residue p (y+radius)]
  unless holes.length == 4 && forced.all holes.contains do
    throw (IO.userError "The two distant terminal probes must require their four exact endpoints")
  let program : FrontProgram p := ⟨SparseRow.ofZeros p holes,origin,0⟩
  for high in [false,true] do
    unless qs.all (fun q => (program.advance q.age).read high (q.site origin) == q.live) do
      throw (IO.userError "The large minimum seed disagreed with the total planar reader")
  let atX := qs.filter fun q => q.column == x
  unless replayAt program x atX == atX.map Reading.live do
    throw (IO.userError "Shared three-line replay disagreed with the physical checks")
  let candidates := TrailColumns.candidates p (layout repeated)
  let compact := directCandidates p repeated
  let (blocked,forward) := candidates.foldl (fun (blocked,forward) start =>
    let index := GapIndex.prepare start repeated
    (blocked+index.widths.size,forward+index.forward.length)) (0,0)
  IO.println s!"Period 2^90, {repeated.length} mixed probes, ages above 10^100, four forced dead residues and {candidates.length} candidates. Matrix {(afterMatrix-start)/1000} μs, ranges {(done-afterMatrix)/1000} μs."
  IO.println s!"Interval index stored {blocked} forbidden width intervals and {forward} allowed forward ranges for {candidates.length^2} possible edges."
  IO.println s!"Direct cuts left {compact.length} candidates and solved in {(directDone-directStart)/1000} μs."
  let lateColumn := x+(period/4 : Nat)
  let late := (List.range 8).map fun i => Reading.inner lateColumn (period+64+40*i) false (i%2 == 0)
  let extra := qs ++ late
  let rangeStart ← IO.monoNanosNow
  let legacyExtra := solveHolesByRanges p extra
  let rangeDone ← IO.monoNanosNow
  let directExtra := solveHolesDirect p extra
  let compactDone ← IO.monoNanosNow
  let legacySize := (TrailColumns.candidates p (layout extra)).length
  let compactSize := (directCandidates p extra).length
  unless legacyExtra == some holes && directExtra == some holes && compactSize < legacySize do
    throw (IO.userError "Discarding out-of-period cuts did not preserve the four-endpoint witness")
  for high in [false,true] do
    unless late.all (fun q => (program.advance q.age).read high (q.site origin) == q.live) do
      throw (IO.userError "A discarded cut failed physical replay")
  IO.println s!"Eight added late probes: old directory {legacySize} candidates and {(rangeDone-rangeStart)/1000} μs, direct directory {compactSize} candidates and {(compactDone-rangeDone)/1000} μs. Both use range minima."

def main (args : List String) : IO Unit := do
  let mut checks := 0
  let mut successes := 0
  let mut fourthSuccesses := 0
  let mut edges := 0
  for p in [:7] do
    checks := checks+(← phaseCheck p (List.range (2^(p+1))))
    successes := successes+(← solveCheck p false)
    fourthSuccesses := fourthSuccesses+(← solveCheck p true)
    edges := edges+(← indexCheck p)
  checks := checks+(← phaseCheck 35 [0,2^36-1,2^36-2,2^36-1-2^17-2^35,2^25-1,2^34-1])
  terminalChecks
  fourthThresholdCheck
  fourthJointCheck
  hugeCheck (args.head?.bind String.toNat? |>.getD 128)
  IO.println s!"{checks} third- and fourth-line reads matched both independent traces. For 896 three-line and 896 four-line batches, the original range directory retained the matrix solver's full result and the direct directory matched exhaustive minima. {successes} three-line and {fourthSuccesses} four-line witnesses passed planar replay. {edges} edges matched both direct and merged indexes."
