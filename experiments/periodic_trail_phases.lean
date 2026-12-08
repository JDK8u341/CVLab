import CVLab.PeriodicTrailDistance

open CVLab CVLab.PeriodicColumns
open CVLab.PeriodicColumns.FrontInverse (Reading)

private def trace (p mask horizon : Nat) : Array (Row p × Row p) := Id.run do
  let mut front : Row p := fun i => mask.testBit i.val
  let mut back : Row p := fun _ => false
  let mut states := #[(front,back)]
  for _ in [:horizon] do
    let f := front
    let b := back
    let nextFront : Array Bool := (List.finRange (p+1)).toArray.map fun i =>
      rowErode (fun x => f (residue p x)) i.val
    let nextBack : Array Bool := (List.finRange (p+1)).toArray.map fun i =>
      trailStep (fun x => f (residue p x)) (fun x => b (residue p x)) i.val
    front := fun i => nextFront[i.val]!
    back := fun i => nextBack[i.val]!
    states := states.push (front,back)
  return states

private def phaseCheck (p : Nat) : IO Nat := do
  let mut checks := 0
  for mask in [:2^(p+1)] do
    let row : Row p := fun i => mask.testBit i.val
    let sparse := SparseRow.encode p row
    let actual := trace p mask 20
    for i in List.finRange (p+1) do
      let x : Int := (i.val : Int)-(p+1 : Nat)
      let branch := (TrailInverse.Branch.ofSparse sparse x).val
      for age in [:21] do
        let expected := actual[age]!.2 i
        let q : TrailDistance.Query := ⟨age,true,expected,false⟩
        unless q.branchRead branch == expected do
          throw (IO.userError s!"Distance formula mismatch at period {p+1}, mask {mask}, age {age}, column {x}")
        if age%4 == 1 then
          unless expected == (leadingRow row age x || TrailPhases.terminalOne row (age/4) x) do
            throw (IO.userError s!"Phase-one exception mismatch at period {p+1}, mask {mask}, age {age}")
        if let some reduction := TrailPhases.reduce p age then
          unless expected == reduction.read row x do
            throw (IO.userError s!"Automatic phase reduction mismatch at period {p+1}, mask {mask}, age {age}")
        checks := checks+1
  return checks

private def reference (p : Nat) (front back : List Reading) : Option Nat :=
  let scores := (List.range (2^(p+1))).filterMap fun mask =>
    let row : Row p := fun i => mask.testBit i.val
    let actual := trace p mask 3
    if (front.all fun q => leadingRow row q.age q.column == q.live) &&
      (back.all fun q => actual[q.age]!.2 (residue p q.column) == q.live) then
      some (FrontInverse.zeroCount row)
    else none
  scores.min?

private def compilerCheck (p : Nat) : IO Nat := do
  let origin : Int := -13
  let mut successes := 0
  for flags in [:32] do
    let front : List Reading := [⟨-2,0,flags.testBit 0,true⟩,⟨1,2,flags.testBit 1,false⟩]
    let back : List Reading := [⟨0,1,flags.testBit 2,true⟩,⟨-1,3,flags.testBit 3,false⟩,⟨2,0,flags.testBit 4,true⟩]
    match TrailPhases.compile p origin front back with
    | .error _ => throw (IO.userError "The compiler rejected a supported age")
    | .ok actual =>
      unless actual.map (fun program => FrontInverse.zeroCount program.row.alive) == reference p front back do
        throw (IO.userError s!"Unannotated inverse mismatch for period {p+1} and flag mask {flags}")
      if let some program := actual then
        successes := successes+1
        for high in [false,true] do
          let rule := planarRule high
          unless front.all (fun q => evolve rule q.age program.initial (q.site origin) == q.live) &&
            back.all (fun q => evolve rule q.age program.initial (TrailInverse.trailSite origin q) == q.live) do
            throw (IO.userError "A compiled automatic request disagreed with planar evolution")
  return successes

private def exceptionCheck : IO Unit := do
  let row : Row 7 := fun i => i.val != 4
  unless !(leadingRow row 5 0) && TrailPhases.terminalOne row 1 0 && (trace 7 239 5)[5]!.2 ⟨0,by decide⟩ do
    throw (IO.userError "The terminal exception must survive at the exact circumference threshold")
  let exceptional : Reading := ⟨0,5,true,true⟩
  match TrailPhases.compile 7 0 [] [exceptional],TrailPhases.compile 6 0 [] [exceptional] with
  | .error unsupported,.ok (some _) =>
    unless unsupported.age == 5 do throw (IO.userError "The reported unsupported age should be 5")
  | _,_ => throw (IO.userError "The phase-one support test must respect the strict circumference bound")
  match TrailPhases.compile 7 0 [] [⟨0,0,true,true⟩] with
  | .ok none => pure ()
  | _ => throw (IO.userError "An impossible supported read must be reported as infeasible")

private def hugeCheck : IO Unit := do
  let period : Nat := 2^90
  let origin : Int := -(10^70)
  let x : Int := (period/2 : Nat)-(10^60)*(period : Int)
  let age := 4*(period/32)+3
  let late := 10^100+31
  let front : List Reading := [⟨0,0,false,true⟩]
  let back : List Reading := [⟨x,age,true,false⟩,⟨x,late,false,true⟩,⟨x,late+1,false,false⟩]
  let start ← IO.monoNanosNow
  let .ok (some program) := TrailPhases.compile (period-1) origin front back
    | throw (IO.userError "The large unannotated mixed request should have a sparse common witness")
  let built ← IO.monoNanosNow
  let bits := TrailInverse.replay program front back
  let done ← IO.monoNanosNow
  unless bits == ([false],[true,false,false]) do throw (IO.userError "Unexpected large-period replay")
  for high in [false,true] do
    unless (back.map fun q => (program.advance q.age).read high (TrailInverse.trailSite origin q)) == bits.2 do
      throw (IO.userError "Large-period automatic replay must agree with the total decoder")
  IO.println s!"Period 2^90, ages above 10^100, no annotations. Compile {(built-start)/1000} μs. Four indexed reads {(done-built)/1000} μs."

private def distanceCheck (p : Nat) : IO Nat := do
  let origin : Int := 17
  let x : Int := -23
  let i := residue p x
  let traces := (List.range (2^(p+1))).map fun mask =>
    (FrontInverse.zeroCount (fun j : Fin (p+1) => mask.testBit j.val),trace p mask 7)
  let mut successes := 0
  for flags in [:256] do
    let qs : List TrailDistance.Query := [⟨0,false,flags.testBit 0,false⟩,⟨3,false,flags.testBit 1,true⟩,
      ⟨1,true,flags.testBit 2,true⟩,⟨2,true,flags.testBit 3,false⟩,⟨3,true,flags.testBit 4,true⟩,
      ⟨4,true,flags.testBit 5,false⟩,⟨5,true,flags.testBit 6,true⟩,⟨7,true,flags.testBit 7,false⟩]
    let expected := (traces.filterMap fun (score,frames) =>
      if qs.all fun q => (if q.trail then frames[q.age]!.2 i else frames[q.age]!.1 i) == q.live then
        some score
      else none).min?
    let pairs := TrailDistance.compile p origin x qs
    let actual := TrailDistance.compileInterval p origin x qs
    let holes (program : FrontProgram p) := FrontInverse.zeroCount program.row.alive
    unless actual.map holes == expected && pairs.map holes == expected do
      throw (IO.userError s!"Same-column minimum mismatch at period {p+1}, flag mask {flags}")
    if let some program := actual then
      successes := successes+1
      let shared := TrailDistance.replayInitial program x qs
      unless shared == qs.map TrailDistance.Query.live &&
        shared == TrailDistance.replayInitial program x (qs.take 3) ++ TrailDistance.replayInitial program x (qs.drop 3) do
        throw (IO.userError "Batch and composed same-column replay must agree")
      for small in [:p+1] do
        let cap : TrailDistance.DistanceInterval := ⟨0,p+2⟩
        let first := TrailDistance.restrictDistances small cap (qs.take 3)
        let second := TrailDistance.restrictDistances small cap (qs.drop 3)
        unless first.intersect second == TrailDistance.restrictDistances small cap qs do
          throw (IO.userError "Intersecting cached group summaries must reproduce the exact ordered fold")
      for high in [false,true] do
        unless qs.all (fun q => (program.advance q.age).read high (q.site origin x) == q.live) do
          throw (IO.userError "A same-column witness disagreed with the indexed planar decoder")
  return successes

private def jointChecks : IO Unit := do
  let front : TrailDistance.Query := ⟨2,false,true,false⟩
  let trail : TrailDistance.Query := ⟨2,true,true,true⟩
  unless (TrailDistance.compile 7 5 0 [front]).isSome && (TrailDistance.compile 7 5 0 [trail]).isSome &&
    (TrailDistance.compile 7 5 0 [front,trail]).isNone do
    throw (IO.userError "The two probes must be individually feasible but jointly infeasible")
  let terminal : List TrailDistance.Query := [⟨4,true,true,false⟩,⟨5,false,false,false⟩,⟨5,true,true,true⟩]
  let one := TrailDistance.compile 7 (-5) (-23) terminal
  let two := TrailDistance.compile 8 (-5) (-23) terminal
  unless one.map (fun program => FrontInverse.zeroCount program.row.alive) == some 1 &&
    two.map (fun program => FrontInverse.zeroCount program.row.alive) == some 2 do
    throw (IO.userError "The terminal run must distinguish coincident endpoints from distinct endpoints")
  let q : TrailDistance.Query := ⟨4,true,true,false⟩
  let i : Fin 8 := 0
  for mask in [223,239] do
    let sparse := SparseRow.encode 7 (fun j => mask.testBit j.val)
    let branch := (TrailInverse.Branch.ofSparse sparse 0).val
    unless (trace 7 mask 4)[4]!.2 i && q.branchRead branch do
      throw (IO.userError "The asymmetric and equal-distance phase-zero cases must both light up")

private def hugeDistanceCheck : IO Unit := do
  let period : Nat := 2^90
  let origin : Int := -(10^70)
  let x : Int := -(10^60)*(period : Int)+19
  let age := period/4+2
  let late := 10^100
  let qs : List TrailDistance.Query := [⟨age-1,false,true,true⟩,⟨age,true,true,false⟩,
    ⟨age,false,false,false⟩,⟨late+1,true,false,true⟩]
  let start ← IO.monoNanosNow
  let some program := TrailDistance.compile (period-1) origin x qs
    | throw (IO.userError "The even-phase measurements should have a common witness")
  let built ← IO.monoNanosNow
  unless TrailDistance.replayInitial program x qs == qs.map TrailDistance.Query.live do
    throw (IO.userError "The large same-column result failed shared replay")
  let shared ← IO.monoNanosNow
  for high in [false,true] do
    unless qs.all (fun q => (program.advance q.age).read high (q.site origin x) == q.live) do
      throw (IO.userError "The large same-column result failed indexed replay")
  let done ← IO.monoNanosNow
  IO.println s!"Same column, period 2^90 and ages above 10^100. Compile {(built-start)/1000} μs. Four shared reads {(shared-built)/1000} μs. Eight planar indexed reads {(done-shared)/1000} μs."
  let repeated := (List.replicate 64 qs).flatten
  let startBatch ← IO.monoNanosNow
  let batch := TrailDistance.replayInitial program x repeated
  let endBatch ← IO.monoNanosNow
  let separate := repeated.flatMap fun q => TrailDistance.replayInitial program x [q]
  let endSeparate ← IO.monoNanosNow
  unless batch == separate && batch == repeated.map TrailDistance.Query.live do
    throw (IO.userError "Shared and separate same-column replay disagree at the large period")
  IO.println s!"256 reads with one endpoint lookup {(endBatch-startBatch)/1000} μs, or separate lookups {(endSeparate-endBatch)/1000} μs."

private def intervalCheck : IO Unit := do
  let period : Nat := 2^90
  let origin : Int := 10^71
  let x : Int := -(10^61)*(period : Int)+37
  let terminal := 4*(period/32)+1
  let decoys : List TrailDistance.Query := (List.range 64).map fun k => ⟨4*(k+2)+2,true,false,k%2 == 1⟩
  let qs := decoys ++ [⟨terminal,false,false,true⟩,⟨terminal,true,true,false⟩]
  let start ← IO.monoNanosNow
  let some pairs := TrailDistance.compile (period-1) origin x qs
    | throw (IO.userError "The pair comparison should find the two-hole terminal run")
  let between ← IO.monoNanosNow
  let some faster := TrailDistance.compileInterval (period-1) origin x qs
    | throw (IO.userError "The interval intersection should find the two-hole terminal run")
  let done ← IO.monoNanosNow
  let expected := qs.map TrailDistance.Query.live
  for program in [pairs,faster] do
    unless TrailDistance.replayInitial program x qs == expected do
      throw (IO.userError "Large-period terminal replay disagreed with the requirements")
    unless !(program.row.alive (residue (period-1) (x-(terminal-1 : Nat)))) &&
      !(program.row.alive (residue (period-1) (x+(terminal-1 : Nat)))) do
      throw (IO.userError "Both distinct terminal endpoints must be dead")
  for high in [false,true] do
    unless qs.all (fun q => (faster.advance q.age).read high (q.site origin x) == q.live) do
      throw (IO.userError "The interval result disagreed with the indexed planar decoder")
  IO.println s!"66 queries, two required holes in period 2^90. Pair search {(between-start)/1000} μs. Interval search {(done-between)/1000} μs."

def main : IO Unit := do
  let mut checks := 0
  let mut successes := 0
  let mut distances := 0
  for p in [:6] do
    checks := checks+(← phaseCheck p)
    successes := successes+(← compilerCheck p)
    distances := distances+(← distanceCheck p)
  exceptionCheck
  jointChecks
  hugeCheck
  hugeDistanceCheck
  intervalCheck
  IO.println s!"Checked {checks} seed/age/residue combinations. 192 automatic mixtures matched exhaustive minima, with {successes} successes replayed under both rules."
  IO.println s!"1536 same-column mixtures matched exhaustive minima. {distances} successes replayed under both rules."
