import CVLab.PeriodicTrailCycle

open CVLab CVLab.PeriodicColumns CVLab.PeriodicColumns.TrailColumns

private def trace (p mask horizon : Nat) : Array (Row p × Row p) := Id.run do
  let mut front : Row p := fun i => mask.testBit i.val
  let mut trail : Row p := fun _ => false
  let mut frames := #[(front,trail)]
  for _ in [:horizon] do
    let outer := front
    let inner := trail
    let nextOuter := (List.finRange (p+1)).toArray.map fun i => rowErode (fun x => outer (residue p x)) i.val
    let nextInner := (List.finRange (p+1)).toArray.map fun i =>
      trailStep (fun x => outer (residue p x)) (fun x => inner (residue p x)) i.val
    front := fun i => nextOuter[i.val]!
    trail := fun i => nextInner[i.val]!
    frames := frames.push (front,trail)
  return frames

private def probesFor (p : Nat) (frames : Array (Row p × Row p)) : List Probe :=
  [(-21 : Int),-2,4,4+3*(p+1 : Nat)].flatMap fun x =>
    (List.range frames.size).flatMap fun age => [false,true].map fun trail =>
      let i := residue p x
      let bit := if trail then frames[age]!.2 i else frames[age]!.1 i
      ⟨x,⟨age,trail,bit,((age : Int)+x)%2 == 0⟩⟩

private def checkPeriod (p : Nat) : IO (Nat × Nat) := do
  let mut reads := 0
  let mut arcs := 0
  for mask in [:2^(p+1)] do
    let origin : Int := -19
    let qs := probesFor p (trace p mask 8)
    let holes := (List.finRange (p+1)).filter fun i => !mask.testBit i.val
    let short := compress p qs holes
    let directory := candidates p qs
    let program : FrontProgram p := ⟨SparseRow.ofZeros p short,origin,0⟩
    unless short.length ≤ holes.length && short.all (directory.contains) do
      throw (IO.userError s!"Noncanonical projection at period {p+1}, mask {mask}")
    let gaps := ringGaps short
    let reversed := short.reverse ++ short.take 1
    unless check p qs reversed && gaps.all (fun g => g.accepts qs) do
      throw (IO.userError s!"A consecutive pair rejected its own row at period {p+1}, mask {mask}")
    let flipped := qs.map fun q => { q with query := { q.query with live := !q.query.live } }
    if check p flipped short then
      throw (IO.userError s!"The certificate checker accepted flipped readings at period {p+1}, mask {mask}")
    for q in qs do
      if !short.isEmpty then
        unless (gaps.filterMap fun g => g.read q) == [q.query.live] do
          throw (IO.userError s!"An observation must belong to one half-open gap at period {p+1}, mask {mask}")
        arcs := arcs+1
      for high in [false,true] do
        unless (program.advance q.query.age).read high (q.site origin) == q.query.live do
          throw (IO.userError s!"The compressed planar witness disagrees at period {p+1}, mask {mask}")
      reads := reads+1
  return (reads,arcs)

private def jointConflict : IO Unit := do
  let trail : Probe := ⟨0,⟨2,true,true,false⟩⟩
  let front : List Probe := [⟨2,⟨0,false,true,true⟩⟩,⟨-2,⟨0,false,true,false⟩⟩]
  let fits (qs : List Probe) (mask : Nat) : Bool :=
    let frames := trace 7 mask 2
    qs.all fun q =>
      (if q.query.trail then frames[q.query.age]!.2 (residue 7 q.column)
        else frames[q.query.age]!.1 (residue 7 q.column)) == q.query.live
  let masks := List.range 256
  unless masks.any (fits [trail]) && masks.any (fits front) && !(masks.any (fits (trail::front))) &&
    (solveHoles 7 [trail]).isSome && (solveHoles 7 front).isSome && (solveHoles 7 (trail::front)).isNone do
    throw (IO.userError "Separately feasible columns must not conceal a shared endpoint conflict")

private def solverCheck (p : Nat) : IO Nat := do
  let origin : Int := 31
  let rows := (List.range (2^(p+1))).map fun mask =>
    (FrontInverse.zeroCount (fun i : Fin (p+1) => mask.testBit i.val),trace p mask 5)
  let mut successes := 0
  for flags in [:128] do
    let qs : List Probe := [⟨-6,⟨0,false,flags.testBit 0,false⟩⟩,⟨-2,⟨2,true,flags.testBit 1,true⟩⟩,
      ⟨0,⟨4,true,flags.testBit 2,false⟩⟩,⟨1,⟨1,false,flags.testBit 3,true⟩⟩,
      ⟨3,⟨0,false,flags.testBit 4,false⟩⟩,⟨4,⟨5,true,flags.testBit 5,false⟩⟩,
      ⟨4+3*(p+1 : Nat),⟨3,true,flags.testBit 6,true⟩⟩]
    let optimum := (rows.filterMap fun (count,frames) =>
      if qs.all fun q =>
        (if q.query.trail then frames[q.query.age]!.2 (residue p q.column)
          else frames[q.query.age]!.1 (residue p q.column)) == q.query.live then some count else none).min?
    let solved := solveHoles p qs
    unless solved.map List.length == optimum do
      throw (IO.userError s!"Minimum cycle disagreed at period {p+1}, observation mask {flags}")
    if let some holes := solved then
      let some program := TrailColumns.compile p origin qs
        | throw (IO.userError "A minimum cycle failed to compile")
      unless check p qs holes && some (FrontInverse.zeroCount program.row.alive) == optimum do
        throw (IO.userError "The chosen cycle failed validation")
      for high in [false,true] do
        unless qs.all (fun q => (program.advance q.query.age).read high (q.site origin) == q.query.live) do
          throw (IO.userError "A minimum cycle did not match planar replay")
      successes := successes+1
  return successes

private def graphCheck : IO Unit := do
  let pool : Array Nat := #[0,1,2]
  for edges in [:512] do
    let edge (a b : Nat) := edges.testBit (3*a+b)
    let reference := ((List.range 8).filterMap fun mask =>
      let path := pool.toList.filter fun i => mask.testBit i
      match path with
      | [] => none
      | start::rest =>
        if (List.zip path (rest ++ [start])).all (fun (a,b) => edge a b) then some path.length else none).min?
    unless (OrderedCycles.solveCached edge pool).map List.length == reference do
      throw (IO.userError s!"Ordered graph optimum disagreed for edge mask {edges}")

private def hugeCheck : IO Unit := do
  let period : Nat := 2^90
  let origin : Int := -(10^72)
  let p := period-1
  let holes := (List.range 4096).map fun k : Nat => residue p (10^12+(k : Int))
  let probes : List Probe := [⟨0,⟨2,true,false,true⟩⟩,⟨-1,⟨0,false,true,false⟩⟩,
    ⟨(period : Int)*10^40+7,⟨4,true,false,false⟩⟩,⟨17,⟨10^100+1,true,false,true⟩⟩,
    ⟨(period : Int)/2,⟨10^100,false,false,true⟩⟩]
  let before ← IO.monoNanosNow
  let short := compress p probes holes
  let after ← IO.monoNanosNow
  unless short.length == 1 do
    throw (IO.userError "All 4096 holes should lie in one equivalence segment")
  let old : FrontProgram p := ⟨SparseRow.ofZeros p holes,origin,0⟩
  let new : FrontProgram p := ⟨SparseRow.ofZeros p short,origin,0⟩
  for high in [false,true] do
    for q in probes do
      let address := q.site origin
      let age := q.query.age
      unless (old.advance age).read high address == q.query.live && (new.advance age).read high address == q.query.live do
        throw (IO.userError "The large compressed witness failed indexed replay")
  let checkStart ← IO.monoNanosNow
  unless check p probes short && (ringGaps short).all (fun g => g.accepts probes) do
    throw (IO.userError "The wraparound self-loop must cover and answer every probe")
  let checkEnd ← IO.monoNanosNow
  IO.println s!"Period 2^90, five probes, ages above 10^100. 4096 holes reduced to {short.length} in {(after-before)/1000} μs. Certificate checked in {(checkEnd-checkStart)/1000} μs."

private def hugeSolve : IO Unit := do
  let period : Nat := 2^90
  let p := period-1
  let x : Int := -(period : Int)*10^55
  let pinned : List Probe := (List.range 16).map fun i : Nat => ⟨x+12*i,⟨0,false,false,i%2 == 0⟩⟩
  let qs := pinned ++ [⟨x-2,⟨2,true,true,true⟩⟩,⟨x+3,⟨4,true,true,false⟩⟩,
    ⟨x+(period : Int)*10^60,⟨0,false,false,false⟩⟩,⟨x+4,⟨10^100+1,true,false,true⟩⟩]
  let start ← IO.monoNanosNow
  let some answer := solveHoles p qs
    | throw (IO.userError "The large probe collection should admit a joint cycle")
  let done ← IO.monoNanosNow
  let expected := (List.range 16).map fun i : Nat => residue p (x+12*i)
  unless answer == expected && check p qs answer do
    throw (IO.userError "The optimal cycle should use exactly the sixteen shared endpoints")
  let origin : Int := -(10^75)
  let program : FrontProgram p := ⟨SparseRow.ofZeros p answer,origin,0⟩
  for high in [false,true] do
    unless qs.all (fun q => (program.advance q.query.age).read high (q.site origin) == q.query.live) do
      throw (IO.userError "The large minimum cycle failed indexed planar replay")
  IO.println s!"Period 2^90, 20 probes and {(candidates p qs).length} candidates. Minimum of {answer.length} holes found in {(done-start)/1000} μs."

def main : IO Unit := do
  let mut reads := 0
  let mut arcs := 0
  let mut successes := 0
  for p in [:7] do
    let (m,n) ← checkPeriod p
    reads := reads+m
    arcs := arcs+n
    successes := successes+(← solverCheck p)
  jointConflict
  graphCheck
  hugeCheck
  hugeSolve
  IO.println s!"Verified {reads} multi-column reads under both rules, including {arcs} uniquely owned gap reads."
  IO.println s!"896 mixed requests matched exhaustive minima, with {successes} feasible witnesses. All 512 three-vertex graphs matched the ordered-cycle reference."
