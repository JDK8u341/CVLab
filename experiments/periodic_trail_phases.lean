import CVLab.PeriodicTrailPhases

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
    let actual := trace p mask 20
    for age in [:21] do
      for i in List.finRange (p+1) do
        let x : Int := (i.val : Int)-(p+1 : Nat)
        let expected := actual[age]!.2 i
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

def main : IO Unit := do
  let mut checks := 0
  let mut successes := 0
  for p in [:6] do
    checks := checks+(← phaseCheck p)
    successes := successes+(← compilerCheck p)
  exceptionCheck
  hugeCheck
  IO.println s!"Checked {checks} seed/age/residue combinations. 192 automatic mixtures matched exhaustive minima, with {successes} successes replayed under both rules."
