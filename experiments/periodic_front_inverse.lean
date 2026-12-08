import CVLab.PeriodicFrontInverse

open CVLab CVLab.PeriodicColumns CVLab.PeriodicColumns.FrontInverse

private def observation (slot : Nat) (mask : Nat) : Reading :=
  let time := ([0,1,2,3,0,1] : List Nat)[slot]!
  let column := ([-3,0,2,-1,7,4] : List Int)[slot]!
  ⟨column,time,mask.testBit slot,slot % 2 == 0⟩

private def reference (p : Nat) (requests : List Reading) : Bool :=
  (List.range (2^(p+1))).any fun bits =>
    requests.all fun q =>
      leadingRow (p := p) (fun i => bits.testBit i.val) q.age q.column == q.live

private def smallCheck (p : Nat) : IO Nat := do
  let origin : Int := -7
  let mut admitted := 0
  for mask in [:64] do
    let requests := (List.range 6).map (fun i => observation i mask)
    let result := compile p origin requests
    unless result.isSome == reference p requests do
      throw (IO.userError s!"Feasibility mismatch for period {p+1} and mask {mask}")
    if let some program := result then
      let requested := requests.map Reading.live
      let future : List Reading := [⟨-12,4,false,true⟩,⟨9,1,false,false⟩,⟨1,0,false,true⟩]
      let reads := requests ++ future
      unless replay program requests == requested do
        throw (IO.userError "The admitted seed missed one of its requested bits")
      for high in [false,true] do
        let direct := reads.map (fun q => evolve (planarRule high) q.age program.initial (q.site origin))
        unless replay program reads == direct do
          throw (IO.userError "The endpoint witness disagreed with planar evolution")
      admitted := admitted + 1
  return admitted

private def hugeCheck : IO Unit := do
  let period := 2^90
  let p := period-1
  let farAge := 10^100+31
  let origin : Int := -(10^70)
  let requests : List Reading :=
    [⟨-1,1,true,true⟩,⟨Int.ofNat (period/2),(period-6)/2,true,false⟩,⟨2,0,true,false⟩,
     ⟨1,0,false,false⟩,⟨-(10^80),farAge,false,true⟩]
  let start ← IO.monoNanosNow
  let some holes := solve p requests
    | throw (IO.userError "The huge interval system should admit the single dead residue")
  unless holes.map Fin.val == [1,1] do
    throw (IO.userError "The endpoints did not identify the only allowed dead residue")
  let some program := compile p origin requests
    | throw (IO.userError "Compiling the huge witness failed")
  let solved ← IO.monoNanosNow
  let probes := requests ++ [⟨-2,0,false,true⟩,⟨-(10^81),farAge+1,false,false⟩]
  let expected := requests.map Reading.live ++ [true,false]
  let readback := replay program probes
  let timed ← IO.monoNanosNow
  unless readback == expected && (compile p origin (⟨0,farAge,true,false⟩ :: requests)).isNone do
    throw (IO.userError "The far-future readout or saturated conflict disagreed")
  for high in [false,true] do
    let actual := probes.map fun q => (program.advance q.age).read high (q.site origin)
    unless actual == expected do
      throw (IO.userError "The full decoder disagreed on a distant front position")
  IO.println s!"Period 2^90, ages above 10^100, one distinct dead residue. Solve and compile {(solved-start)/1000} μs. Seven direct reads {(timed-solved)/1000} μs."

def main : IO Unit := do
  let mut admitted := 0
  for p in [:6] do
    admitted := admitted + (← smallCheck p)
  IO.println s!"384 finite request sets agreed with exhaustive feasibility. {admitted} sparse witnesses replayed under both rules."
  hugeCheck
