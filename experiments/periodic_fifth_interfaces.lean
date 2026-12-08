import CVLab.PeriodicFifthPulseInverse
import CVLab.PeriodicFifthEdgeInverse
import CVLab.PeriodicFifthEdgeAuto
import CVLab.PeriodicFifthMixedInterfaces
import CVLab.PeriodicFifthMixedInverse
import CVLab.PeriodicFifthCenterInverse
import CVLab.PeriodicFifthThird
import CVLab.PeriodicFifthThirdBatch
import CVLab.PeriodicConeWidths
import CVLab.PeriodicFifthLocalQuotient
import CVLab.PeriodicFrontProgram

open CVLab CVLab.PeriodicColumns CVLab.PeriodicColumns.FifthInterfaces
open CVLab.PeriodicColumns.TrailColumns (Gap)

private def labelWords (labels : Nat) : Nat → List (List (Fin labels))
  | 0 => [[]]
  | depth+1 => (List.finRange labels).flatMap fun a => (labelWords labels depth).map (a::·)

private def checkContextQuotient : IO Unit := do
  let machine := FifthThirdBatch.eighthMachine
  let some certificate := machine.certify 3
    | throw (IO.userError "The guarded age-eight machine did not stabilize")
  unless (machine.certify 2).isNone && certificate.depth == 2 &&
      certificate.classes.representatives.toArray.map Fin.val == #[0,1,2,6,7] do
    throw (IO.userError "The depth or canonical representatives of the age-eight quotient changed")
  let packed := certificate.pack
  let codes := certificate.classes.codes
  let words := (List.range 4).flatMap (labelWords 7)
  for s in List.finRange 8 do
    for word in words do
      unless packed.trace codes[s.val] word == machine.trace s word do
        throw (IO.userError "The packed guarded response disagreed with the full machine")
  let chain : FiniteContextQuotient.Machine 13 1 Bool := {
    read := fun s _ => s.val == 12
    next := fun s _ => ⟨min (s.val+1) 12,by omega⟩
  }
  let some later := chain.certify 13
    | throw (IO.userError "A unary chain did not reach its final partition")
  unless (chain.certify 12).isNone && later.depth == 12 && later.classes.size == 13 do
    throw (IO.userError "Refinement stopped before a distant response reached every chain state")
  IO.println s!"Guarded continuation quotient checked {8*words.length} traces. The unary chain needed {later.depth} refinement rounds."

private def trace (p : Nat) (row : Row p) (high : Bool) (horizon : Nat) : Array (Array FifthColumn) := Id.run do
  let addresses := (List.finRange (p+1)).toArray
  let mut previous := addresses.map fun i => FifthColumn.seed (row i)
  let mut frames := #[previous]
  for _ in [:horizon] do
    let atColumn (x : Int) := previous[(residue p x).val]?.getD (.seed false)
    previous := addresses.map fun i =>
      let x : Int := i.val
      FifthColumn.next (planarRule high) (atColumn (x-1)) (atColumn x) (atColumn (x+1))
    frames := frames.push previous
  return frames

private def traceRead (p : Nat) (frames : Array (Array FifthColumn)) (x : Int) (age : Nat) : Bool :=
  ((frames[age]!).getD (residue p x).val (.seed false)).fifth

open FifthLocalQuotient in
private def checkLocalQuotient : IO Unit := do
  for high in [false,true] do
    let start ← IO.monoNanosNow
    let table := LocalWidthQuotient.cache (direct high)
    let responses := table.read
    let eighth := fun a b c => ageEight (responses a b c)
    let full := LocalWidthQuotient.tests responses
    let short := LocalWidthQuotient.tests eighth
    let fullReps := (LocalWidthQuotient.representatives responses).map fun w => w.val+1
    let shortReps := (LocalWidthQuotient.representatives eighth).map fun w => w.val+1
    let packedFull := LocalWidthQuotient.pack responses
    let packedEight := LocalWidthQuotient.pack eighth
    let finished ← IO.monoNanosNow
    let expected : List WidthPartitions.Atom := [.below 2,.below 4,.below 6,.below 7,.below 8,.below 9]
    unless full == expected && short == expected && fullReps == [1,2,4,6,7,8,9] && shortReps == [1,2,4,6,8] &&
        packedFull.size == 7 && packedEight.size == 5 do
      throw (IO.userError "Local cone samples produced unexpected width boundaries or representative classes")
    for a in List.finRange widthCount do
      for b in List.finRange widthCount do
        for c in List.finRange widthCount do
          unless packedEight.read a b c == eighth a b c && packedFull.read a b c == responses a b c do
            throw (IO.userError "Replacing the three widths jointly changed the eighth-age result")
          let frames := trace periodParameter (sample a b c) high 8
          unless responses a b c == (traceRead periodParameter frames (-1) 6,traceRead periodParameter frames 1 6,
              traceRead periodParameter frames (-2) 7,traceRead periodParameter frames 2 7,traceRead periodParameter frames 3 8) do
            throw (IO.userError "The sampled cone disagreed with whole-period stepping")
    let period : Nat := 2^130
    let anchor : Int := -(period : Int)*10^100
    let examples : List (List Int × (Nat × Nat × Nat)) :=
      [([0,1,9],(period-9,1,8)),([-4,0,6,12],(4,6,6)),([0,10],(period-10,10,period-10))]
    for (holes,a,b,c) in examples do
      let row := SparseRow.ofZeros (period-1) (holes.map fun x => residue (period-1) (anchor+x))
      let program : FrontProgram (period-1) := ⟨row,11,0⟩
      unless packedEight.read (widthCode a) (widthCode b) (widthCode c) ==
          (program.advance 8).read high (anchor+3,7) do
        throw (IO.userError "Clipping and packing changed a large-period read")
    IO.println s!"Local cone quotient ({if high then "HighLife" else "Life"}): {widthCount^3} triples, seven mixed classes, five eighth-age classes in {(finished-start)/1000} μs."

private def checkConeWindow (p : Nat) : IO Nat := do
  let mut checked := 0
  for mask in [:2^(p+1)] do
    let dead := (List.finRange (p+1)).filter fun i => !mask.testBit i.val
    let row := SparseRow.ofZeros p dead
    let program : FrontProgram p := ⟨row,11,0⟩
    let anchor : Int := -((p+1 : Nat) : Int)+((mask % (p+1) : Nat) : Int)
    if let some window := ConeWidths.capture row anchor 11 then
      unless !mask.testBit (residue p anchor).val && window.left.length ≤ 11 && window.right.length ≤ 11 do
        throw (IO.userError "A cone window admitted an invalid anchor or used too many gaps")
      for i in [:23] do
        let d : Int := (i : Int)-11
        unless window.read d == mask.testBit (residue p (anchor+d)).val do
          throw (IO.userError s!"Cone seed differs at period {p+1}, mask {mask}, offset {d}")
      for high in [false,true] do
        let frames := trace p row.alive high 8
        for (age,d) in ([(4,-2),(7,-2),(6,1),(8,3)] : List (Nat × Int)) do
          let bit := window.fifth (planarRule high) age d
          unless bit == traceRead p frames (anchor+d) age &&
              bit == (program.advance age).read high (anchor+d,11-age+4) &&
              bit == (program.advance age).read high (anchor+d,11+age-4) do
            throw (IO.userError s!"Cone reader disagreed with planar and stepping readers at period {p+1}, mask {mask}")
          checked := checked+1
    else if !mask.testBit (residue p anchor).val then
      throw (IO.userError "A known dead anchor could not capture its cone")
  return checked

private def checkLargeConeWindow : IO Unit := do
  let period : Nat := 2^130
  let p := period-1
  let anchor : Int := -(period : Int)*10^100
  let requests : List (List Int × Bool) := [([0,1,9],true),([-4,0,6,12],true),([0,10],false)]
  let directory := WidthPartitions.generate (ConeWidths.widthTests (ConeWidths.requiredRadius 8 3))
  unless directory.size == 12 && FifthThirdBatch.widthDirectory.size == 7 do
    throw (IO.userError "The clock-derived and hand-derived label sizes changed")
  let mut widths := 0
  for (positions,expected) in requests do
    let row := SparseRow.ofZeros p (positions.map fun x => residue p (anchor+x))
    let program : FrontProgram p := ⟨row,11,0⟩
    let some window := ConeWidths.capture row anchor 11 | throw (IO.userError "The sparse cone has no anchor")
    widths := widths+window.left.length+window.right.length
    unless (window.left ++ window.right).all (fun w => 0 < w && w ≤ 12) do
      throw (IO.userError "A remote gap width was not clipped")
    for high in [false,true] do
      let q : FifthCenterInverse.Request := ⟨anchor,expected,high⟩
      unless ConeWidths.readFifth? row anchor (planarRule high) 8 3 == some expected &&
          (program.advance 8).read high (q.site 11) == expected do
        throw (IO.userError "The general cone reader changed the specialized readout")
  IO.println s!"Age-eight offset three generated 12 labels (7 specialized), and captured {widths} gap widths across 3 seeds at period 2^130."

private def checkWidthPartition : IO Unit := do
  let huge : Nat := 2^130
  let atoms : List WidthPartitions.Atom := [.equal huge,.below 0,.equal 0,.below huge,
    .equal 1,.below 1,.equal huge,.below (huge+1)]
  let directory := WidthPartitions.generate atoms
  unless directory.cuts.toList == [2,huge,huge+1] do
    throw (IO.userError "Width partition lost, repeated, or added an endpoint")
  let layout := SeamRanges.fromWidths directory id (huge+7)
  let start : Fin (huge+7+1) := ⟨3,by omega⟩
  let bands := layout.bands start
  for width in [1,2,3,huge-1,huge,huge+1,huge+2] do
    let tag := directory.label width
    let representative := directory.lower tag
    unless atoms.all (fun test => test.test width == test.test representative) &&
        CVLab.OrderedRangeFold.taggedAt bands (start.val+width) == some tag do
      throw (IO.userError s!"Partition or forward interval changed an observation at width {width}")
  let noCuts := WidthPartitions.generate []
  unless noCuts.size == 1 && noCuts.lower (noCuts.label huge) == 1 && (noCuts.search huge).comparisons == 0 do
    throw (IO.userError "An empty comparison list did not yield the one unbounded band")
  let many := WidthPartitions.generate ((List.range 1024).map fun i => .equal (huge+2*i+1))
  let target := huge+1461
  let tag := many.label target
  let probes := (many.search target).comparisons
  unless many.cuts.size == 2048 && many.lower tag == target && many.upper tag == some (target+1) && probes ≤ 12 do
    throw (IO.userError "Large-width classification did not find the singleton within its comparison budget")
  IO.println s!"Generated {many.cuts.size} distinct cuts near 2^130 and found the singleton in {probes} comparisons."

private def checkGeneratedReader : IO Unit := do
  let small : FiniteSeamReader.Reader 3 1 :=
    ⟨fun prev inc => prev == 1 && inc != 1,fun inc _ pulse _ => if inc = 2 then none else some pulse⟩
  unless small.descriptors == [(0,false),(1,false),(2,false),(0,true)] do
    throw (IO.userError "The generator retained an unreachable or unobservable payload")
  let synthetic := small.table
  for prev in List.finRange 3 do
    for inc in List.finRange 3 do
      let s := small.rank prev inc
      for out in List.finRange 3 do
        unless synthetic.reads[s.val][out.val][0] == small.observe inc out (small.emit prev inc) 0 &&
            synthetic.next[s.val][out.val] == small.rank inc out do
          throw (IO.userError "The generated table changed a synthetic guarded read or continuation")
      let future : List (Fin 3) := [0,2,1,0,1]
      let replay := (synthetic.replay s future).map fun bits => bits.toArray.toList
      let direct := (small.observeFuture prev inc future).map fun bits => bits.toArray.toList
      unless replay == direct do
        throw (IO.userError "The generated catalogue changed a complete continuation")
  let width (t : Fin 7) := (#[2,4,6,7,8,9,1] : Array Nat)[t.val]'t.isLt
  let reader := FifthThirdBatch.reader
  let table := reader.table
  unless reader.descriptors.length == 8 do
    throw (IO.userError "The physical reader generated an unexpected number of states")
  for prev in List.finRange 7 do
    for incoming in List.finRange 7 do
      let s := reader.rank prev incoming
      for out in List.finRange 7 do
        let left : Int := -(width incoming : Int)
        let far : Int := left-(width prev : Int)
        let row : Row 27 := fun i => i != 0 && i != residue 27 left &&
          i != residue 27 far && i != residue 27 (width out : Int)
        for high in [false,true] do
          let frames := trace 27 row high 8
          let context := table.reads[s.val][out.val]
          let expected := [some (traceRead 27 frames 1 6),some (traceRead 27 frames (-1) 6),
            some (traceRead 27 frames 2 7),some (traceRead 27 frames (-2) 7),
            if width incoming == 1 then some (traceRead 27 frames 2 8) else none,
            if width incoming == 6 then some (traceRead 27 frames (-3) 8) else none]
          unless context.toList == expected && table.next[s.val][out.val] == reader.rank incoming out do
            throw (IO.userError s!"Generated context disagreed with direct stepping at {prev}, {incoming}, {out}")
  IO.println "Generated eight states and checked 343 label triples in each of Life and HighLife."

private def checkTriple (a b c : Nat) (positive : 0 < a ∧ 0 < b ∧ 0 < c) (large : Bool) : IO Nat := do
  have posA := positive.1
  have posB := positive.2.1
  have posC := positive.2.2
  let p := a+b+c-1
  let first : Fin (p+1) := ⟨0,by dsimp [p]; omega⟩
  let second : Fin (p+1) := ⟨a,by dsimp [p]; omega⟩
  let third : Fin (p+1) := ⟨a+b,by dsimp [p]; omega⟩
  let ab : Gap p := ⟨first,second⟩
  let bc : Gap p := ⟨second,third⟩
  let ca : Gap p := ⟨third,first⟩
  let s₀ : Seam p := ⟨ca,ab,rfl⟩
  let s₁ : Seam p := ⟨ab,bc,rfl⟩
  let s₂ : Seam p := ⟨bc,ca,rfl⟩
  let shared := s₁.prepare
  let w₀ : RunWindow p := ⟨s₀,s₁,rfl⟩
  let w₁ : RunWindow p := ⟨s₁,s₂,rfl⟩
  let plane : FrontProgram p := ⟨SparseRow.ofZeros p [first,second,third],19,0⟩
  let x : Int := -((p+1 : Nat) : Int)*(if large then 10^100 else 3)
  let y := x+a
  let z := y+b
  let left := w₀.programPrepared x s₀.prepare shared
  let right := w₁.programPrepared y shared s₂.prepare
  unless left.rightPulse == right.leftPulse && left.width == a-1 && right.width == b-1 do
    throw (IO.userError "Adjacent programs failed to share the prepared pulse")
  let mut checked := 0
  for high in [false,true] do
    let frames := if large then #[] else trace p plane.row.alive high 12
    let expected (position : Int) (age : Nat) :=
      if large then (plane.advance age).read high (position,19-age+4)
      else traceRead p frames position age
    let ages := if large then [0,4,5,6,7,10,12,10^100+5] else List.range 13
    for age in ages do
      for (seam,position) in [(s₀,x),(s₁,y),(s₂,z)] do
        unless seam.read age == expected position age do
          throw (IO.userError s!"Incorrect pulse for widths {a}, {b}, {c} at {position}, age {age}")
        checked := checked+1
      for program in [left,right] do
        for i in List.finRange program.width do
          unless program.read high age i == expected (program.start+i.val) age do
            throw (IO.userError s!"Incorrect interior for widths {a}, {b}, {c}, age {age}")
          if age == 6 then
            unless program.readSix high i == expected (program.start+i.val) age do
              throw (IO.userError "The bounded age-six reader changed an interior bit")
          checked := checked+1
  return checked

private def checkSingle (p : Nat) : IO Nat := do
  let hole : Fin (p+1) := ⟨0,by omega⟩
  let gap : Gap p := ⟨hole,hole⟩
  let seam : Seam p := ⟨gap,gap,rfl⟩
  let row : Row p := fun i => i.val != 0
  for high in [false,true] do
    let frames := trace p row high 12
    for age in [:13] do
      unless gap.width == p+1 && !seam.read age && seam.read age == traceRead p frames (p+1 : Nat) age do
        throw (IO.userError "Single-hole self-loop produced a pulse")
  return 26

private def checkInverse (p : Nat) : IO Nat := do
  let table := (List.range (2^(p+1))).map fun mask =>
    let row : Row p := fun i => mask.testBit i.val
    (row,FrontInverse.zeroCount row,trace p row false 5)
  let mut accepted := 0
  for flags in [:32] do
    let x : Int := -2*(p+1 : Nat)
    let y : Int := x+4
    let requests : List FifthPulseInverse.Request :=
      [⟨x,flags.testBit 0,true⟩,⟨y,flags.testBit 1,false⟩]
    let readings : List ThreeLines.Reading :=
      [.outer ⟨x+2,⟨0,false,flags.testBit 2,false⟩⟩,.inner (y+1) 3 (flags.testBit 3) true,
        .fourth (x-2) 3 (flags.testBit 4) false]
    let minimum := (table.filterMap fun (row,size,frames) =>
      let separate := requests.all fun q => !(row (residue p q.column)) && traceRead p frames q.column 5 == q.live
      let ordinary := readings.all fun q => q.readFor life row == q.live
      if separate && ordinary then some size else none).min?
    unless FifthPulseInverse.solveHolesByRanges p readings requests == FifthPulseInverse.solveHoles p readings requests do
      throw (IO.userError s!"Tagged ranges changed the full witness at period {p+1}, mask {flags}")
    let actual := FifthPulseInverse.compileByRanges p 13 readings requests
    unless actual.map (fun program => FrontInverse.zeroCount program.row.alive) == minimum do
      throw (IO.userError s!"Periodic pulse minimum disagreed at period {p+1}, mask {flags}")
    if let some program := actual then
      accepted := accepted+1
      for high in [false,true] do
        unless requests.all (fun q => !(program.row.alive (residue p q.column)) &&
            (program.advance 5).read high (q.site 13) == q.live) &&
            readings.all (fun q => (program.advance q.age).read high (q.site 13) == q.live) do
          throw (IO.userError "An inverse witness failed the planar reader")
  return accepted

private def checkLargeInverse : IO Unit := do
  let period : Nat := 2^90
  let p := period-1
  let x : Int := -(period : Int)*10^100
  let request : FifthPulseInverse.Request := ⟨x,true,true⟩
  let opposite : FifthPulseInverse.Request := ⟨x+(period : Int)*10^80,false,false⟩
  unless FifthPulseInverse.solveHoles 8 [] [request] == none &&
      (FifthPulseInverse.solveHoles 9 [] [request]).map List.length == some 2 do
    throw (IO.userError "A true pulse must span two distinct gap classes of total width at least ten")
  let readings : List ThreeLines.Reading :=
    [.outer ⟨x-4,⟨0,false,false,true⟩⟩,.outer ⟨x+6,⟨0,false,false,false⟩⟩,
      .outer ⟨x-2,⟨1,false,true,false⟩⟩,.outer ⟨x+3,⟨2,false,true,true⟩⟩,
      .fourth x (10^100+1) false false]
  let start ← IO.monoNanosNow
  let some holes := FifthPulseInverse.solveHoles p readings [request]
    | throw (IO.userError "Expected a sparse joint pulse witness")
  let finished ← IO.monoNanosNow
  let ranged := FifthPulseInverse.solveHolesByRanges p readings [request]
  let done ← IO.monoNanosNow
  unless ranged == some holes do
    throw (IO.userError "Tagged ranges changed the large sparse witness")
  unless holes == [residue p x,residue p (x+6),residue p (x-4)] do
    throw (IO.userError "Large inverse did not recover the forced shared endpoints")
  let program : FrontProgram p := ⟨SparseRow.ofZeros p holes,11,0⟩
  for high in [false,true] do
    unless (program.advance 5).read high (request.site 11) &&
        readings.all (fun q => (program.advance q.age).read high (q.site 11) == q.live) do
      throw (IO.userError "Large joint pulse witness failed physical replay")
  unless (FifthPulseInverse.solveHoles p [] [opposite]).isSome &&
      (FifthPulseInverse.solveHoles p readings [request,opposite]).isNone do
    throw (IO.userError "Coincident requests with opposing pulses must conflict")
  IO.println s!"Period 2^90: {(FifthPulseInverse.candidates p readings [request]).length} candidates, three dead residues, edge scan {(finished-start)/1000} μs, ranges {(done-finished)/1000} μs, shared-residue conflict rejected."
  let repeated := readings ++ List.replicate 64 (.fourth x (10^100+1) false false)
  let slowStart ← IO.monoNanosNow
  let old := FifthPulseInverse.solveHoles p repeated [request]
  let fastStart ← IO.monoNanosNow
  let new := FifthPulseInverse.solveHolesByRanges p repeated [request]
  let fastFinish ← IO.monoNanosNow
  unless old == some holes && new == some holes do
    throw (IO.userError "Repeated far observations changed the large witness")
  IO.println s!"Same candidates with 64 repeated late reads: edge scan {(fastStart-slowStart)/1000} μs, tagged ranges {(fastFinish-fastStart)/1000} μs."

private def checkTaggedTie : IO Unit := do
  let step : Nat → Nat → Fin 2 → Option (Fin 2)
    | 0,1,0 => some 1
    | 0,2,0 => some 0
    | 1,0,1 => some 0
    | 2,0,0 => some 0
    | _,_,_ => none
  let ranges : Nat → Fin 2 → List (OrderedRangeFold.Interval × Fin 2)
    | 0,0 => [(⟨1,2⟩,1),(⟨2,3⟩,0)]
    | _,_ => []
  let old := OrderedCycles.WithState.solve step [0,1,2]
  let new := OrderedCycles.WithState.solveByRanges id step ranges [0,1,2]
  unless old == some [0,1] && new == old do
    throw (IO.userError "A tie across destination states must prefer the earlier address")

private def checkInteriorInverse (p : Nat) : IO Nat := do
  let table := (List.range (2^(p+1))).map fun mask =>
    let row : Row p := fun i => mask.testBit i.val
    (row,FrontInverse.zeroCount row,trace p row false 6)
  let x : Int := -3*(p+1 : Nat)
  let mut successful := 0
  for flags in [:8] do
    let q : FifthEdgeInverse.Request := ⟨x,flags.testBit 0,flags.testBit 1,flags.testBit 2⟩
    let readings : List ThreeLines.Reading := [.outer ⟨x-1,⟨0,false,flags.testBit 2,q.upper⟩⟩]
    let minimum := (table.filterMap fun (row,count,frames) =>
      let all (count : Nat) := (List.range count).all fun (j : Nat) => row (residue p (x+1+(j : Int)))
      if !(row (residue p x)) && all 5 && all 7 == q.wide && traceRead p frames (x+1) 6 == q.live &&
          row (residue p (x-1)) == flags.testBit 2 then some count else none).min?
    let actual := FifthEdgeInverse.compile p 13 readings [q]
    unless actual.map (fun program => FrontInverse.zeroCount program.row.alive) == minimum do
      throw (IO.userError s!"Guarded interior minimum disagreed at period {p+1}, flags {flags}")
    if let some program := actual then
      successful := successful+1
      for high in [false,true] do
        unless (program.advance 6).read high (q.site 13) == q.live &&
            readings.all (fun r => (program.advance r.age).read high (r.site 13) == r.live) do
          throw (IO.userError "A guarded interior witness failed planar replay")
  return successful

private def checkLargeInterior : IO Unit := do
  let period : Nat := 2^90
  let p := period-1
  let x : Int := -(period : Int)*10^100
  for wide in [false,true] do
    let distance : Int := if wide then 8 else 6
    let requested : FifthEdgeInverse.Request := ⟨x,wide,!wide,wide⟩
    let readings : List ThreeLines.Reading := [.outer ⟨x-4,⟨0,false,false,true⟩⟩,
      .outer ⟨x+distance,⟨0,false,false,false⟩⟩,.outer ⟨x-2,⟨1,false,true,false⟩⟩,
      .fourth x (10^100+1) false false]
    let start ← IO.monoNanosNow
    let some witness := FifthEdgeInverse.compile p 9 readings [requested]
      | throw (IO.userError "Expected a guarded interior witness")
    let done ← IO.monoNanosNow
    unless [residue p x,residue p (x-4),residue p (x+distance)].all (fun i => !(witness.row.alive i)) do
      throw (IO.userError "The guarded interior solver lost a forced hole")
    for high in [false,true] do
      unless (witness.advance 5).read high (requested.pulse.site 9) &&
          (witness.advance 6).read high (requested.site 9) == requested.live do
        throw (IO.userError "The same pulse must light a medium run and darken a long one")
    let opposite : FifthEdgeInverse.Request := {requested with hole := x+period,live := wide,upper := !wide}
    unless (FifthEdgeInverse.compile p 9 readings [requested,opposite]).isNone do
      throw (IO.userError "Conflicting sixth-generation requests at the same residue were accepted")
    IO.println s!"Period 2^90, right run of width {distance-1}, requested bit {requested.live}: {(done-start)/1000} μs."
  let wide : FifthRunProgram := ⟨x+1,period/2,true,false⟩
  let i : Fin wide.width := ⟨0,by change 0 < (2^90/2 : Nat); decide⟩
  unless !(wide.readSix false i) && !(wide.readSix true i) do
    throw (IO.userError "A single query must cross the large run width without allocating the run")

private def checkAutoInterior (p : Nat) : IO (Nat × Nat × Nat) := do
  let table := (List.range (2^(p+1))).map fun mask =>
    let row : Row p := fun i => mask.testBit i.val
    (row,FrontInverse.zeroCount row,trace p row false 6)
  let x : Int := -3*(p+1 : Nat)
  let mut guarded := 0
  let mut adjacent := 0
  let mut tied := 0
  for flags in [:16] do
    let shift : Nat := if flags.testBit 3 then 3 else p+1
    let y := x+(shift : Int)
    let qs : List FifthEdgeAuto.Request := [⟨x,flags.testBit 0,false,true⟩,⟨y,flags.testBit 1,true,false⟩]
    let readings : List ThreeLines.Reading := [.outer ⟨x+2,⟨0,false,flags.testBit 2,false⟩⟩]
    for requireFive in [true,false] do
      let counts := table.filterMap fun (row,count,frames) =>
        let interiors := qs.all fun q =>
          !(row (residue p q.hole)) &&
            (!requireFive || (List.range 5).all fun (j : Nat) => row (residue p (q.offset (1+(j : Int))))) &&
            traceRead p frames (q.offset 1) 6 == q.live
        if interiors && row (residue p (x+2)) == flags.testBit 2 then some count else none
      let minimum := counts.min?
      if let some cost := minimum then
        if 1 < counts.countP (· == cost) then tied := tied+1
      let actual := FifthEdgeAuto.solveHoles p readings qs requireFive
      let ranged := FifthEdgeAuto.solveHolesByRanges p readings qs requireFive
      unless ranged == actual do
        throw (IO.userError s!"Tagged ranges changed the selected age-six witness at period {p+1}, flags {flags}")
      unless ranged.map List.length == minimum do
        throw (IO.userError s!"Unannotated minimum disagreed at period {p+1}, flags {flags}, requireFive {requireFive}")
      if let some holes := ranged then
        if requireFive then guarded := guarded+1 else adjacent := adjacent+1
        let program : FrontProgram p := ⟨SparseRow.ofZeros p holes,13,0⟩
        for high in [false,true] do
          unless qs.all (fun q => (program.advance 6).read high (q.site 13) == q.live) &&
              readings.all (fun r => (program.advance r.age).read high (r.site 13) == r.live) do
            throw (IO.userError "An unannotated interior witness failed planar replay")
  return (guarded,adjacent,tied)

private def checkAdjacentWidths : IO Unit := do
  for width in [:9] do
    for leftWidth in [4,5] do
      let p := width+leftWidth+1
      let right := width+1
      let row : Row p := fun i => i.val != 0 && i.val != right
      let readings : List ThreeLines.Reading := (List.finRange (p+1)).map fun i =>
        .outer ⟨i.val,⟨0,false,row i,false⟩⟩
      let pulse := if leftWidth = 4 then decide (5 ≤ width) else width == 3 || width == 4
      let rightBit := if width < 5 then false else if width < 7 then pulse else !pulse
      let rightRead : FifthEdgeAuto.Request := ⟨0,rightBit,false,false⟩
      let leftRead : FifthEdgeAuto.Request := ⟨0,leftWidth == 5 && pulse,true,true⟩
      for high in [false,true] do
        let frames := trace p row high 6
        unless [rightRead,leftRead].all (fun q => traceRead p frames (q.offset 1) 6 == q.live) do
          throw (IO.userError s!"Adjacent formula disagreed with direct stepping at widths {leftWidth} and {width}")
      let expected := [residue p 0,residue p right]
      unless FifthEdgeAuto.solveHolesByRanges p readings [rightRead,leftRead] (requireFive := false) == some expected do
        throw (IO.userError s!"Could not synthesize the fixed runs at widths {leftWidth} and {width}")
      let opposite := {rightRead with live := !rightRead.live}
      unless (FifthEdgeAuto.solveHolesByRanges p readings [opposite,leftRead] (requireFive := false)).isNone do
        throw (IO.userError s!"Accepted an inconsistent read at widths {leftWidth} and {width}")
  IO.println "Width zero (adjacent holes) and widths one through eight passed exact acceptance and rejection in two left contexts."

private def checkLargeAuto : IO Unit := do
  let period : Nat := 2^90
  let p := period-1
  let x : Int := -(period : Int)*10^100
  let qs : List FifthEdgeAuto.Request := [⟨x,false,true,true⟩,⟨x+period,true,false,false⟩]
  let readings : List ThreeLines.Reading := [.outer ⟨x-6,⟨0,false,false,true⟩⟩,
    .outer ⟨x+8,⟨0,false,false,false⟩⟩,.fourth x (10^100+1) false false]
  let expected := [residue p x,residue p (x+8),residue p (x-6)]
  let conflict : FifthEdgeAuto.Request := ⟨x,false,true,false⟩
  for requireFive in [true,false] do
    for copies in [0,64] do
      let observations := readings ++ List.replicate copies (.fourth x (10^100+1) false false)
      let start ← IO.monoNanosNow
      let plain := FifthEdgeAuto.solveHoles p observations qs requireFive
      let middle ← IO.monoNanosNow
      let ranged := FifthEdgeAuto.solveHolesByRanges p observations qs requireFive
      let done ← IO.monoNanosNow
      unless plain == some expected && ranged == plain do
        throw (IO.userError "Tagged width ranges changed one of the forced endpoints")
      IO.println s!"Age-six period 2^90, guard {requireFive}, repeat {copies}: {(FifthEdgeAuto.candidates p observations qs requireFive).length} candidates, edge scan {(middle-start)/1000} μs, ranges {(done-middle)/1000} μs."
    let some program := FifthEdgeAuto.compileByRanges p 9 readings qs requireFive
      | throw (IO.userError "Expected a joint witness with two different run classes at one hole")
    for high in [false,true] do
      unless qs.all (fun q => (program.advance 6).read high (q.site 9) == q.live) &&
          readings.all (fun q => (program.advance q.age).read high (q.site 9) == q.live) do
        throw (IO.userError "The inferred widths or ordinary readings failed against the physical program")
    unless (FifthEdgeAuto.compileByRanges p 9 readings (conflict::qs) requireFive).isNone do
      throw (IO.userError "Two opposite observations at the same residue and live side must conflict")

private def checkAgeSevenBoundary : IO Unit := do
  for (finish,live) in [(8,true),(9,false)] do
    let program : FrontProgram 23 := ⟨SparseRow.ofZeros 23 [0,residue 23 finish],0,0⟩
    for high in [false,true] do
      let frames := trace 23 program.row.alive high 7
      unless traceRead 23 frames 2 7 == live && (program.advance 7).read high (2,-3) == live do
        throw (IO.userError "The age-seven width counterexample did not replay on the fifth line")

private def checkAgeEightBoundary : IO Unit := do
  for (finish,live) in [(10,true),(12,false)] do
    let program : FrontProgram 23 := ⟨SparseRow.ofZeros 23 [0,6,residue 23 finish,18],0,0⟩
    for high in [false,true] do
      let frames := trace 23 program.row.alive high 8
      unless traceRead 23 frames 3 8 == live && (program.advance 8).read high (3,-4) == live do
        throw (IO.userError "The age-eight far-arc counterexample did not replay on the fifth line")

private def checkMixedSeam (before after : Nat) : IO Nat := do
  let p := before+after
  let anchor : Int := -2*(p+1 : Nat)
  let holes := [residue p anchor,residue p (anchor+after),residue p (anchor-before)]
  let program : FrontProgram p := ⟨SparseRow.ofZeros p holes,11,0⟩
  let incoming := FifthMixedInterfaces.label before
  let outgoing := FifthMixedInterfaces.label after
  let mut reads := 0
  for high in [false,true] do
    let frames := trace p program.row.alive high 7
    for left in [false,true] do
      let neighbor := FifthEdgeInverse.toward anchor left 1
      unless !(traceRead p frames neighbor 7) do
        throw (IO.userError "The immediate neighbor of the seed hole survived on the fifth line at age seven")
      for q in [FifthMixedInterfaces.Observation.firstAtSix,.secondAtSeven] do
        let value := FifthMixedInterfaces.read q incoming outgoing left
        let column := FifthEdgeInverse.toward anchor left q.offset
        for upper in [false,true] do
          unless value == traceRead p frames column q.age &&
              value == (program.advance q.age).read high (q.site 11 anchor left upper) do
            throw (IO.userError s!"Mixed fifth-line reads disagreed at arc widths {before} and {after}")
          reads := reads+1
  return reads

private def checkLargeMixedSeam : IO Unit := do
  let period : Nat := 2^90
  let p := period-1
  let anchor : Int := -(period : Int)*10^100
  let incoming := FifthMixedInterfaces.label 4
  for (after,atSix,atSeven) in [(6,true,true),(7,true,false),(period/2,false,false)] do
    let program : FrontProgram p := ⟨SparseRow.ofZeros p
      [residue p anchor,residue p (anchor-4),residue p (anchor+after)],11,0⟩
    let outgoing := FifthMixedInterfaces.label after
    for (q,value) in [(FifthMixedInterfaces.Observation.firstAtSix,atSix),(.secondAtSeven,atSeven)] do
      unless FifthMixedInterfaces.read q incoming outgoing false == value do
        throw (IO.userError "The shared arc labels did not distinguish the sixth and seventh ages")
      for high in [false,true] do
        unless (program.advance q.age).read high (q.site 11 anchor false true) == value do
          throw (IO.userError "A sparse large-period program disagreed with the mixed boundary reader")
  IO.println "Two labels answered both ages at period 2^90, including a live run of width 2^89-1."

private def checkMixedInverse (p : Nat) : IO Nat := do
  let table := (List.range (2^(p+1))).map fun mask =>
    let row : Row p := fun i => mask.testBit i.val
    (row,FrontInverse.zeroCount row,trace p row false 7)
  let x : Int := -3*(p+1 : Nat)
  let mut successes := 0
  for flags in [:16] do
    let y := x+(if flags.testBit 3 then (p+1 : Int) else 3)
    let requests : List FifthMixedInverse.Request :=
      [⟨x,.firstAtSix,flags.testBit 0,false,false⟩,⟨y,.secondAtSeven,flags.testBit 1,flags.testBit 2,true⟩]
    let readings : List ThreeLines.Reading := [.outer ⟨x-2,⟨0,false,flags.testBit 2,false⟩⟩]
    let minimum := (table.filterMap fun (row,count,frames) =>
      if row (residue p (x-2)) == flags.testBit 2 &&
          requests.all (fun q => !(row (residue p q.anchor)) && traceRead p frames q.column q.age == q.live)
      then some count else none).min?
    let original := FifthMixedInverse.solveHoles p readings requests
    let indexed := FifthMixedInverse.solveHolesByRanges p readings requests
    unless indexed == original && indexed.map List.length == minimum do
      throw (IO.userError s!"Mixed inverse disagreed at period {p+1}, flags {flags}")
    if let some holes := indexed then
      successes := successes+1
      let program : FrontProgram p := ⟨SparseRow.ofZeros p holes,13,0⟩
      for high in [false,true] do
        unless requests.all (fun q => !program.row.alive (residue p q.anchor) &&
            (program.advance q.age).read high (q.site 13) == q.live) &&
            readings.all (fun q => (program.advance q.age).read high (q.site 13) == q.live) do
          throw (IO.userError "The mixed witness failed against planar replay")
  return successes

private def checkMixedConflict : IO Unit := do
  let dark : FifthMixedInverse.Request := ⟨0,.firstAtSix,false,false,false⟩
  let bright : FifthMixedInverse.Request := ⟨8,.secondAtSeven,true,false,true⟩
  unless (FifthMixedInverse.compileByRanges 7 0 [] [dark]).isSome &&
      (FifthMixedInverse.compileByRanges 7 0 [] [bright]).isSome &&
      (FifthMixedInverse.compileByRanges 7 0 [] [dark,bright]).isNone do
    throw (IO.userError "Separately satisfiable ages cannot both constrain the shared seam this way")

private def checkLargeMixedInverse : IO Unit := do
  let period : Nat := 2^90
  let p := period-1
  let x : Int := -(period : Int)*10^100
  let requests : List FifthMixedInverse.Request :=
    [⟨x,.firstAtSix,true,false,false⟩,⟨x+period,.secondAtSeven,true,false,true⟩,
      ⟨x+6,.firstAtSix,false,true,false⟩,⟨x+6,.secondAtSeven,false,false,true⟩]
  let readings : List ThreeLines.Reading :=
    [.outer ⟨x-4,⟨0,false,false,true⟩⟩,.fourth x (10^100+1) false false]
  let start ← IO.monoNanosNow
  let some direct := FifthMixedInverse.solveHoles p readings requests
    | throw (IO.userError "The edge scan rejected the large mixed inverse")
  let middle ← IO.monoNanosNow
  let some indexed := FifthMixedInverse.solveHolesByRanges p readings requests
    | throw (IO.userError "The interval solver rejected the large mixed inverse")
  let done ← IO.monoNanosNow
  unless direct == [residue p x,residue p (x+6),residue p (x-4)] && indexed == direct do
    throw (IO.userError "The sparse mixed inverse did not recover the forced holes")
  let some program := FifthMixedInverse.compileByRanges p 11 readings requests
    | throw (IO.userError "Expected one program satisfying the two anchors and all ages")
  for high in [false,true] do
    unless requests.all (fun q => (program.advance q.age).read high (q.site 11) == q.live) &&
        readings.all (fun q => (program.advance q.age).read high (q.site 11) == q.live) do
      throw (IO.userError "The sparse mixed witness failed physical replay")
  IO.println s!"Mixed inverse, period 2^90: {(FifthMixedInverse.candidates p readings requests).length} candidates, edge scan {(middle-start)/1000} μs, ranges {(done-middle)/1000} μs."

private def centerGuard (row : Row p) (anchor : Int) : Bool :=
  !(row (residue p anchor)) && !(row (residue p (anchor+6))) &&
    (List.range' 1 5).all (fun d => row (residue p (anchor+d)))

private def checkCenterInverse (p : Nat) : IO (Nat × Nat × Nat) := do
  let table := (List.range (2^(p+1))).map fun mask =>
    let row : Row p := fun i => mask.testBit i.val
    (row,FrontInverse.zeroCount row,trace p row false 8)
  let x : Int := -3*(p+1 : Nat)
  let mut successes := 0
  let mut ties := 0
  let mut inferred := 0
  let accepts (mode : Bool) (q : FifthCenterInverse.Request) (row : Row p) : Bool :=
    if mode then !(row (residue p q.anchor)) && (List.range' 1 3).all (fun d => row (residue p (q.anchor+d)))
    else centerGuard row q.anchor
  for flags in [:16] do
    let centers : List FifthCenterInverse.Request :=
      if flags.testBit 3 then [⟨x,flags.testBit 0,false⟩,⟨x+6,flags.testBit 2,true⟩]
      else [⟨x,flags.testBit 0,true⟩]
    let mixed : List FifthMixedInverse.Request :=
      [⟨x+(p+1 : Nat),.firstAtSix,flags.testBit 1,false,false⟩,
        ⟨x+6,.secondAtSeven,flags.testBit 2,true,true⟩]
    for mode in [false,true] do
      let solutions := table.filterMap fun (row,count,frames) =>
        if centers.all (fun q => accepts mode q row && traceRead p frames (q.anchor+3) 8 == q.live) &&
            mixed.all (fun q => !(row (residue p q.anchor)) && traceRead p frames q.column q.age == q.live)
        then some count else none
      let optimum := solutions.min?
      if let some cost := optimum then
        if !mode && 1 < solutions.countP (· == cost) then ties := ties+1
      let direct := FifthCenterInverse.solveHoles p [] mixed centers mode
      let ranged := FifthCenterInverse.solveHolesByRanges p [] mixed centers mode
      unless ranged == direct && ranged.map List.length == optimum do
        throw (IO.userError s!"The age-eight inverse disagreed with exhaustive stepping at period {p+1}, flags {flags}, inferWidth {mode}")
      if let some holes := ranged then
        if mode then inferred := inferred+1 else successes := successes+1
        let program : FrontProgram p := ⟨SparseRow.ofZeros p holes,13,0⟩
        for high in [false,true] do
          unless centers.all (fun q => accepts mode q program.row.alive &&
              (program.advance 8).read high (q.site 13) == q.live) &&
              mixed.all (fun q => (program.advance q.age).read high (q.site 13) == q.live) do
            throw (IO.userError "The mixed age-eight witness failed planar replay")
  return (successes,ties,inferred)

private def checkCenterConflict : IO Unit := do
  let bright : FifthCenterInverse.Request := ⟨0,true,false⟩
  let dark := {bright with live := false}
  unless FifthCenterInverse.solveHolesByRanges 5 [] [] [dark] == some [0] &&
      (FifthCenterInverse.solveHolesByRanges 5 [] [] [bright]).isNone &&
      (FifthCenterInverse.solveHolesByRanges 3 [] [] [dark]).isNone do
    throw (IO.userError "The central width guard or the one-hole cycle was interpreted incorrectly")
  let left : FifthMixedInverse.Request := ⟨24,.firstAtSix,false,false,false⟩
  let right : FifthMixedInverse.Request := ⟨6,.firstAtSix,false,true,true⟩
  unless (FifthCenterInverse.solveHolesByRanges 23 [] [left] [bright]).isSome &&
      (FifthCenterInverse.solveHolesByRanges 23 [] [right] [bright]).isSome &&
      (FifthCenterInverse.solveHolesByRanges 23 [] [left,right] [bright]).isNone do
    throw (IO.userError "Separately viable pulse constraints must both refer to the same central run")

private def checkCenterWrap : IO Unit := do
  let center : FifthCenterInverse.Request := ⟨-3,true,true⟩
  let sameCenter : FifthCenterInverse.Request := ⟨21,true,false⟩
  let mixed : List FifthMixedInverse.Request := [⟨-3,.firstAtSix,true,false,false⟩,⟨3,.secondAtSeven,false,true,true⟩]
  let readings : List ThreeLines.Reading := [.outer ⟨17,⟨0,false,false,false⟩⟩,.outer ⟨9,⟨0,false,false,false⟩⟩]
  let centers := [center,sameCenter]
  let expected : List (Fin 24) := [3,9,17,21]
  unless FifthCenterInverse.solveHoles 23 readings mixed centers == some expected &&
      FifthCenterInverse.solveHolesByRanges 23 readings mixed centers == some expected do
    throw (IO.userError "Closure failed to carry a live pulse across the period boundary")
  let some program := FifthCenterInverse.compileByRanges 23 0 readings mixed centers
    | throw (IO.userError "The wrapped center should have a sparse program")
  for high in [false,true] do
    unless centers.all (fun q => (program.advance 8).read high (q.site 0)) &&
        mixed.all (fun q => (program.advance q.age).read high (q.site 0) == q.live) do
      throw (IO.userError "The wrapped center did not replay both period copies")
  unless (FifthCenterInverse.solveHolesByRanges 23 readings mixed [center,{sameCenter with live := false}]).isNone do
    throw (IO.userError "Opposite center observations at the same residue were accepted")

private def checkLargeCenterInverse : IO Unit := do
  let period : Nat := 2^90
  let p := period-1
  let x : Int := -(period : Int)*10^100
  let center : FifthCenterInverse.Request := ⟨x,true,true⟩
  let mixed : List FifthMixedInverse.Request :=
    [⟨x+period,.firstAtSix,false,false,false⟩,⟨x+6,.firstAtSix,true,true,true⟩,
      ⟨x,.secondAtSeven,false,false,true⟩]
  let readings : List ThreeLines.Reading := [.outer ⟨x-6,⟨0,false,false,true⟩⟩,
    .outer ⟨x+10,⟨0,false,false,false⟩⟩,.fourth x (10^100+1) false false]
  let expected := [residue p x,residue p (x+6),residue p (x+10),residue p (x-6)]
  for copies in [0,32] do
    let observations := readings ++ List.replicate copies (.fourth x (10^100+1) false false)
    let start ← IO.monoNanosNow
    let some direct := FifthCenterInverse.solveHoles p observations mixed [center]
      | throw (IO.userError "The right pulse should light the large-period center")
    let middle ← IO.monoNanosNow
    let some ranged := FifthCenterInverse.solveHolesByRanges p observations mixed [center]
      | throw (IO.userError "The range solver rejected the large-period center")
    let endTime ← IO.monoNanosNow
    unless direct == expected && ranged == direct do
      throw (IO.userError "The center inverse changed the four forced endpoints")
    IO.println s!"Age-eight inverse, period 2^90, repeat {copies}: {(FifthCenterInverse.candidates p observations mixed [center]).length} candidates, edge scan {(middle-start)/1000} μs, ranges {(endTime-middle)/1000} μs."
  let some program := FifthCenterInverse.compileByRanges p 9 readings mixed [center]
    | throw (IO.userError "The large-period center should have a sparse program")
  for high in [false,true] do
    unless (program.advance 8).read high (center.site 9) &&
        mixed.all (fun q => (program.advance q.age).read high (q.site 9) == q.live) &&
        readings.all (fun q => (program.advance q.age).read high (q.site 9) == q.live) do
      throw (IO.userError "The sparse center inverse failed physical replay")

private def checkUnrouted (p : Nat) : IO Nat := do
  let table := (List.range (2^(p+1))).map fun mask =>
    let row : Row p := fun i => mask.testBit i.val
    (row,FrontInverse.zeroCount row,trace p row false 8)
  let x : Int := -2*(p+1 : Nat)
  let mut count := 0
  for flags in [:16] do
    let q : FifthCenterInverse.Request := ⟨x,flags.testBit 0,flags.testBit 1⟩
    let offset : Int := if flags.testBit 1 then 1 else 2
    let reads : List ThreeLines.Reading := [.outer ⟨x+offset,⟨0,false,flags.testBit 2,true⟩⟩]
    let mixed : List FifthMixedInverse.Request := [⟨x+(p+1 : Nat),.firstAtSix,flags.testBit 3,false,false⟩]
    let optimum := (table.filterMap fun (row,n,frames) =>
      if !(row (residue p x)) && traceRead p frames (x+3) 8 == q.live &&
          row (residue p (x+offset)) == flags.testBit 2 &&
          traceRead p frames (x+1) 6 == flags.testBit 3
      then some n else none).min?
    let result := FifthThird.compile p 11 reads mixed [] q
    unless result.map (fun program => FrontInverse.zeroCount program.row.alive) == optimum do
      throw (IO.userError s!"Unrouted age-eight minimum disagreed at period {p+1}, flags {flags}")
    if let some program := result then
      count := count+1
      for high in [false,true] do
        unless !(program.row.alive (residue p x)) &&
            (program.advance 8).read high (q.site 11) == q.live &&
            mixed.all (fun r => (program.advance r.age).read high (r.site 11) == r.live) &&
            reads.all (fun r => (program.advance r.age).read high (r.site 11) == r.live) do
          throw (IO.userError "The unrouted witness failed physical replay")
  return count

private def checkRoutedLarge : IO Unit := do
  let period : Nat := 2^90
  let p := period-1
  let x : Int := -(period : Int)*10^100
  let crossing : FifthThird.Routed := ⟨⟨x,true,true⟩,.acrossFirst⟩
  let repeated : FifthCenterInverse.Request := ⟨x+period,true,false⟩
  let dark : FifthThird.Routed := ⟨⟨x+1,false,false⟩,.withinRun⟩
  let readings : List ThreeLines.Reading := [.fourth x (10^100+1) false false]
  let start ← IO.monoNanosNow
  let some holes := FifthThird.solveOne p readings [] [crossing,dark] repeated
    | throw (IO.userError "The unrouted query did not share the crossing witness")
  let done ← IO.monoNanosNow
  unless holes == [residue p x,residue p (x+1),residue p (x+9)] do
    throw (IO.userError "The crossing width did not force the correct endpoints")
  let program : FrontProgram p := ⟨SparseRow.ofZeros p holes,11,0⟩
  for high in [false,true] do
    unless (program.advance 8).read high (crossing.request.site 11) &&
        (program.advance 8).read high (repeated.site 11) &&
        !(program.advance 8).read high (dark.request.site 11) &&
        readings.all (fun r => (program.advance r.age).read high (r.site 11) == r.live) do
      throw (IO.userError "The sparse crossing witness failed physical replay")
  let contrary : FifthMixedInverse.Request := ⟨x+period+1,.secondAtSeven,false,false,true⟩
  unless (FifthThird.solveRouted p [] [contrary] [crossing]).isNone do
    throw (IO.userError "Crossing lowering accepted contradictory requests at the shared residue")
  IO.println s!"Unrouted crossing query at period 2^90 recovered the three shared holes in {(done-start)/1000} μs."

private def checkUnroutedBatch (p : Nat) : IO Nat := do
  let table := (List.range (2^(p+1))).map fun mask =>
    let row : Row p := fun i => mask.testBit i.val
    (row,FrontInverse.zeroCount row,trace p row false 8)
  let x : Int := -2*(p+1 : Nat)
  let mut count := 0
  for flags in [:16] do
    let y : Int := x+(p+1 : Nat)+(if flags.testBit 3 then 3 else 1)
    let queries : List FifthCenterInverse.Request := [⟨x,flags.testBit 0,true⟩,⟨y,flags.testBit 1,false⟩]
    let mixed : FifthMixedInverse.Request := ⟨x+(p+1 : Nat),.firstAtSix,flags.testBit 2,false,true⟩
    let ageEight := table.filter fun (row,_,frames) =>
      queries.all (fun q => !(row (residue p q.anchor)) && traceRead p frames (q.anchor+3) 8 == q.live)
    let optimum := (ageEight.filterMap fun (_,n,frames) =>
      if traceRead p frames (x+1) 6 == mixed.live then some n else none).min?
    let holes := FifthThirdBatch.solve p [] [mixed] queries
    unless holes == FifthThirdBatch.solveEdges p [] [mixed] queries && holes.map List.length == optimum do
      throw (IO.userError s!"Unrouted batch changed the witness or minimum at period {p+1}, flags {flags}")
    let compact := FifthThirdBatch.solve p [] [] queries
    let compactOptimum := (ageEight.map fun (_,n,_) => n).min?
    unless compact == FifthThirdBatch.solveEight p [] [] queries &&
        compact == FifthThirdBatch.solveEdges p [] [] queries && compact.map List.length == compactOptimum do
      throw (IO.userError s!"Five-state batch changed the witness or minimum at period {p+1}, flags {flags}")
    if let some found := compact then
      let program : FrontProgram p := ⟨SparseRow.ofZeros p found,11,0⟩
      unless [false,true].all (fun high => queries.all (fun q => !(program.row.alive (residue p q.anchor)) &&
          (program.advance 8).read high (q.site 11) == q.live)) do
        throw (IO.userError "The five-state witness failed physical replay")
    if let some found := holes then
      let program : FrontProgram p := ⟨SparseRow.ofZeros p found,11,0⟩
      count := count+1
      for high in [false,true] do
        unless queries.all (fun q => !(program.row.alive (residue p q.anchor)) &&
            (program.advance 8).read high (q.site 11) == q.live) &&
            (program.advance mixed.age).read high (mixed.site 11) == mixed.live do
          throw (IO.userError "The shared unrouted witness failed physical replay")
  return count

private def checkBatchLarge : IO Unit := do
  let period : Nat := 2^90
  let p := period-1
  let x : Int := -(period : Int)*10^100
  let crossing : FifthCenterInverse.Request := ⟨x,true,true⟩
  let centered : FifthCenterInverse.Request := ⟨x+9,true,false⟩
  let primary := [crossing,⟨x+1,false,false⟩,centered,⟨x+15,false,true⟩]
  let copies := (List.range 64).map fun i =>
    let query := if i % 2 = 0 then crossing else centered
    {query with anchor := query.anchor+(period : Int)*(i+1 : Nat), upper := i % 3 = 0}
  let readings : List ThreeLines.Reading := [.outer ⟨x+10,⟨0,false,true,false⟩⟩,
    .outer ⟨x+19,⟨0,false,false,false⟩⟩,.fourth x (10^100+1) false false]
  let requests := primary ++ copies
  let start ← IO.monoNanosNow
  let some holes := FifthThirdBatch.solve p readings [] requests
    | throw (IO.userError "The unannotated batch could not share the crossing and centered witnesses")
  let done ← IO.monoNanosNow
  let some full := FifthThirdBatch.solveEight p readings [] requests
    | throw (IO.userError "The eight-state reference rejected the age-eight batch")
  let fullDone ← IO.monoNanosNow
  unless holes == full do
    throw (IO.userError "The five-state solve changed the full age-eight witness")
  unless holes == [residue p x,residue p (x+1),residue p (x+9),residue p (x+15),residue p (x+19)] do
    throw (IO.userError "The two delayed checks did not recover the forced endpoints")
  let program : FrontProgram p := ⟨SparseRow.ofZeros p holes,11,0⟩
  for high in [false,true] do
    unless requests.all (fun q => !(program.row.alive (residue p q.anchor)) &&
        (program.advance 8).read high (q.site 11) == q.live) &&
        readings.all (fun r => (program.advance r.age).read high (r.site 11) == r.live) do
      throw (IO.userError "The large unannotated batch failed sparse physical replay")
  let contrary : FifthMixedInverse.Request := ⟨x+period+1,.secondAtSeven,false,false,false⟩
  unless (FifthThirdBatch.solve p readings [contrary] primary).isNone &&
      (FifthThirdBatch.solve p readings [] ({crossing with anchor := x+period, live := false}::primary)).isNone do
    throw (IO.userError "A simultaneous contradiction survived a cyclically shared anchor")
  for p in [0,5] do
    let dark : FifthCenterInverse.Request := ⟨0,false,false⟩
    let some program := FifthThirdBatch.compile p 11 [] [] [dark]
      | throw (IO.userError s!"The period {p+1} self-loop was rejected")
    unless FrontInverse.zeroCount program.row.alive == 1 &&
        [false,true].all (fun high => !(program.advance 8).read high (dark.site 11)) do
      throw (IO.userError "A self-loop changed its age-eight reading")
  IO.println s!"Period 2^90 handled {requests.length} unrouted requests with {holes.length} shared holes. Five states: {(done-start)/1000} μs, eight-state reference: {(fullDone-done)/1000} μs."

private def checkBatchWrap : IO Unit := do
  let p := 23
  let crossing : FifthCenterInverse.Request := ⟨-1,true,true⟩
  let centered : FifthCenterInverse.Request := ⟨8,true,false⟩
  let queries := [crossing,⟨0,false,false⟩,centered,⟨14,false,true⟩]
  let reads : List ThreeLines.Reading := [.outer ⟨9,⟨0,false,true,false⟩⟩,.outer ⟨18,⟨0,false,false,false⟩⟩]
  let some holes := FifthThirdBatch.solve p reads [] queries
    | throw (IO.userError "The incoming width-one label was lost when closing the ring")
  unless holes.map Fin.val == [0,8,14,18,23] do
    throw (IO.userError "The wrapped continuation did not recover the expected minimum witness")
  let program : FrontProgram p := ⟨SparseRow.ofZeros p holes,11,0⟩
  unless [false,true].all (fun high => queries.all (fun q =>
      (program.advance 8).read high (q.site 11) == q.live)) do
    throw (IO.userError "The wrapped seam disagreed with the physical reader")

private def checkInferredWidth : IO Unit := do
  let dark : FifthCenterInverse.Request := ⟨0,false,false⟩
  let bright := {dark with live := true}
  unless FifthCenterInverse.solveHolesByRanges 3 [] [] [dark] true == some [0] &&
      (FifthCenterInverse.solveHolesByRanges 3 [] [] [bright] true).isNone &&
      (FifthCenterInverse.solveHolesByRanges 3 [] [] [dark]).isNone do
    throw (IO.userError "Width inference should accept the dark third cell of the width-three self-loop")
  let period : Nat := 2^90
  let p := period-1
  let x : Int := -(period : Int)*10^100
  let centers : List FifthCenterInverse.Request := [⟨x,false,false⟩,⟨x+period,false,true⟩]
  let readings : List ThreeLines.Reading :=
    [.outer ⟨x+4,⟨0,false,false,false⟩⟩,.fourth x (10^100+1) false false]
  let some holes := FifthCenterInverse.solveHolesByRanges p readings [] centers true
    | throw (IO.userError "A width-three dark run must be accepted at a large period")
  unless holes == [residue p x,residue p (x+4)] &&
      (FifthCenterInverse.solveHolesByRanges p readings [] centers).isNone do
    throw (IO.userError "The inferred width was not preserved by the sparse witness")
  let program : FrontProgram p := ⟨SparseRow.ofZeros p holes,9,0⟩
  for high in [false,true] do
    unless centers.all (fun q => !(program.advance 8).read high (q.site 9)) &&
        readings.all (fun q => (program.advance q.age).read high (q.site 9) == q.live) do
      throw (IO.userError "The inferred width-three run failed planar replay")
  IO.println s!"Inferred width-three run at period 2^90 from {(FifthCenterInverse.candidates p readings [] centers true).length} candidates."

def main : IO Unit := do
  checkContextQuotient
  checkLocalQuotient
  let mut coneReads := 0
  for p in [:8] do coneReads := coneReads+(← checkConeWindow p)
  checkLargeConeWindow
  IO.println s!"{coneReads} cone-window reads matched stepping and both planar sides."
  checkWidthPartition
  checkGeneratedReader
  let mut count := 0
  for a in List.range 8 do
    for b in List.range 8 do
      for c in List.range 8 do
        count := count+(← checkTriple (a+1) (b+1) (c+1) (by omega) false)
  for p in [:12] do
    count := count+(← checkSingle p)
  let large := ← checkTriple 4 6 (2^90-10) (by decide) true
  IO.println s!"{count} periodic reads matched direct stepping in Life and HighLife; {large} sparse plane reads matched at period 2^90 up to age 10^100+5."
  let mut accepted := 0
  for p in [:11] do
    accepted := accepted+(← checkInverse p)
  checkTaggedTie
  checkLargeInverse
  IO.println s!"352 joint inverses preserved the complete chosen result and matched exhaustive minima; {accepted} witnesses passed planar replay in both rules."
  let mut interiors := 0
  for p in [:11] do
    interiors := interiors+(← checkInteriorInverse p)
  checkLargeInterior
  IO.println s!"88 guarded age-six inverses matched exhaustive minima; {interiors} witnesses passed planar replay."
  let mut guarded := 0
  let mut adjacent := 0
  let mut tied := 0
  for p in [:12] do
    let (forGuard,forAdjacent,forTie) ← checkAutoInterior p
    guarded := guarded+forGuard
    adjacent := adjacent+forAdjacent
    tied := tied+forTie
  checkAdjacentWidths
  checkLargeAuto
  checkAgeSevenBoundary
  IO.println s!"192 unannotated age-six inverses per scope matched exhaustive minima and the full edge-scan result, including {tied} instances with ties. {guarded} guarded and {adjacent} adjacent witnesses passed planar replay."
  let mut mixed := 0
  for before in List.range' 1 10 do
    for after in List.range' 1 10 do
      mixed := mixed+(← checkMixedSeam before after)
  IO.println s!"{mixed} paired-age seam reads passed direct stepping and physical replay."
  checkLargeMixedSeam
  let mut mixedWitnesses := 0
  for p in [:12] do
    mixedWitnesses := mixedWitnesses+(← checkMixedInverse p)
  checkMixedConflict
  checkLargeMixedInverse
  checkAgeEightBoundary
  IO.println s!"192 mixed inverse requests matched exhaustive minima and preserved the exact witness; {mixedWitnesses} witnesses passed both planar rules."
  let mut centers := 0
  let mut centerTies := 0
  let mut inferredCenters := 0
  for p in [:12] do
    let (found,tieCount,inferred) ← checkCenterInverse p
    centers := centers+found
    centerTies := centerTies+tieCount
    inferredCenters := inferredCenters+inferred
  checkCenterConflict
  checkCenterWrap
  checkLargeCenterInverse
  checkInferredWidth
  IO.println s!"192 age-eight inverses per mode preserved the exhaustive minima and the exact witness. {centers} fixed-width and {inferredCenters} inferred-width witnesses passed both rules. The fixed-width cases included {centerTies} ties."
  let mut unrouted := 0
  for p in [:12] do
    unrouted := unrouted+(← checkUnrouted p)
  checkRoutedLarge
  IO.println s!"192 unrouted age-eight inverses matched exhaustive minima. {unrouted} witnesses passed both rules."
  let mut batches := 0
  for p in [:12] do
    batches := batches+(← checkUnroutedBatch p)
  checkBatchLarge
  checkBatchWrap
  IO.println s!"192 unrouted batches preserved the complete edge-scan result and matched exhaustive minima. {batches} witnesses passed both rules."
  IO.println "192 age-eight-only batches also matched both full-state solvers and exhaustive minima. Every compact witness replayed under both rules."
