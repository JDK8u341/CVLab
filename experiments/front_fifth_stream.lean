import CVLab.FrontFifth
import CVLab.PeriodicFrontProgram

open CVLab CVLab.PeriodicColumns

private def reference (row : SparseRow p) (high : Bool) (age : Nat) (column : Int) : FrontFifth.Response :=
  ((((row.front age column,row.trail age column),row.inner age column),row.fourth age column),row.fifth high age column)

private def ioCheck (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def checkCuts : IO Unit := do
  let mut compared := 0
  let mut cones := 0
  for p in [4,6,7,11,18,31] do
    for holes in [List.range (p+1),[],[0],[0,4],[0,6],[0,4,10],[0,5,13],[0,9]] do
      let row := SparseRow.ofZeros p (holes.map fun i => residue p (Int.ofNat i))
      let seed := fun z => row.alive (residue p z)
      for age in ([0,1,2,4,5,6,7,8,9,10,11,12,13,17,23,31] : List Nat) do
        let cut : Int := -3
        let mut state := FrontFifth.Stream.ofSparse row age cut
        let raw := FrontFifth.Stream.ofSignal seed age cut
        ioCheck (state.pack == raw.pack) "The indexed and unindexed initializers disagreed"
        for i in [:p+1] do
          let edge := cut+Int.ofNat i
          let bit := seed edge
          let previous := state
          state := state.push bit
          let next := previous.advanceBlock bit 1
          let column := edge-age
          for high in [false,true] do
            let value := FrontFifth.Stream.observe state high
            ioCheck (value == FrontFifth.Stream.observe next high && value == reference row high age column)
              s!"Mismatched five-line read for period {p+1}, age {age}, column {column}, holes {holes}"
            compared := compared+1
            if i = 0 || age ≤ 2 then
              let cone := fifthCone (planarRule high) seed age column
              ioCheck (value == ((((cone.front,cone.second),cone.third),cone.fourth),cone.fifth))
                "The stream disagreed with direct cone evolution"
              cones := cones+1
  IO.println s!"Checked {compared} stream and block reads against the sparse reference, including {cones} direct cone comparisons."

private def checkPulse : IO Unit := do
  let row := fun z => liveInterval (-3) (-1) z || liveInterval 1 5 z
  let cut : Int := -12
  let initial := FrontFifth.Stream.ofSignal row 5 cut
  let blocks : List FrontStream.Block := [⟨false,9⟩,⟨true,3⟩,⟨false,1⟩,⟨true,5⟩]
  let state := initial.advance blocks
  let expected := ((((false,false),false),false),true)
  for high in [false,true] do
    ioCheck (FrontFifth.Stream.observe state high == expected) "The block stream lost the age-five pulse"
  IO.println "An initially dead column retained its age-five fifth-line pulse in both rules."

private def checkLong : IO Unit := do
  let p : Nat := 2^512-1
  let age : Nat := 4*10^100+2
  let right : Int := 4*(age : Int)
  let row := SparseRow.ofZeros p [residue p (-1),residue p (right+1)]
  let cut : Int := -24
  let chunks : List FrontStream.Block := [⟨true,23⟩,⟨false,1⟩,⟨true,2*age-5⟩]
  let center : Int := (age : Int)-6
  let observed ← IO.mkRef ([] : List FrontFifth.Response)
  let start ← IO.monoNanosNow
  let state := FrontFifth.Stream.ofSparse row age cut
  let ready := state.advance chunks
  observed.set [FrontFifth.Stream.observe ready false,FrontFifth.Stream.observe ready true]
  let done ← IO.monoNanosNow
  let choices ← observed.get
  ioCheck (choices == [reference row false age center,reference row true age center] &&
    choices == [((((false,false),false),false),true),FrontFifth.blank])
    "The long block query disagreed with the sparse reference"
  let dead := ready.advanceBlock false (100*age)
  ioCheck (FrontFifth.Stream.observe dead false == FrontFifth.blank &&
    FrontFifth.Stream.observe dead true == FrontFifth.blank)
    "A long dead block failed to clear the stream"
  IO.println s!"Period 2^512, age 4*10^100+2. Advanced across {FrontStream.span chunks} cells and read {repr choices} in {(done-start)/1000} μs."

def main : IO Unit := do
  checkCuts
  checkPulse
  checkLong
