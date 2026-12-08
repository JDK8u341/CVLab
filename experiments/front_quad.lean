import CVLab.FrontQuad

open CVLab CVLab.PeriodicColumns

private def checkStream : IO Unit := do
  let mut count := 0
  let mut direct := 0
  for p in [:10] do
    let patterns := [0,1,2^(p+1)-1,2^(p+1)-2,1365,2730,241,3299]
    for mask in patterns do
      let row := SparseRow.ofZeros p ((List.finRange (p+1)).filter fun i => !mask.testBit i.val)
      let seed := fun z => row.alive (residue p z)
      for age in [:24] do
        let cut : Int := -3
        let mut state := FrontStream.State.ofSparse row age cut
        for i in [:p+10] do
          let edge := cut+Int.ofNat i
          state := state.push (seed edge)
          let result := FrontQuad.observe state
          let x := edge-age
          unless result == (((row.front age x,row.trail age x),row.inner age x),row.fourth age x) do
            throw (IO.userError s!"Four-line mismatch at period {p+1}, age {age}, cut {edge}, mask {mask}")
          count := count+1
          if age ≤ 2 && i ≤ 4 then
            for high in [false,true] do
              unless result == FrontQuad.Obs (planarRule high) age x seed do
                throw (IO.userError "The shared four-line state disagreed with the plane")
              direct := direct+1
  IO.println s!"Checked {count} four-line reads against sparse decoders and {direct} against direct planar evolution."

private def checkSharp : IO Unit := do
  for k in ([0,1,5,10^100] : List Nat) do
    let t := 4*k+9
    let half := 4*k+3
    let cut := -Int.ofNat half
    let seed := liveInterval cut (Int.ofNat half)
    let state := FrontStream.State.ofSignal seed t cut
    let advanced := state.advance [⟨true,2*half+1⟩,⟨false,6⟩]
    unless FrontQuad.observe advanced == (((false,false),false),true) && !seed (-Int.ofNat t+5) do
      throw (IO.userError s!"The six-column witness failed at age {t}")
  IO.println "The fourth line remained lit at the six-column limit, including age 4*10^100+9."

private def checkLong : IO Unit := do
  let period : Nat := 2^512
  let p := period-1
  let age : Nat := 4*10^100+3
  let anchor : Int := -(Int.ofNat period)*10^80
  let row := SparseRow.ofZeros p [residue p (anchor-1),residue p (anchor+2*Int.ofNat age+400)]
  let cut := anchor-14
  let start ← IO.monoNanosNow
  let first := FrontStream.State.ofSparse row age cut
  let chunks : List FrontStream.Block := [⟨true,13⟩,⟨false,1⟩,⟨true,2*age-1⟩]
  let next := first.advance chunks
  let columns := [anchor+Int.ofNat age-2,anchor+Int.ofNat age-1,anchor+Int.ofNat age]
  let values := [FrontQuad.observe next,FrontQuad.observe (next.push true),
    FrontQuad.observe (next.advanceBlock true 2)]
  unless values.map Prod.fst == [((false,false),true),((false,true),true),((true,true),true)] do
    throw (IO.userError "The shared checkpoint changed a three-line boundary read")
  let done ← IO.monoNanosNow
  unless values == columns.map (fun x => (((row.front age x,row.trail age x),row.inner age x),row.fourth age x)) do
    throw (IO.userError "The four-line checkpoint disagreed with long-period reference decoders")
  IO.println s!"Period 2^512, age 4*10^100+3. Skipped {FrontStream.span chunks} inputs and read {repr values} in {(done-start)/1000} μs."

def main : IO Unit := do
  checkStream
  checkSharp
  checkLong
