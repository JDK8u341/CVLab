import CVLab.FrontTriple

open CVLab CVLab.PeriodicColumns

private def checkAgeTwo : IO Unit := do
  let quotient := FrontTriple.AgeTwo.certificate.classes
  unless quotient.size == 6 && quotient.representatives.toArray.map Fin.val == #[0,7,8,12,14,15] do
    throw (IO.userError "The age-two quotient changed its stable representatives")
  for mask in [:16] do
    let past := fun z : Int => decide (-4 ≤ z ∧ z < 0) && mask.testBit (z+4).toNat
    let code := FrontTriple.AgeTwo.encode past
    for word in [:16] do
      let future := fun z : Int => word.testBit z.toNat
      for offset in [:4] do
        let actual := FrontTriple.AgeTwo.decode code future offset
        for high in [false,true] do
          unless actual == FrontTriple.Obs (planarRule high) 2 (Int.ofNat offset-2) (FrontPair.join past future) do
            throw (IO.userError "The six-state quotient disagreed with the plane")
  IO.println "The age-two quotient checked 2,048 reads from four-bit histories and continuations."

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
          let result := FrontTriple.observe state
          let x := edge-age
          unless result == ((row.front age x,row.trail age x),row.inner age x) do
            throw (IO.userError s!"Three-line mismatch at period {p+1}, age {age}, cut {edge}, mask {mask}")
          count := count+1
          if age ≤ 2 && i ≤ 4 then
            for high in [false,true] do
              unless result == FrontTriple.Obs (planarRule high) age x seed do
                throw (IO.userError "The shared three-line state disagreed with the plane")
              direct := direct+1
  IO.println s!"Checked {count} three-line reads against sparse decoders and {direct} against direct planar evolution."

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
  let values := [FrontTriple.observe next,FrontTriple.observe (next.push true),
    FrontTriple.observe (next.advanceBlock true 2)]
  unless values.map Prod.fst == [(false,false),(false,true),(true,true)] do
    throw (IO.userError "The shared checkpoint changed a two-line boundary read")
  let done ← IO.monoNanosNow
  unless values == columns.map (fun x => ((row.front age x,row.trail age x),row.inner age x)) do
    throw (IO.userError "The three-line checkpoint disagreed with long-period reference decoders")
  IO.println s!"Period 2^512, age 4*10^100+3. Skipped {FrontStream.span chunks} inputs and read {repr values} in {(done-start)/1000} μs."

def main : IO Unit := do
  checkAgeTwo
  checkStream
  checkLong
