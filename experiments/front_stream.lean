import CVLab.FrontStream

open CVLab CVLab.PeriodicColumns CVLab.FrontStream

private def checkEarly : IO Unit := do
  for age in List.finRange 4 do
    for mask in [:128] do
      let past := fun i : Nat => mask.testBit (i+1)
      let run := ((List.range (2*age.val)).find? (fun i => !(past i))).getD (2*age.val)
      let state : FrontContinuation.State (2*age.val) := ⟨run%(2*age.val+1),Nat.mod_lt _ (by omega)⟩
      let seed := fun x : Int => decide (x ≤ 0) && mask.testBit (-x).toNat
      let result := earlyRead age state (mask.testBit 0)
      for high in [false,true] do
        unless result == Obs (planarRule high) age.val (-Int.ofNat age.val) seed do
          throw (IO.userError "An early two-line read disagreed with the direct plane")
  IO.println "The early minimal state compared 1,024 reads with direct planes."

private def checkSmall : IO Unit := do
  let mut count := 0
  let mut physical := 0
  for p in [:12] do
    let patterns := [0,1,2^(p+1)-1,2^(p+1)-2,1365,2730,241,3299]
    for mask in patterns do
      let row := SparseRow.ofZeros p ((List.finRange (p+1)).filter fun i => !mask.testBit i.val)
      let seed := fun z => row.alive (residue p z)
      for age in [:22] do
        let cut : Int := -3
        let mut state := State.ofSparse row age cut
        for i in [:p+10] do
          let edge := cut+Int.ofNat i
          state := state.push (seed edge)
          let answer := state.observe
          let x := edge-age
          unless answer == (row.front age x,row.trail age x) do
            throw (IO.userError s!"Stream mismatch for period {p+1}, age {age}, edge {edge}, mask {mask}")
          count := count+1
          if age ≤ 2 && i ≤ 4 then
            for high in [false,true] do
              unless answer == Obs (planarRule high) age x seed do
                throw (IO.userError "Streaming pair disagreed with direct evolution")
              physical := physical+1
  IO.println s!"Checked {count} streamed pairs, including {physical} direct Life and HighLife comparisons."

private def checkBlocks : IO Unit := do
  for value in [false,true] do
    for age in [6,7,14,15,28,29,40] do
      for length in [:41] do
        let p : Nat := 1
        let row := if value then SparseRow.full p else SparseRow.ofZeros p [0,1]
        let state := State.ofSparse row age 0
        let single := state.advanceBlock value length
        let chunks := state.advance [⟨value,length/2⟩,⟨value,length-length/2⟩]
        let scanned := (List.replicate length value).foldl State.push state
        let expected := (value,value && age % 2 == 1)
        unless single.observe == expected && chunks.observe == expected && scanned.observe == expected do
          throw (IO.userError s!"Repeated input failed at age {age} and length {length}")
  IO.println "Constant blocks agreed with streaming on both sides of the 14-cell flush."

private def checkLong : IO Unit := do
  let period : Nat := 2^512
  let p := period-1
  let age : Nat := 4*10^100+3
  let anchor : Int := -(Int.ofNat period)*10^80
  let row := SparseRow.ofZeros p [residue p (anchor-1),residue p (anchor+2*Int.ofNat age+400)]
  let cut := anchor-14
  let start ← IO.monoNanosNow
  let first := State.ofSparse row age cut
  let chunks : List Block := [⟨true,13⟩,⟨false,1⟩,⟨true,2*age-1⟩]
  let next := first.advance chunks
  let positions := [anchor+Int.ofNat age-2,anchor+Int.ofNat age-1,anchor+Int.ofNat age]
  let actual := [next.observe,(next.push true).observe,(next.advanceBlock true 2).observe]
  unless actual == [(false,false),(false,true),(true,true)] do
    throw (IO.userError s!"Large stream missed the edge transition, got {repr actual}")
  let done ← IO.monoNanosNow
  unless actual == positions.map (fun x => (row.front age x,row.trail age x)) do
    throw (IO.userError "Large-block reads did not match the two sparse reference readers")
  IO.println s!"Period 2^512, age 4*10^100+3. Prepared the cut, skipped {span chunks} input cells and read three pairs in {(done-start)/1000} μs."

def main : IO Unit := do
  checkEarly
  checkSmall
  checkBlocks
  checkLong
