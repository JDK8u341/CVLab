import CVLab.FrontContinuation

open CVLab CVLab.PeriodicColumns CVLab.FrontContinuation

private def checkRefinement : IO Unit := do
  for cap in [:13] do
    let original := machine cap
    let certificate := original.certifyAll
    unless (original.certify cap).isNone && certificate.depth == cap && certificate.classes.size == cap+1 do
      throw (IO.userError s!"Continuation refinement did not stabilize at the cap {cap}")
    for s in List.finRange (cap+1) do
      let word := List.replicate (cap+3) (1 : Fin 2)
      let expected := (List.range word.length).map (liveRead s)
      unless original.trace s word == expected && word.foldl original.next s == jumpLive s word.length do
        throw (IO.userError s!"A repeated live block disagreed with streaming at cap {cap} and state {s.val}")
  IO.println "Thirteen caps matched the sharp refinement depth, class count, and live-block formulas."

private def checkSmall : IO Unit := do
  let origin : Int := -7
  let mut queries := 0
  let mut planar := 0
  for p in [:10] do
    let final : Fin (p+1) := ⟨p,by omega⟩
    let patterns : List (List (Fin (p+1))) :=
      [[],[0],[final],(List.finRange (p+1)).filter fun i => i.val % 2 == 0]
    for zeros in patterns do
      let row := SparseRow.ofZeros p zeros
      let seed := fun z => row.alive (residue p z)
      for cut in [:p+4] do
        let edge : Int := (cut : Int)-3
        for age in [:5] do
          let block := sparseBlock row edge (2*age)
          for offset in [:7] do
            let node := edge+(offset : Int)-age
            let promised := (List.range (offset+1)).all fun i => seed (edge+(i : Int))
            let expected := if promised then some (row.front age node) else none
            let answer := block.query offset
            unless answer == expected do
              throw (IO.userError s!"Incorrect cut or live-block boundary for period {p+1}, cut {edge}, age {age}")
            queries := queries+1
            if age ≤ 2 then
              if let some bit := answer then
                for high in [false,true] do
                  unless evolve (planarRule high) age (rowSeed origin seed) (node,origin-age) == bit do
                    throw (IO.userError "The block read disagreed with direct planar evolution")
                  planar := planar+1
  IO.println s!"Checked {queries} sparse block requests and {planar} successful reads by direct planar stepping."

private def checkHuge : IO Unit := do
  let p := 2^512-1
  let age : Nat := 10^100+17
  let edge : Int := -((p+1 : Nat) : Int)*10^80
  let zeros := [residue p (edge-(age : Int)-1),residue p (edge+((2*age : Nat) : Int)+2)]
  let indexedAt ← IO.monoNanosNow
  let row := SparseRow.ofZeros p zeros
  unless zeros.all (fun i => !row.alive i) do
    throw (IO.userError "Missing dead sites in the long-period index")
  let start ← IO.monoNanosNow
  let block := sparseBlock row edge (2*age)
  unless block.past.val == age && block.limit == some (2*age+2) do
    throw (IO.userError "The prepared cut lost a long-run endpoint")
  let prepared ← IO.monoNanosNow
  let width := 4096
  let offsets := (List.range width).map fun i => age-width/2+i
  let output := offsets.map block.query
  unless output == (List.range width).map (fun i => some (decide (width/2 ≤ i))) do
    throw (IO.userError "The long live block did not light at the predicted boundary")
  let answered ← IO.monoNanosNow
  let reference := offsets.map fun offset => some (row.front age (edge+Int.ofNat offset-age))
  unless output == reference && block.query (2*age+2) == none do
    throw (IO.userError "The prepared block disagreed with the independent sparse decoder")
  let checked ← IO.monoNanosNow
  IO.println s!"Period 2^512, horizon 10^100+17, {width} reads. Sparse index: {(start-indexedAt)/1000} μs. Cut preparation: {(prepared-start)/1000} μs. Shared queries: {(answered-prepared)/1000} μs. Independent point queries: {(checked-answered)/1000} μs."

def main : IO Unit := do
  checkRefinement
  checkSmall
  checkHuge
