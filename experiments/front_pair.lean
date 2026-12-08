import CVLab.FrontPair

open CVLab CVLab.PeriodicColumns

private def checkShapes : IO Unit := do
  for length in [:27] do
    let lo : Int := -13
    let hi := lo+(length : Int)-1
    for age in [:23] do
      let shape := FrontPair.prepareTrail lo hi age
      for i in [:length+4] do
        let x := lo+(i : Int)-2
        unless shape.read x == readRun lo hi age x do
          throw (IO.userError s!"The prepared second-line shape changed length {length}, age {age}, column {x}")
  IO.println "Second-line shapes agreed with the point decoder through age 22, including empty and terminal intervals."

private def checkSmall : IO Unit := do
  let origin : Int := -3
  let mut total := 0
  let mut replayed := 0
  for p in [:8] do
    let last : Fin (p+1) := ⟨p,by omega⟩
    let patterns : List (List (Fin (p+1))) := [[],[0],[last],[0,last],
      (List.finRange (p+1)).filter fun i => i.val % 2 == 0]
    for zeros in patterns do
      let row := SparseRow.ofZeros p zeros
      let seed := fun z => row.alive (residue p z)
      for age in [:9] do
        for start in [:p+2] do
          let anchor := (start : Int)-2
          let compiled := FrontPair.sparse row anchor age
          for i in [:p+4] do
            let x := anchor+(i : Int)-3
            let low := min anchor x
            let high := max anchor x
            let sameRun := row.clearCyclic (residue p low) (high-low+1).toNat
            let expected := if sameRun then some (row.front age x,row.trail age x) else none
            let actual := compiled.query x
            unless actual == expected do
              throw (IO.userError s!"Incorrect shared run for period {p+1}, anchor {anchor}, age {age}, column {x}")
            total := total+1
            if age ≤ 2 then
              if let some bits := actual then
                for high in [false,true] do
                  let initial := rowSeed origin seed
                  let r := planarRule high
                  unless bits == (evolve r age initial (x,origin-age),evolve r age initial (x,origin-age+1)) do
                    throw (IO.userError "The two-line query disagreed with direct planar evolution")
                  replayed := replayed+1
  IO.println s!"Checked {total} paired queries, including {replayed} two-line comparisons with direct planar stepping."

private def checkObstruction : IO Unit := do
  for t in ([4,8,12,16,20] : List Nat) do
    let start := -2*Int.ofNat t
    let a := liveInterval start (-3)
    let b := liveInterval start (-2)
    let x := -Int.ofNat t
    let initial (row : Int → Bool) := (List.range (4*t+1)).toArray.map fun i =>
      (row (Int.ofNat i-2*Int.ofNat t),false)
    let reference (row : Int → Bool) : Bool × Bool := Id.run do
      let mut lines := initial row
      for _ in [:t] do
        let prev := lines
        lines := (List.range (4*t+1)).toArray.map fun i =>
          let column (j : Int) := if j < 0 then (false,false) else prev[j.toNat]?.getD (false,false)
          let (a,b) := column (Int.ofNat i-1)
          let (c,d) := column (Int.ofNat i)
          let (e,f) := column (Int.ofNat i+1)
          (a && c && e,life c (bit a + bit e + bit b + bit d + bit f))
      return lines[t]?.getD (false,false)
    unless reference a == (false,false) && reference b == (false,true) &&
        !readRun start (-3) t x && readRun start (-2) t x do
      throw (IO.userError s!"The joint stream lower-bound witness failed at age {t}")
  IO.println "Five positive multiples of four reproduced the second-line distinction."

private def checkHuge : IO Unit := do
  let p := 2^512-1
  let age : Nat := 4*10^100+2
  let x : Int := -((p+1 : Nat) : Int)*10^80
  let zeros := [residue p (x-1),residue p (x+2*Int.ofNat age+8193)]
  let row := SparseRow.ofZeros p zeros
  unless zeros.all (fun i => !row.alive i) do
    throw (IO.userError "The long-run sparse index omitted an endpoint")
  let start ← IO.monoNanosNow
  let compiled := FrontPair.sparse row x age
  unless (compiled.query x).isSome do
    throw (IO.userError "The benchmark anchor was not admitted")
  let prepared ← IO.monoNanosNow
  let count := 1024
  let columns := (List.range count).map fun i => x+Int.ofNat age+Int.ofNat i-512
  let output := columns.map compiled.query
  unless output[511]? == some (some (false,true)) && output[512]? == some (some (true,false)) do
    throw (IO.userError "The long run did not retain its sparse boundary pulse")
  let answered ← IO.monoNanosNow
  let reference := columns.map fun col => some (row.front age col,row.trail age col)
  unless output == reference do
    throw (IO.userError "The shared run changed a long-clock pair")
  let checked ← IO.monoNanosNow
  IO.println s!"Period 2^512, age 4*10^100+2, {count} pairs. Preparation: {(prepared-start)/1000} μs. Shared reads: {(answered-prepared)/1000} μs. Independent reads: {(checked-answered)/1000} μs."

def main : IO Unit := do
  checkShapes
  checkSmall
  checkObstruction
  checkHuge
