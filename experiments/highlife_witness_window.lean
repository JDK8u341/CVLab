import CVLab.HighLifeWitnessWindow

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause
open CVLab.HighLifeRowBlocks.Clause.WitnessWindow

private def pinSource {k : Nat} (mask : Nat) (i : Fin k) : Bool := mask.testBit i.val

private def expose : Fin 3 → Fin 8 := fun i => ⟨i.val,by omega⟩

private def clauses : List (Clause (Fin 8)) :=
  [.arrow 0 3,.arrow 1 3,.arrow 0 4,.arrow 1 4,.arrow 1 5,.arrow 2 5,.pin 6 true,.pin 7 false]

private def outputs : List (Fin 8) := [3,4,6,7,5,4,5,6]

private def checkSmall : IO Unit := do
  let mut windows := 0
  let mut boundaries := 0
  for cs in [clauses,.arrow 0 1 :: clauses] do
    let s := summarize cs expose
    let plan := leastPlan cs expose outputs
    let some p := Program.ofRows plan.rows | throw (IO.userError "the observation compiler rejected a nonempty plan")
    let mut inputs := []
    for root in List.range 8 do
      let v := pinSource root
      let realizations := (List.range 256).filter fun mask =>
        cs.all (eval (pinSource mask)) && (List.finRange 3).all (fun i => pinSource mask (expose i) == v i)
      unless s.check v == !realizations.isEmpty do
        throw (IO.userError "the separator check disagreed with exhaustive assignments")
      if !realizations.isEmpty then
        let reference := outputs.toArray.map fun out => realizations.all (fun mask => pinSource mask out)
        let bits := (plan.input v).get
        unless (List.range outputs.length).all (fun i => p.read bits i == reference[i]!) do
          throw (IO.userError "the compiled witness was not the least satisfying assignment")
        inputs := (bits,reference)::inputs
        boundaries := boundaries+1
    for (x,xref) in inputs do
      for (y,yref) in inputs do
        unless (p.signature x == p.signature y) == (xref == yref) do
          throw (IO.userError "the observational signature was not exact")
        for lo in List.range (outputs.length+2) do
          for hi in List.range (outputs.length+2) do
            let first := (List.range outputs.length).find? (fun i => lo ≤ i && i < hi && xref[i]! != yref[i]!)
            unless p.firstDifference x y lo hi == first && p.differenceVisits x y lo hi ≤ p.height do
              throw (IO.userError "the window difference was not the first change in the reference")
            windows := windows+1
  IO.println s!"{boundaries} admitted boundaries matched the exhaustive least assignments. {windows} ordered windows and all signatures matched the reference."

private def checkShared : IO Unit := do
  let plan := leastPlan clauses expose outputs
  let some unit := Program.ofRows plan.rows | throw (IO.userError "the repeated witness did not compile")
  let long := unit.repeatPow2 128
  let width := 8*(2^128 : Nat)
  let zero := (plan.input (pinSource 0)).get
  let two := (plan.input (pinSource 4)).get
  let both := (plan.input (pinSource 5)).get
  let middle := (plan.input (pinSource 2)).get
  let origin : Int := -(width : Int)
  let mark (i : Nat) : Point := (0,4*(origin+(i : Int))+1)
  let first := long.firstDifference zero two (width-5) width
  let visits := long.differenceVisits zero two (width-5) width
  unless long.width == width && unit.entryCount == 2 && long.entryCount == unit.entryCount &&
      long.signature both == long.signature middle && (long.firstDifference both middle 0 width).isNone &&
      long.differenceVisits both middle 0 width == 1 && first == some (width-4) && visits == 132 &&
      (long.firstDifference zero two (width-1) width).isNone &&
      long.differenceVisits zero two (width-1) width == 1 &&
      (List.range 4).all (fun t =>
        long.cellAt zero origin (width+t) (mark (width-4)) != long.cellAt two origin (width+t) (mark (width-4)) &&
        long.cellAt zero origin (width+t) (mark (width-5)) == long.cellAt two origin (width+t) (mark (width-5))) do
    throw (IO.userError "the huge ordered readout expanded or lost a shared context or marker")
  IO.println s!"The 8*2^128 ordered outputs kept {long.entryCount} root entries. Equivalent contexts took one visit, and the remote first change took {visits} visits at a 132-bit scale."

private def wideExpose : Fin 12 → Fin 14 := fun i => ⟨i.val,by omega⟩

private def wideClauses : List (Clause (Fin 14)) :=
  (List.finRange 12).map fun i => .arrow (wideExpose i) (if i.val < 6 then 12 else 13)

private def checkWide : IO Unit := do
  let s := summarize wideClauses wideExpose
  let plan := leastPlan wideClauses wideExpose [12,13,12,13]
  let some term := Program.ofRows plan.rows | throw (IO.userError "the 12-port plan was rejected")
  let x := (plan.input (pinSource 1)).get
  let y := (plan.input (pinSource 2)).get
  let z := (plan.input (pinSource 64)).get
  unless ([0,1,2,64,4095] : List Nat).all (fun mask => s.check (pinSource mask)) &&
      plan.key.length == 12 && term.entryCount == 2 && term.signature x == term.signature y &&
      term.signature x != term.signature z && term.firstDifference x z 0 4 == some 0 &&
      term.firstDifference x z 1 4 == some 1 do
    throw (IO.userError "the wide boundary lost independent inputs or confused observational equivalence")
  IO.println "The 12-port example kept all 12 input identities and two readout descriptions, with no valuation-pair table."

def main : IO Unit := do
  checkSmall
  checkShared
  checkWide
