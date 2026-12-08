import CVLab.FrontSixthBlockProgram

open CVLab CVLab.FrontSixth.History
open CVLab.FrontFifth.History (blankFuture phaseOf)

private def checkCodes (high : Bool) (age : Nat) (late : 60 ≤ age) : IO (Nat × Nat) := do
  let program := BlockProgram.prepare (Compiled.prepare high (phaseOf age))
  let five := FrontFifth.History.Compiled.prepare high (phaseOf age)
  let future := fun z : Int => z % 17 != 2
  let mut reads := 0
  let mut projections := []
  for ordinal in List.finRange (minimumCount high age) do
    let code := fromNumber high ordinal
    let raw := program.witness code
    unless number high code == ordinal && program.catalog.compress raw == code do
      throw (IO.userError s!"Unreachable ordinal {ordinal.val} at age {age}.")
    let projected := program.catalog.forget five code
    projections := (FrontFifth.History.number high (by omega) projected).val :: projections
    for offset in [0,2,7] do
      let decoded := program.catalog.decode late code future offset
      unless decoded == decode high age late raw future offset &&
          decoded.1 == five.decode projected future offset do
        throw (IO.userError s!"Six-line catalog or five-line projection differed at age {age}, offset {offset}.")
      reads := reads+1
  unless projections.eraseDups.length == FrontFifth.History.minimumCount high age do
    throw (IO.userError s!"Five-line projection missed a class at age {age}.")
  return (minimumCount high age,reads)

private def checkBlocks (high : Bool) (age : Nat) (late : 60 ≤ age) : IO Nat := do
  let program := BlockProgram.prepare (Compiled.prepare high (phaseOf age))
  let five := FrontFifth.History.BlockProgram.prepare (FrontFifth.History.Compiled.prepare high (phaseOf age))
  let examples : List (List FrontStream.Block) :=
    [[],[⟨true,0⟩,⟨false,0⟩],[⟨true,13⟩,⟨false,2⟩,⟨true,4⟩],
     [⟨false,1⟩,⟨true,8⟩,⟨false,7⟩],[⟨true,2*age+11⟩,⟨false,8⟩]]
  let mut checks := 0
  for past in [fun z : Int => z%11 != 0,fun _ => true,blankFuture] do
    let code := program.catalog.encode past
    for blocks in examples do
      let actual := program.advance late code blocks
      let expected := program.catalog.encode (FrontFifth.History.advancePast past blocks)
      unless actual == expected &&
          program.catalog.forget five.catalog actual ==
            five.advance (by omega) (program.catalog.forget five.catalog code) blocks do
        throw (IO.userError s!"Six-line block update differed at age {age}.")
      checks := checks+1
  return checks

private def checkLong : IO Unit := do
  for high in [false,true] do
    let t : Nat := 4*10^100+(if high then 28 else 29)
    have late : 60 ≤ t := by cases high <;> dsimp [t] <;> omega
    let program ← IO.mkRef (BlockProgram.prepare (Compiled.prepare high (phaseOf t)))
    let ready ← program.get
    let initial := ready.catalog.compress (.inr ⟨0,none⟩)
    let dead : Nat := if high then 4 else 5
    let blocks : List FrontStream.Block := [⟨true,2*t-dead⟩,⟨false,dead⟩]
    let channel ← IO.mkRef initial
    let start ← IO.monoNanosNow
    channel.set ((← program.get).advance late initial blocks)
    let advanced ← IO.monoNanosNow
    let answer ← channel.get
    let output ← IO.mkRef (FrontFifth.blank,false)
    output.set ((← program.get).catalog.decode late answer blankFuture 0)
    let queried ← IO.monoNanosNow
    unless (← output.get) == (FrontFifth.blank,true) do
      throw (IO.userError "The huge mixed addition did not produce the expected isolated sixth-line pulse.")
    IO.println s!"Rule {high} updated the huge history in {(advanced-start)/1000} μs and read its sixth-line pulse in {(queried-advanced)/1000} μs."

def main : IO Unit := do
  let mut codes := 0
  let mut reads := 0
  let mut updates := 0
  for age in [60,61,62,63] do
    if late : 60 ≤ age then
      for high in [false,true] do
        let (n,checked) ← checkCodes high age late
        codes := codes+n
        reads := reads+checked
        updates := updates+(← checkBlocks high age late)
  IO.println s!"Reached all {codes} ordinals across both rules and all phases, with {reads} reads and {updates} block updates."
  checkLong
