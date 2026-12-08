import CVLab.FrontFifthSegment

open CVLab CVLab.FrontFifth.History

private def blockShape (blocks : List FrontStream.Block) : List (Bool × Nat) :=
  blocks.map fun block => (block.value,block.length)

private def checkSummaries : IO Nat := do
  let mut checks := 0
  for bytes in [:1024] do
    let input : List FrontStream.Block := (List.range 10).map fun i =>
      ⟨bytes.testBit i,1+((bytes+i)%3)⟩
    let whole := Segment.compile input
    for split in [:11] do
      let left := Segment.compile (input.take split)
      let right := Segment.compile (input.drop split)
      unless blockShape (Segment.append 8 left right).blocks == blockShape whole.blocks do
        throw (IO.userError s!"Summary splice changed word {bytes} at boundary {split}")
      checks := checks+1
  return checks

private def checkActions (high : Bool) (t : Nat) (late : 28 ≤ t) : IO Nat := do
  let program := BlockProgram.prepare (Compiled.prepare high (phaseOf t))
  let inputs : List (List FrontStream.Block) :=
    [[],[⟨true,7⟩,⟨false,3⟩,⟨true,2⟩],
     [⟨true,11⟩,⟨false,7⟩],[⟨true,11⟩,⟨false,8⟩],
     [⟨false,1⟩,⟨true,7⟩,⟨false,6⟩,⟨true,4⟩,⟨false,1⟩],
     [⟨true,2⟩,⟨false,0⟩,⟨true,5⟩,⟨false,1⟩,⟨true,1⟩],
     Segment.repeated 3 [⟨false,1⟩,⟨true,11⟩]]
  let mut checks := 0
  for input in inputs do
    let summary := Segment.compile input
    let action := summary.prepareAction program late
    for id in List.finRange (minimumCount high t) do
      let code := fromNumber high late id
      let merged := summary.applyTo program late code
      let direct := program.advance late code input
      unless merged == direct && action.run program late code == direct do
        throw (IO.userError s!"Incorrect action for age {t}, ordinal {id.val}, rule flag {high}")
      checks := checks+1
  return checks

private def checkPower : IO Unit := do
  let age : Nat := 4*10^100+27
  have late : 28 ≤ age := by dsimp [age]; omega
  let exponent ← IO.mkRef (10^100 : Nat)
  let pattern : List FrontStream.Block := [⟨true,2*age-15⟩,⟨false,7⟩]
  let summaries ← IO.mkRef (Segment.empty 8)
  let start ← IO.monoNanosNow
  summaries.set (Segment.repeatPowTwo (← exponent.get) (Segment.compile pattern))
  let compiled ← IO.monoNanosNow
  let summary ← summaries.get
  unless summary.saturated && summary.blocks.length ≤ 17 do
    throw (IO.userError "The repeated mixed pattern did not produce the bounded saturated summary")
  IO.println s!"Compiled 2^(10^100) copies of the mixed pattern in {(compiled-start)/1000} μs."
  for high in [false,true] do
    let program := BlockProgram.prepare (Compiled.prepare high (phaseOf age))
    let blank := program.catalog.compress (.inr ⟨0,none⟩)
    let full := program.catalog.compress (.inl ⟨2*age-7,by omega⟩)
    let action ← IO.mkRef (Segment.Action.dependent summary)
    let results ← IO.mkRef blank
    let first ← IO.monoNanosNow
    action.set (summary.prepareAction program late)
    let applied ← IO.monoNanosNow
    let cached ← action.get
    results.set (cached.run program late blank)
    let reused ← IO.monoNanosNow
    let answer ← results.get
    let bit ← IO.mkRef false
    bit.set (program.catalog.decode answer blankFuture 0).2
    let queried ← IO.monoNanosNow
    unless (← bit.get) == !high && answer == cached.run program late full &&
        answer == summary.applyTo program late full do
      throw (IO.userError "Reusing the saturated summary changed the expected fifth-line pulse")
    IO.println s!"Rule flag {high} cached the result in {(applied-first)/1000} μs, reused it in {(reused-applied)/1000} μs and read the fifth bit in {(queried-reused)/1000} μs."
  let pure := Segment.repeatPowTwo 333 (Segment.compile [⟨true,7⟩])
  unless blockShape pure.blocks == [(true,7*2^333)] do
    throw (IO.userError "The all-live repeated segment lost its exact length")

def main : IO Unit := do
  let merges ← checkSummaries
  let mut actions := 0
  for t in [28,29,30,31,44,55] do
    if late : 28 ≤ t then
      for high in [false,true] do
        actions := actions+(← checkActions high t late)
  IO.println s!"Checked {merges} summary splices and {actions} actions against the original block evaluator."
  checkPower
