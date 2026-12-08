import CVLab.FrontFifthBlockProgram

open CVLab CVLab.PeriodicColumns

namespace CVLab.FrontFifth.History

private def checkAll (high : Bool) (age : Nat) (late : 28 ≤ age) : IO Nat := do
  let program := BlockProgram.prepare (Compiled.prepare high (phaseOf age))
  let lengths := [0,1,2,3,6,7,8,9,14,15,16,2*age-1,2*age,2*age+1]
  let mut checks := 0
  for ordinal in List.finRange (minimumCount high age) do
    let code := fromNumber high late ordinal
    let past := (program.witness code).representative age
    unless program.catalog.encode past == code do
      throw (IO.userError s!"The stored representative had the wrong ordinal {ordinal.val}")
    for bit in [false,true] do
      for length in lengths do
        let actual := program.appendBlock late code bit length
        let expected := program.catalog.encode (afterSegment past (fun _ => bit) length)
        unless actual == expected do
          throw (IO.userError s!"Incorrect update at age {age}, ordinal {ordinal.val}, bit {bit}, length {length}")
        checks := checks+1
  return checks

private def checkStream (high : Bool) (age : Nat) (late : 28 ≤ age) : IO Nat := do
  let program := BlockProgram.prepare (Compiled.prepare high (phaseOf age))
  let pasts : List (Int → Bool) :=
    [canonical (2*age+5),canonical 3,fun z => z%31 != 5 && z%31 != 6,
     fun z => liveInterval (8-2*(age : Int)) (-8) z || canonical 4 z]
  let blocks : List FrontStream.Block := [⟨true,9⟩,⟨false,3⟩,⟨true,2⟩,⟨false,1⟩,⟨false,0⟩]
  let merged : List FrontStream.Block := [⟨true,4⟩,⟨true,5⟩,⟨false,3⟩,⟨true,2⟩,⟨false,1⟩]
  let mut checks := 0
  for past in pasts do
    let code := program.catalog.encode past
    let updated := program.advance late code blocks
    unless updated == program.advance late code merged do
      throw (IO.userError "Equivalent block partitions produced different ordinals")
    let mut stream := FrontFifth.Stream.ofSignal past age 0
    for block in blocks do
      for _ in [:block.length] do
        stream := stream.push block.value
    for offset in [:12] do
      let future := fun z : Int => z % 9 != 8
      stream := stream.push (future offset)
      unless program.catalog.decode updated future offset == FrontFifth.Stream.observe stream high do
        throw (IO.userError s!"Stream replay disagreed at age {age}, offset {offset}, rule flag {high}")
      checks := checks+1
  return checks

private def checkHuge : IO Unit := do
  let age : Nat := 4*10^100+27
  have late : 28 ≤ age := by dsimp [age]; omega
  for high in [false,true] do
    let prepared ← IO.mkRef (BlockProgram.prepare (Compiled.prepare high (phaseOf age)))
    let program ← prepared.get
    let blank := program.catalog.compress (.inr ⟨0,none⟩)
    let blocks : List FrontStream.Block := [⟨true,2*age-15⟩,⟨false,7⟩]
    let results ← IO.mkRef blank
    let start ← IO.monoNanosNow
    results.set (program.advance late blank blocks)
    let afterAdvance ← IO.monoNanosNow
    let code ← results.get
    let bits ← IO.mkRef false
    bits.set (program.catalog.decode code blankFuture 0).2
    let afterRead ← IO.monoNanosNow
    unless (← bits.get) == !high do
      throw (IO.userError "The long block update did not recover the known fifth-line pulse")
    let earlier : Code age := .inr ⟨0,some (8,⟨0,by decide⟩)⟩
    unless program.catalog.compress earlier == code do
      throw (IO.userError "The long block update did not produce the expected endpoint class")
    unless program.appendBlock late code false (8*10^100) == blank do
      throw (IO.userError "A huge dead block retained old history")
    IO.println s!"Rule flag {high} advanced two blocks in {(afterAdvance-start)/1000} μs and queried one bit in {(afterRead-afterAdvance)/1000} μs."

def runBlockTests : IO Unit := do
  let mut transitions := 0
  let mut reads := 0
  for age in [28,29,30,31,40,53] do
    if late : 28 ≤ age then
      for high in [false,true] do
        transitions := transitions+(← checkAll high age late)
        reads := reads+(← checkStream high age late)
  IO.println s!"Compared {transitions} ordinal updates with direct history encoding, and {reads} reads with the uncompressed stream."
  checkHuge

end CVLab.FrontFifth.History

def main : IO Unit := CVLab.FrontFifth.History.runBlockTests
