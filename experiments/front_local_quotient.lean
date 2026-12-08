import CVLab.FrontLocalResults

open CVLab CVLab.FrontLocalMachine CVLab.FrontLocalQuotient CVLab.PeriodicColumns

private def check (candidate : Candidate t states) (high five : Bool) : IO Nat := do
  let mut reads := 0
  for raw in [:16] do
    let left := past (BitVec.ofNat (2*t) (6227*raw+239))
    let code := candidate.encode left
    for word in [1431655765,67240615] do
      let future := fun z : Int => (word : Nat).testBit z.toNat
      let seed := FrontPair.join left future
      for offset in [:2*t+3] do
        let column := (offset : Int)-t
        let expected := project five (FrontFifth.readColumn (fifthCone (planarRule high) seed t column))
        unless candidate.decode code future offset == expected &&
            candidate.decodeAt code future offset == expected do
          throw (IO.userError s!"Wrong class read at age {t}, offset {offset}, rule flag {high}, line flag {five}")
        reads := reads+1
  pure reads

private def checkAge (four : Candidate t a) (lifeFive : Candidate t b) (highFive : Candidate t c) : IO Nat := do
  let lifeFour ← check four false false
  let highFour ← check four true false
  let lifeRead ← check lifeFive false true
  let highRead ← check highFive true true
  let reads := lifeFour+highFour+lifeRead+highRead
  IO.println s!"Age {t}. Four lines: {a}. Five lines: {b} in Life and {c} in HighLife. Compared {reads} reads."
  pure reads

private def rejectAltered : IO Unit := do
  let original := Age5.lifeFive
  let row := original.table[0]
  let changedOutput := { original with table := original.table.set 0 (⟨⟨row.1.1 ^^^ 1,row.1.2⟩,row.2⟩) }
  let changedState := if row.1.2 == 0 then 1 else 0
  let changedNext := { original with table := original.table.set 0 (⟨⟨row.1.1,changedState⟩,row.2⟩) }
  unless original.validate false true && !(changedOutput.check false true false) &&
      !(changedNext.check false true false) do
    throw (IO.userError "The verifier failed to reject an altered output or transition")
  IO.println "The verifier accepted the age-five certificate and rejected separate output and transition mutations."

private def checkDistant : IO Unit := do
  let offset : Nat := 10^100
  let future := liveInterval ((offset : Int)-13) ((offset : Int)-3)
  let observed ← IO.mkRef ([] : List FrontFifth.Response)
  let start ← IO.monoNanosNow
  observed.set [Age7.lifeFive.decodeAt 1 future offset,Age7.highFive.decodeAt 1 future offset]
  let done ← IO.monoNanosNow
  let bits ← observed.get
  unless bits == [FrontFifth.blank,((((false,false),false),false),true)] do
    throw (IO.userError s!"Distant query produced {repr bits}")
  IO.println s!"Offset 10^100 at age seven returned {repr bits} in {(done-start)/1000} μs."

private def checkTerminalFamily : IO Unit := do
  for k in ([0,1,10^100] : List Nat) do
    let half : Int := 4*(k : Int)+19
    let age := 4*k+27
    let seed := liveInterval (-half) half
    let core : FrontStream.LiveCore seed age 8 0 := fun z lo hi =>
      decide_eq_true (by dsimp [half,age] at *; omega)
    let life := FrontFifth.readOnCore false age 0 seed core
    let highLife := FrontFifth.readOnCore true age 0 seed core
    unless !seed (-(age : Int)+7) && life.2 && !highLife.2 do
      throw (IO.userError s!"The width-39 terminal family disagreed at age {age}")
  IO.println "The seventh-column cutoff failed for Life at ages 27, 31 and 4*10^100+27."

def main : IO Unit := do
  let a ← checkAge Age4.four Age4.lifeFive Age4.highFive
  let b ← checkAge Age5.four Age5.lifeFive Age5.highFive
  let c ← checkAge Age6.four Age6.lifeFive Age6.highFive
  let d ← checkAge Age7.four Age7.lifeFive Age7.highFive
  IO.println s!"Compared {a+b+c+d} decoded reads to direct cone evolution."
  rejectAltered
  checkDistant
  checkTerminalFamily
