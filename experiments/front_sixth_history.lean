import CVLab.FrontSixthHistoryExamples

open CVLab CVLab.PeriodicColumns CVLab.FrontSixth.History
open CVLab.FrontFifth.History (canonical blankFuture)

private def checkCones : IO Nat := do
  let mut reads := 0
  for age in ([60,61,62,63] : List Nat) do
    if late : 60 ≤ age then
      let pasts : List (Int → Bool) := [
        canonical (2*age+11),
        fun z => liveInterval (-2*(age : Int)) (-5) z || canonical 2 z,
        fun z => z%19 != 3 && z%17 != 2]
      let futures : List (Int → Bool) := [blankFuture,fun z => z % 37 != 3]
      for past in pasts do
        let code := encode age past
        for future in futures do
          for offset in [0,2,6,7,2*age] do
            let row := FrontPair.join past future
            for high in [false,true] do
              let actual := decode high age late code future offset
              let direct := sixthCone (planarRule high) row age ((offset : Int)-age)
              unless actual == (FrontFifth.readColumn direct.outer,direct.sixth) do
                throw (IO.userError s!"The six-line history disagreed at age {age} and offset {offset}, rule {high}.")
              reads := reads+1
  return reads

private def checkLong : IO Unit := do
  for high in [false,true] do
    let age : Nat := 4*10^100+(if high then 28 else 29)
    have late : 60 ≤ age := by cases high <;> dsimp [age] <;> omega
    let right : Fin (7-(0 : Fin 7).val) := if high then ⟨3,by decide⟩ else ⟨2,by decide⟩
    let code : Code age := .inr ⟨0,some (0,right)⟩
    let safe := fun _ : Int => true
    let stored ← IO.mkRef code
    let bit ← IO.mkRef false
    let start ← IO.monoNanosNow
    bit.set (decode high age late (← stored.get) safe 0).2
    let finish ← IO.monoNanosNow
    unless (← bit.get) do
      throw (IO.userError "The prepared six-line history lost its isolated pulse.")
    for offset in [:7] do
      let observed := decode high age late code safe offset
      unless observed.1 == FrontFifth.blank &&
          observed == decode high age late code blankFuture offset do
        throw (IO.userError "The prepared six-line prefix depended on the future or changed a five-line read.")
    IO.println s!"The age 4*10^100+{if high then 28 else 29} pulse read took {(finish-start)/1000} μs."

def main : IO Unit := do
  let reads ← checkCones
  IO.println s!"Compared {reads} endpoint-history decodes with direct six-line cones."
  checkLong
