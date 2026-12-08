import CVLab.FrontFifthCatalog

open CVLab CVLab.PeriodicColumns

namespace CVLab.FrontFifth.History

private def allCodes (age : Nat) : List (Code age) :=
  (List.finRange (2*age-6)).map Sum.inl ++
    (List.finRange 7).flatMap fun count =>
      .inr ⟨count,none⟩ :: (List.finRange 15).flatMap fun left =>
        (List.finRange (7-count.val)).map fun right => .inr ⟨count,some (left,right)⟩

private def checkCatalog (age : Nat) (late : 28 ≤ age) (high : Bool) : IO Nat := do
  let compiled := Compiled.prepare high (phaseOf age)
  let mut queries := 0
  let mut labels := []
  for code in allCodes age do
    let label := compiled.compress code
    let n := number high late label
    labels := n.val :: labels
    unless fromNumber high late n == label do
      throw (IO.userError s!"Ordinal round trip failed at age {age}, rule flag {high}")
    for offset in [:8] do
      let actual := compiled.decode label blankFuture offset
      let expected := History.decode high age code blankFuture offset
      unless actual == expected do
        throw (IO.userError s!"Catalog entry failed at age {age}, rule flag {high}, offset {offset}")
      queries := queries+1
  unless labels.eraseDups.length == minimumCount high age do
    throw (IO.userError s!"An ordinal was unreachable at age {age}, rule flag {high}")
  for n in List.finRange (minimumCount high age) do
    unless number high late (fromNumber high late n) == n do
      throw (IO.userError s!"Ordinal inverse failed at age {age}, rule flag {high}")
  return queries

private def checkStream : IO Nat := do
  let mut queries := 0
  for age in [28,29,30,31,32,37,42,55] do
    let pasts : List (Int → Bool) :=
      [canonical (2*age+5),canonical 8,canonical 3,fun x => x%11 != 4] ++
      (List.range 7).map fun i => fun x =>
        liveInterval (Int.ofNat i-2*(age : Int)) (-8) x || canonical i x
    let futures : List (Int → Bool) := [blankFuture,fun _ => true,fun x => x%11 != 8]
    for high in [false,true] do
      let compiled := Compiled.prepare high (phaseOf age)
      for past in pasts do
        let encoded := compiled.encode past
        for future in futures do
          let mut stream := FrontFifth.Stream.ofSignal past age 0
          for offset in [:2*age+3] do
            stream := stream.push (future offset)
            if offset ≤ 8 || offset ≥ 2*age-1 then
              unless compiled.decode encoded future offset == FrontFifth.Stream.observe stream high do
                throw (IO.userError s!"Full stream disagreed at age {age}, rule flag {high}, offset {offset}")
              queries := queries+1
  return queries

private def checkLarge : IO Unit := do
  let age : Nat := 4*10^100+27
  let endpoint : Code age := .inr ⟨0,some (8,⟨0,by decide⟩)⟩
  unless endpoint.representative age (8-2*(age : Int)) do
    throw (IO.userError "The physical representative lost its left endpoint")
  let life ← IO.mkRef (Compiled.prepare false (phaseOf age))
  let highLife ← IO.mkRef (Compiled.prepare true (phaseOf age))
  let lifeCode := (← life.get).compress endpoint
  let highCode := (← highLife.get).compress endpoint
  let outputs ← IO.mkRef ([] : List Bool)
  let start ← IO.monoNanosNow
  outputs.set [((← life.get).decode lifeCode blankFuture 0).2,
    ((← highLife.get).decode highCode blankFuture 0).2]
  let done ← IO.monoNanosNow
  unless (← outputs.get) == [true,false] do
    throw (IO.userError "Wrong fifth-line bits from the prepared large-age catalog")
  IO.println s!"Two prepared catalog reads at age 4*10^100+27 took {(done-start)/1000} μs."

def runCatalogTests : IO Unit := do
  let mut queries := 0
  for phase in List.finRange 4 do
    let age := baseAge phase
    have late : 28 ≤ age := by simp [age,baseAge]
    for high in [false,true] do
      queries := queries+(← checkCatalog age late high)
  IO.println s!"Compared {queries} catalog reads with the endpoint decoder and reached every ordinal."
  let streamQueries ← checkStream
  IO.println s!"Compared {streamQueries} reads with full stream replay."
  checkLarge

end CVLab.FrontFifth.History

def main : IO Unit := CVLab.FrontFifth.History.runCatalogTests
