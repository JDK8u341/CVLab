import CVLab.FrontFifthHistory

open CVLab CVLab.PeriodicColumns

namespace CVLab.FrontFifth

private def spikeSeed (k count offset : Nat) : Int → Bool :=
  let t : Nat := 4*k+27
  let center := (offset : Int)-t
  let half := 4*(k : Int)+19
  fun z => liveInterval (center-half) (center+half) z || History.canonical count z

private def checkFamily : IO Unit := do
  for k in [:4] do
    let age := 4*k+27
    let states := (List.range (2*age+1)).map History.canonical
    let extra := (List.range 7).flatMap fun count => (List.range (7-count)).map (spikeSeed k count)
    let codes := (states++extra).map fun past => (History.rank age (by omega) (History.encode age past)).val
    unless codes.length == 2*age+29 && codes.eraseDups.length == codes.length do
      throw (IO.userError s!"History code collision in the endpoint family at age {age}")
    for count in [:7] do
      for j in [:7-count] do
        let code := History.encode age (spikeSeed k count j)
        for i in [:7-count] do
          let answer := History.decode false age code History.blankFuture i
          unless answer.2 == (i == j) do
            throw (IO.userError s!"Wrong isolated fifth-line spike at age {age}, suffix {count}, offset {i}")
  IO.println "Four terminal ages realized all 28 additional historical states and their single-offset spikes."

private def checkQueries : IO Unit := do
  let mut count := 0
  let mut direct := 0
  for age in ([12,13,14,15,19,23,27,31,34,43] : List Nat) do
    let periodic := fun z : Int => (z%31).toNat != 5 && (z%31).toNat != 6
    let noisy := fun z : Int => ((z%31+z%47)%127).toNat.testBit 3
    let seed := fun s : Int => fun z =>
      liveInterval (-2*(age : Int)+s) (s-8) z || History.canonical (s.toNat%9) z
    let seeds := [periodic,noisy,History.canonical (2*age+5),History.canonical 0] ++
      (List.range 15).map (fun i => seed (Int.ofNat i))
    let futures := [History.blankFuture,fun _ => true,fun z => z%11 != 8,fun z => z%7 == 6]
    for past in seeds do
      let code := History.encode age past
      let init := FrontFifth.Stream.ofSignal past age 0
      for future in futures do
        let row := FrontPair.join past future
        let mut stream := init
        for i in [:2*age+5] do
          stream := stream.push (future i)
          if i ≤ 10 || i+2 ≥ 2*age then
            for high in [false,true] do
              let actual := History.decode high age code future i
              let expected := FrontFifth.Stream.observe stream high
              unless actual == expected do
                throw (IO.userError s!"History code disagreed with the full stream at age {age}, offset {i}")
              count := count+1
              if age ≤ 15 && i = 0 then
                let cone := fifthCone (planarRule high) row age (-(age : Int))
                unless actual == FrontFifth.readColumn cone do
                  throw (IO.userError "History code disagreed with direct cone evolution")
                direct := direct+1
  IO.println s!"Checked {count} history queries against the full stream, including {direct} direct cone reads."

private def knownPast (k : Nat) : History.Code (4*k+27) :=
  let t := 4*k+27
  let left : Int := -2*(t : Int)+8
  let past := liveInterval left (-8)
  History.encodePrepared t (past := past) 0 (fun _ =>
    let clipped := History.olderView t past
    have present (z : Int) (lo : left ≤ z) (hi : z ≤ -8) : clipped z = true := by
      unfold clipped History.olderView FrontStream.clipped FrontPair.join
      rw [if_pos (by dsimp [t,left] at *; omega),if_pos (by omega : z < 0)]
      exact decide_eq_true ⟨lo,hi⟩
    have before : clipped (left-1) = false := by
      unfold clipped History.olderView FrontStream.clipped FrontPair.join
      split
      · rw [if_pos (by dsimp [left,t]; omega)]
        exact decide_eq_false (by omega)
      · rfl
    have after : clipped (-7) = false := by
      unfold clipped History.olderView FrontStream.clipped FrontPair.join
      split
      · rw [if_pos (by decide : (-7 : Int) < 0)]
        exact decide_eq_false (by omega)
      · rfl
    .live ⟨left,-8,present,before,after⟩ ⟨by dsimp [left,t]; omega,Int.le_refl (-8)⟩)

private def checkLarge : IO Unit := do
  let k : Nat := 10^100
  let warm := knownPast k
  let observed ← IO.mkRef ([] : List Bool)
  let start ← IO.monoNanosNow
  observed.set [(History.decode false (4*k+27) warm History.blankFuture 0).2,
    (History.decode true (4*k+27) warm History.blankFuture 0).2]
  let done ← IO.monoNanosNow
  unless (← observed.get) == [true,false] do
    throw (IO.userError "The prepared endpoint code lost the large terminal read")
  IO.println s!"Prepared endpoints at age 4*10^100+27 returned the two fifth-line bits in {(done-start)/1000} μs."

private def checkCycles : IO Unit := do
  let samples : List (History.EarlyRun (0 : Fin 7)) :=
    [none,some (0,⟨0,by decide⟩),some (3,⟨4,by decide⟩),some (8,⟨0,by decide⟩),some (14,⟨6,by decide⟩)]
  for t in [28,29,30,31] do
    for high in [false,true] do
      for sample in samples do
        unless History.EarlyRun.signature sample high t ==
            History.EarlyRun.signature sample high (t+4*10^100) do
          throw (IO.userError s!"Phase stability disagreed at age {t}, rule flag {high}")
  IO.println "Compared 40 short-suffix signatures across the four phases after 4*10^100 extra generations."

def runHistoryTests : IO Unit := do
  checkFamily
  checkQueries
  checkLarge
  checkCycles

end CVLab.FrontFifth

def main : IO Unit := CVLab.FrontFifth.runHistoryTests
