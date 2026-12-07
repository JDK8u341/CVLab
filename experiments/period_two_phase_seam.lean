import CVLab.PeriodTwoSignalSchedule

open CVLab CVLab.PeriodicColumns
open CVLab.PeriodicColumns.HighLifeStripeOscillator

private def assignment (mask period : Nat) (j : Int) : Bool :=
  mask.testBit (j%period).toNat

private def checkUnaligned : Bool :=
  (List.range 8).all fun phaseMask =>
    (List.range 8).all fun labelMask =>
      let phases := assignment phaseMask 3
      let labels := assignment labelMask 3
      let actual := step highLife (phasedPlane phases labels)
      (List.range 25).all fun y => [-3,0,1].all fun x =>
        let p : Point := (x,(y : Int)-12)
        phaseStep phases labels p == actual p

private def checkFronts : Bool :=
  (List.range 8).all fun mask =>
    let labels := assignment mask 3
    [false,true].all fun send =>
      (List.range 13).all fun n =>
        let input := signal send labels
        let t : Int := n
        let height := 2*n+3
        let result := runBand (encoding true) height n
          (crop (-t-1-t) (expandedHeight height n) (sample (p := 1) input))
        (List.finRange 2).all fun lane =>
          let x : Int := (lane.val : Int)-2
          let ref := residue 1 x
          let right := plane (n%2 == 1) labels
          let left := plane (n%2 == 1) (flipLabels labels)
          result[height-2][ref] == readSignalRight send labels n x &&
            result[1][ref] == readSignalLeft send labels n x &&
            result[height-1][ref] == right (x,t+1) &&
            result[0][ref] == left (x,t+1)

private def checkIgnition : Bool :=
  (List.range 4).all fun mask =>
    let labels := assignment mask 2
    let reverse := step highLife (cut true labels)
    let forward := step highLife (cut false labels)
    [-3,0,1].all fun x =>
      (reverse (x,0) == (labels (-1) == labels 0)) &&
        forward (x,0) &&
        (labels (-1) == labels 0 || step highLife reverse (x,0))

private def checkSchedule : Bool :=
  (List.range 8).all fun mask =>
    let a : RightSignal := ⟨-18,4,mask.testBit 0,assignment (mask+2) 3⟩
    let b : RightSignal := ⟨-9,5,mask.testBit 1,assignment (mask+3) 3⟩
    let c : RightSignal := ⟨2,3,mask.testBit 2,assignment (mask+4) 3⟩
    let touching := {b with origin := a.last}
    (SignalSchedule.compile [a,touching,c]).isNone && (SignalSchedule.compile [b,a,c]).isNone &&
      ((SignalSchedule.compile [a,b,c]).map fun schedule =>
        [a,b,c].all fun packet =>
          let future := evolve highLife packet.time schedule.decode
          packet.observe future == packet.payload && future packet.site == packet.predictCell).getD false

set_option exponentiation.threshold 1024 in
private def checkHuge : Bool :=
  let n : Nat := 2^401
  let lo : Int := -((n/4+1 : Nat) : Int)
  let hi : Int := ((n/4+1 : Nat) : Int)
  let base := Program.empty false
  let block := ((base.toggle lo).1.toggle hi).1
  let labels := block.label
  [false,true].all fun send =>
    (List.range 8).all fun delta =>
      let age := n+delta
      receiveRight send labels age == send && receiveLeft send labels age == send

def main : IO Unit := do
  unless checkUnaligned do
    throw (IO.userError "mixed phases disagreed with the local seam reader")
  unless checkIgnition do
    throw (IO.userError "forward or delayed ignition disagreed with the seam predicate")
  unless checkFronts do
    throw (IO.userError "signal edge or exterior did not match period-two replay")
  unless checkSchedule do
    throw (IO.userError "schedule admission or an independent physical receiver disagreed")
  unless checkHuge do
    throw (IO.userError "large-clock receivers disagreed with the transmitted bit")
  IO.println "4,800 mixed-phase cells matched the local seam reader."
  IO.println "1,664 signal edge and exterior cells matched period-two replay through generation 12."
  IO.println "24 receivers in three-strip schedules matched scalar evolution, and overlapping schedules were rejected."
  IO.println "Both receivers recovered each bit from a persistent endpoint input up to age 2^401+7."
