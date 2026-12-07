import CVLab.PeriodTwoSignalOverlap

open CVLab CVLab.PeriodicColumns
open CVLab.PeriodicColumns.HighLifeStripeOscillator

private def directPair (a b : RightSignal) : Bool :=
  let lo := max a.origin b.origin
  let hi := min a.last b.last
  (List.range (hi-lo+1).toNat).all fun i =>
    let y : Int := lo+i
    (a.emit (0,y) == b.emit (0,y)) && (a.emit (1,y) == b.emit (1,y))

private def packetsAt (origin : Int) : List RightSignal :=
  (List.range 4).flatMap fun t =>
    [false,true].flatMap fun bit =>
      [false,true].map fun invert =>
        ⟨origin,t,bit,fun j => Bool.xor invert (j%3 == 1)⟩

private def checkPairs : Bool :=
  let packets := (List.range 8).flatMap fun (i : Nat) => packetsAt ((i : Int)-4)
  packets.all fun a => packets.all fun b => a.checkOverlap b == directPair a b

private def checkJoint : Bool :=
  let labels (j : Int) := j%3 == 1
  let a : RightSignal := ⟨0,4,true,labels⟩
  let b : RightSignal := ⟨4,3,false,fun j => labels (j+1)⟩
  let c : RightSignal := ⟨7,0,true,fun _ => false⟩
  let later := {b with payload := true}
  let conflict := {b with labels := fun j => !(labels (j+1))}
  let next := {c with time := 1}
  let nested := do
    let first ← OverlapSignalSchedule.compile [c]
    let pair ← OverlapSignalSchedule.compile [b,a]
    first.tryMerge pair
  (OverlapSignalSchedule.compile [a,later,c]).isNone &&
  (OverlapSignalSchedule.compile [a,conflict,c]).isNone &&
  (OverlapSignalSchedule.compile [a,b,next]).isNone &&
  (nested.map fun schedule =>
    [a,b,c].all fun packet =>
      let future := evolve highLife packet.time schedule.decode
      packet.observe future == packet.payload && future packet.site == packet.predictCell).getD false

private def checkSharedAgainstGeneral : Bool :=
  let labels (j : Int) := j%3 == 2
  let requests : List SharedSignalRequest :=
    (List.range 4).flatMap fun (i : Nat) =>
      (List.range 4).flatMap fun t => [false,true].map fun b => ⟨(i : Int)-2,t,b⟩
  requests.all fun a => requests.all fun b =>
    a.checkOverlap b == (a.packet (-3) labels).checkOverlap (b.packet (-3) labels)

set_option exponentiation.threshold 1024 in
private def checkHugeShared : Bool :=
  let t : Nat := 2^402
  let labels := (((Program.empty false).toggle (-(t : Int))).1.toggle (t : Int)).1.label
  let a : SharedSignalRequest := ⟨-1,t,true⟩
  let b : SharedSignalRequest := ⟨0,t,false⟩
  let together := do
    let first ← SharedOverlapSchedule.compile 3 labels [b]
    let second ← SharedOverlapSchedule.compile 3 labels [a]
    let merged ← first.tryMerge second
    pure merged.toSchedule
  let conflicting := OverlapSignalSchedule.compileShared 3 labels [a,{b with payload := true}]
  together.isSome && conflicting.isNone &&
    (together.map fun s =>
      let aPacket := a.packet 3 labels
      let bPacket := b.packet 3 labels
      s.decode (0,aPacket.origin) && !(s.decode (0,bPacket.origin)) &&
        aPacket.predictCell && !bPacket.predictCell).getD false

private def checkReceiverOnly : Bool :=
  let a : RightSignal := ⟨0,3,false,fun _ => false⟩
  let b : RightSignal := ⟨1,1,false,fun _ => false⟩
  (OverlapSignalSchedule.compile [a,b]).isNone &&
    a.observe (evolve highLife a.time a.emit) == a.payload &&
    b.observe (evolve highLife b.time a.emit) == b.payload

def main : IO Unit := do
  unless checkPairs do
    throw (IO.userError "pair check disagreed with the explicit overlap")
  unless checkJoint do
    throw (IO.userError "overlap compilation or the assembled receivers disagreed")
  unless checkSharedAgainstGeneral && checkHugeShared do
    throw (IO.userError "shared-label comparison disagreed")
  unless checkReceiverOnly do
    throw (IO.userError "rejected template pair did not meet its receiver-only target")
  IO.println "16,384 pair checks matched explicit overlap scans."
  IO.println "A mixed-residue three-packet assembly preserved all three physical receivers."
  IO.println "1,024 shared-label pair checks matched the generic compiler, with an additional overlap above 2^402."
  IO.println "A rejected pair of templates still met its receiver-only specification in a common plane."
