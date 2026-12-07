import CVLab.PeriodTwoReceiverConflict
import CVLab.PeriodTwoSignalOverlap

open CVLab CVLab.PeriodicColumns CVLab.PeriodicColumns.ReceiverPreimage
open CVLab.PeriodicColumns.HighLifeStripeOscillator (RightSignal OverlapSignalSchedule)

private def requested (mask : Nat) : List (List (Reading 0)) :=
  [[⟨0,0,0,mask.testBit 0⟩,⟨0,1,1,mask.testBit 1⟩],
   [⟨0,0,0,mask.testBit 2⟩,⟨0,1,0,mask.testBit 3⟩,⟨0,0,1,mask.testBit 4⟩,⟨0,1,1,mask.testBit 5⟩]]

private def profile (seed : Config) : Nat :=
  let later := step highLife seed
  let bits := #[seed (0,-1),later (1,-1),seed (0,0),seed (1,0),later (0,0),later (1,0)]
  packBits (fun i => bits[i]?.getD false) 0 6

private def directSeed (mask : Nat) : Config := fun p =>
  (-2 ≤ p.2 && p.2 ≤ 1) && mask.testBit (2*(p.2+2).toNat+(p.1%2).toNat)

private def exhaustive : Bool × Nat :=
  let realized := (List.range 256).map fun mask => profile (directSeed mask)
  let agreed := (List.range 64).all fun mask =>
    match compile 0 (-1) (requested mask) with
    | none => !(realized.contains mask)
    | some program => realized.contains mask && program.blocks.size == 4 && profile program.decode == mask
  let signature := packBits (realized.contains ·) 0 64
  (agreed && signature == 0x5fff5f70faf0ffff,(List.range 64).countP (realized.contains ·))

private def checkAgeTwo : Bool :=
  let seed : Config := fun p => (3*p.2 + 2*(p.1%2))%7 < 3
  let later := evolve highLife 2 seed
  let first : List (Reading 1) := [⟨0,1,2,later (1,-2)⟩,⟨1,0,0,seed (0,-1)⟩]
  let second : List (Reading 1) := [⟨0,0,2,later (0,0)⟩,⟨1,1,2,later (1,1)⟩]
  ((compile 1 (-1) [first,second]).map fun program =>
    let found := evolve highLife 2 program.decode
    (found (1,-2) == later (1,-2)) && (program.decode (0,-1) == seed (0,-1)) &&
      (found (0,0) == later (0,0)) && (found (1,1) == later (1,1))).getD false

private def checkReceivers : Bool :=
  let a : RightSignal := ⟨0,1,false,fun _ => false⟩
  let b : RightSignal := ⟨1,1,false,fun _ => false⟩
  let first := Reading.ofSignal 0 a (by decide)
  let second := Reading.ofSignal 0 b (by decide)
  (OverlapSignalSchedule.compile [a,b]).isNone && second.1 == first.1+1 &&
    ((compile 0 first.1 [[first.2],[second.2]]).map fun program =>
      (a.observe (evolve highLife a.time program.decode) == a.payload) &&
        (b.observe (evolve highLife b.time program.decode) == b.payload)).getD false

set_option exponentiation.threshold 1024 in
private def checkSparse : Bool :=
  let gap : Int := (2^400 : Nat)
  let left : Layout 0 := .strip (-gap) [[⟨0,0,0,true⟩]]
  let middle : Layout 0 := .strip 3 [[⟨0,1,1,true⟩]]
  let right : Layout 0 := .strip gap [[⟨0,0,1,false⟩]]
  let combined := Layout.join 0 left (.join 10 middle right)
  (Layout.join 0 left left).compile.isNone &&
    (combined.compile.map fun program =>
      let future := step highLife program.decode
      program.decode (0,-gap) && future (1,3) && !(future (0,gap)) && !(program.decode (0,0))
    ).getD false

def main : IO Unit := do
  let (all,reachable) := exhaustive
  unless all do
    throw (IO.userError "receiver compilation disagreed with the explicit vertical light cone")
  unless checkAgeTwo && checkReceivers do
    throw (IO.userError "a compiled two-generation request or receiver failed physical replay")
  unless checkSparse do
    throw (IO.userError "the sparse shared witness disagreed with physical replay")
  IO.println s!"64 six-reading profiles matched the exhaustive local reference, including {reachable} realizable profiles."
  IO.println "Overlapping age-two and receiver-only requests matched physical replay."
  IO.println "Three witnessed strips compiled across gaps of order 2^400."
