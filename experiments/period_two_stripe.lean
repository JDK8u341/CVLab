import CVLab.PeriodTwoStripeProgram
import CVLab.PeriodTwoOscillator

open CVLab CVLab.PeriodicColumns
open CVLab.PeriodicColumns.HighLifeStripeOscillator (Program)

private def left (lane : Fin 2) : StripeTripletInterval := ⟨lane,-3,-2,by decide⟩
private def middle (lane : Fin 2) : StripeTripletInterval := ⟨lane,-1,1,by decide⟩
private def right (lane : Fin 2) : StripeTripletInterval := ⟨lane,2,3,by decide⟩

private def checkTriplets : Bool :=
  (List.finRange 2).all fun lane =>
    let a := left lane
    let b := middle lane
    let c := right lane
    let joined := (a.join b rfl rfl).join c rfl rfl
    let input (p : Point) : Bool := a.seed p || b.seed p || c.seed p
    [false,true].all fun high =>
      (List.range 10).all fun time =>
        let initial : StripeTripletProgram := ⟨joined,high,0⟩
        let future := (initial.advance (time/2)).advance (time-time/2)
        let origin : Point := (-4,-22)
        let result := future.window origin 9 45
        let reference := runBand (encoding high) 45 time
          (crop (origin.2-(time : Int)) (expandedHeight 45 time) (sample (p := 1) input))
        (List.finRange 45).all fun y => (List.finRange 9).all fun x =>
          result[y][x] == reference[y][residue 1 (origin.1+x.val)]

private def checkLifeErosion : Bool :=
  (List.range 64).all fun mask =>
    let line (y : Int) := (-3 ≤ y && y < 3) && mask.testBit (y+3).toNat
    let input := stripePlane 1 line
    (List.range 5).all fun t =>
      let reference := runBand (encoding false) 12 t
        (crop (-6-(t : Int)) (expandedHeight 12 t) (sample (p := 1) input))
      (List.finRange 12).all fun i =>
        let y := -6+(i.val : Int)
        let expected := (List.range (2*t+1)).all fun j => line (y-(t : Int)+j)
        reference[i][0] == false && reference[i][1] == expected

private def checkOscillator : Bool :=
  (List.range 64).all fun mask =>
    let labels (j : Int) : Bool := (-3 ≤ j && j < 3) && mask.testBit (j+3).toNat
    let osc := HighLifeStripeOscillator.plane false labels
    (List.range 5).all fun t =>
      let next := HighLifeStripeOscillator.plane (t%2 == 1) labels
      let reference := runBand (encoding true) 25 t
        (crop (-13-(t : Int)) (expandedHeight 25 t) (sample (p := 1) osc))
      (List.finRange 25).all fun y => [-3,0,1].all fun x =>
        next (x,-13+(y.val : Int)) == reference[y][residue 1 x]

set_option exponentiation.threshold 1024 in
private def checkLarge : Bool :=
  let n : Nat := 2^400
  let lo : Int := -(2^350 : Nat)
  let hi : Int := (2^360 : Nat)
  let interval : StripeTripletInterval := ⟨1,lo,hi,by decide +revert⟩
  let lifeSeed : StripeTripletProgram := ⟨interval,false,0⟩
  let highSeed : StripeTripletProgram := ⟨interval,true,0⟩
  let y : Int := 4*(hi+(n : Int))-((2*n : Nat) : Int)
  let future := (highSeed.advance n).advance (n+1)
  let original := Program.empty false
  let (tail,first) := original.toggle lo
  let (bounded,second) := tail.toggle (hi+1)
  let (restored,undo) := bounded.toggle lo
  let late := (bounded.advance n).advance (n+1)
  lifeSeed.decode (-3,4*lo-1) && !(lifeSeed.decode (-4,4*lo-1)) &&
    (lifeSeed.advance 1).decode (-3,4*lo) && !((lifeSeed.advance n).decode (-3,0)) &&
    (highSeed.advance 1).decode (-4,4*lo) &&
    future.decode (-3,y) && future.decode (-4,y) && !(future.decode (-4,y+1)) &&
    !(future.decode (-4,y+4)) &&
    [first,second,undo] == [1,1,1] &&
    !original.label lo && tail.label (hi+1) && !bounded.label (hi+1) && !restored.label lo &&
    late.phase && late.decode (1,4*lo+2) && !late.decode (0,4*lo+2) &&
    late.decode (0,4*lo+3) && !late.decode (1,4*lo+3)

def main : IO Unit := do
  unless checkTriplets do
    throw (IO.userError "joined triplet windows disagreed with period-two replay")
  unless checkLifeErosion do
    throw (IO.userError "interval conjunction disagreed with Life replay")
  unless checkOscillator do
    throw (IO.userError "independent oscillator labels disagreed with period-two replay")
  unless checkLarge do
    throw (IO.userError "large signed endpoints or jump phase disagreed with the formula")
  IO.println "16,200 window cells of nested joins matched period-two replay under Life and HighLife."
  IO.println "7,680 Life stripe cells matched interval conjunctions over 64 vertical signals."
  IO.println "24,000 HighLife oscillator cells matched period-two replay over 64 independently labeled inputs."
  IO.println "Endpoint readers handled signed endpoints and a physical age above 2^401."
