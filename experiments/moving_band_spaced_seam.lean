import CVLab.MovingBandSpacedRequests

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand.SpacedSeam

#guard count 0 == 1
#guard count 32 == 269542 && minBits 32 == 19
#guard count 62 == 25753389181 && minBits 62 == 35

private def needLive : CVLab.CausalColumnSeam.ExteriorCut.MovingBand 2 :=
  fun y x => y == 1 || (y == -1 && x.val == 0)

private def forcedIncoming (rule : Rule) : List (Option Nat) :=
  [[needLive],[windowTest 2 0],[needLive,windowTest 2 0]].map fun pool =>
    (solveJoint (n := 1) rule pool).map Fin.val

#guard forcedIncoming life == [some 1,some 0,none]
#guard forcedIncoming highLife == [some 1,some 0,none]

private def bits (values : List Bool) : String :=
  String.mk (values.map fun b => if b then '1' else '0')

private def exampleLine (n : Nat) (high below : Bool) (code : Fin (count n)) : IO Unit := do
  let rule := if high then highLife else life
  let cut : Int := if below then -1000000000000 else 1000000000000
  let positions := List.finRange n
  let row := positions.map fun i => decode n code i.val
  let direct := positions.map fun i => compatible rule n below cut code (testAt n below cut i)
  let answers := direct.toArray
  let rebuilt := recover (fun i => answers[i]?.getD false) 0 n
  unless probeReplies n code positions == direct && rebuilt == row &&
      encode n (decode n code) (decode_valid n code) == code do
    throw (IO.userError s!"inconsistent spaced seam for length {n}, rank {code.val}")
  IO.println s!"{bits row}|{bits direct}"

def main : IO Unit := do
  for n in [0,1,2,5,8] do
    for high in [false,true] do
      for below in [false,true] do
        for code in List.finRange (count n) do
          exampleLine n high below code

  for n in [1,2,4] do
    for rule in [life,highLife] do
      for seed in List.range 24 do
        let build (salt : Nat) : CVLab.CausalColumnSeam.ExteriorCut.MovingBand (n+1) :=
          fun y x =>
            let word := (7919*(seed+salt)+4517)*(seed+2)+135661
            if y == -1 then word.testBit x.val && seed % 3 == 0
            else y == 1 && word.testBit (x.val + n+2)
        let opposing := [build 0,build (9 + seed%5)]
        match solveJoint rule opposing with
        | none => IO.println "joint|-"
        | some witness =>
          IO.println s!"joint|{bits ((List.range n).map (decode n witness))}"
