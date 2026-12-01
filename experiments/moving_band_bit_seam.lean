import CVLab.MovingBandBitSeam

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut (MovingBand)
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand

private def donor (width seed : Nat) (above : Bool) : MovingBand width :=
  fun row x => row == (if above then 1 else -1) && x.val % 3 == 0 && seed.testBit (x.val / 3)

private def timePairs (name : String) (a b : Array α) (test : α → α → Bool) : IO Unit := do
  let rounds := 16
  let started ← IO.monoNanosNow
  let mut accepts := 0
  for _ in [:rounds] do
    for lower in a do
      for upper in b do
        if test lower upper then
          accepts := accepts + 1
  let time := (← IO.monoNanosNow) - started
  let expected := rounds * a.size * b.size
  unless accepts = expected do
    throw (IO.userError s!"{name}: accepted {accepts} of {expected}")
  IO.println s!"{name}: {accepts} pairs in {time / 1000} microseconds"

private def compareWidth (width : Nat) (high : Bool) : IO Unit := do
  let rule := if high then highLife else life
  let seeds := Array.range 8
  IO.println s!"{if high then "HighLife" else "Life"}, {width+1} columns"
  let started ← IO.monoNanosNow
  let a := seeds.map fun seed => makeCompactSeamProfile rule (donor width seed false) 0
  let b := seeds.map fun seed => makeCompactSeamProfile rule (donor width seed true) 0
  IO.println s!"compact preparation: {((← IO.monoNanosNow) - started) / 1000} microseconds"
  let started ← IO.monoNanosNow
  let left := a.map (·.packBirthSide false)
  let right := b.map (·.packBirthSide true)
  IO.println s!"extra packing: {((← IO.monoNanosNow) - started) / 1000} microseconds"
  timePairs "scalar checks" a b (fun x y => (x.compareBirth rule y).accepted)
  timePairs "packed blocks" left right (fun x y => x.accept high y)

def main : IO Unit := do
  for width in [16,32] do
    compareWidth width false
    compareWidth width true
