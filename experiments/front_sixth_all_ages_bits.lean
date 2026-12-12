import CVLab.FrontSixthAllAgesBits

open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

/-- Check the entire explicit lower-bound family at the first width
    in the interval for n = 9. No history directory is compiled. -/
def main : IO Unit := do
  let width := 8704
  let groups := (width-120)/8
  let count := 115*groups+(width-6)
  let capacity := 29*width+1
  unless groups == 1073 && count == 132093 && 2^17 < count && capacity ≤ 2^18 do
    throw (IO.userError "Incorrect fixed-width capacities.")
  let start ← IO.monoNanosNow
  let mut seen := Array.replicate capacity false
  for n in [:count] do
    let input := Family.input width groups n
    let item := encode input
    let bits := pack 18 item
    let some again := parse width bits | throw (IO.userError "Invalid packed description.")
    unless item.width == width && again.code.val == item.code.val && again.width == item.width &&
        again.replay.length ≤ 9 && !seen[bits.toNat]! do
      throw (IO.userError s!"Payload collision or incorrect parsing at {n}.")
    seen := seen.set! bits.toNat true
  let elapsed := (← IO.monoNanosNow)-start
  unless (parse width (BitVec.ofNat 18 capacity)).isNone do
    throw (IO.userError "Out-of-range payload accepted.")
  IO.println s!"At width {width}, {groups} batches and {width-6} terminal lengths. Verified {count} distinct 18-bit round trips in {elapsed/1000000} ms. Upper alphabet size {capacity}."
