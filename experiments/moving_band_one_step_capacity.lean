import CVLab.MovingBandContextCapacity

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand.OneStepSeam

private def makeRow (width number : Nat) : Option (LegalRow width) :=
  let row : Nat → Bool := fun x => decide (x ≤ width) && number.testBit x
  let positions := List.range (width+1)
  if valid : positions.all (fun x => decide (tripleReading row x ≤ 2)) then
    some ⟨row,by
      have dark (x : Nat) (outside : width < x) : row x = false := by
        simp [row,show ¬ x ≤ width by omega]
      unfold Admissible
      rw [windowCount_untrimmed width row dark]
      intro x
      by_cases inside : x < width+1
      · exact of_decide_eq_true (List.all_eq_true.mp valid x (List.mem_range.mpr inside))
      · simp [tripleReading,tripleCount,bit,dark x (by omega),dark (x+1) (by omega),dark (x+2) (by omega)]⟩
  else none

private def checkWidth (width : Nat) (samples : List Nat) : IO Unit := do
  let rows := samples.filterMap (makeRow width)
  let mut serials := []
  for a in rows do
    let code := contextCode width a.val
    let serial := rank width a
    let restored := unrankMasks width serial
    unless restored == code do
      throw (IO.userError "Rank read changes the canonical code")
    serials := serial.val :: serials
    for b in rows.take 6 do
      unless contextAccept restored b.val == contextAccept code b.val do
        throw (IO.userError "Rank read changes the probe result")
  if width ≤ 7 && serials.eraseDups.length != classCount width then
    throw (IO.userError "Small-width ranks do not cover every code")
  if let some first := rows.head? then
    let serial := rank width first
    unless rankRead width serial first.val == contextAccept (contextCode width first.val) first.val do
      throw (IO.userError "Direct rank read changes the probe result")
  IO.println s!"{width+1} columns, {classCount width} classes, {rows.length} ranks checked"

def main : IO Unit := do
  for width in List.range' 1 7 do
    checkWidth width (List.range (2^(width+1)))
  checkWidth 31 [0,1,2,6,37,49,50,0xAAAAAAAA,0x55555555,0xDB6DB6DB,0xB6DB6DB6,0x6DB6DB6D]
