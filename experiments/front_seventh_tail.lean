import CVLab.FrontSeventhTail

open CVLab.FrontSeventh.Tail
open CVLab.FrontStream (span)

/-- Check the actual encoder, including split runs and zero-width blocks.
    Never pass an enormous time to the replay specification: the bounds
    below keep every such call on the closed, zero-offset branch. -/
def main : IO Unit := do
  let mut calls := 0
  for L in [9, 143, 144, 150, 151, 152, 159, 160, 10^100] do
    let all := pad [⟨true,1⟩, ⟨false,0⟩, ⟨true,L-9⟩]
    let gap := pad [⟨true,L-9⟩, ⟨false,1⟩, ⟨true,0⟩]
    unless span all == L && (save L all).val == 0 do
      throw (IO.userError s!"Open label failed at span {L}.")
    unless span gap == L && (save L gap).val == 1 do
      throw (IO.userError s!"Dark label failed at span {L}.")
  for i in [0, 1, 2, 9, 10^6, 10^100] do
    let w := 143 + 8*i
    let L := w + 9
    let word := pad [⟨false,1⟩, ⟨true,w-1⟩, ⟨false,0⟩, ⟨true,1⟩]
    let label := save L word
    unless span word == L && label.val == i + 2 do
      throw (IO.userError s!"Pulse label failed at index {i}.")
    for high in [false,true] do
      for j in [0:7] do
        let t := 75 + 4*i + j
        if 77 ≤ t then
          let lit := if high then 3 ≤ j && j ≤ 5 else j == 1 || j == 3
          unless decode high L label (fun _ => true) (fun _ => true) t 0 == lit do
            throw (IO.userError s!"RLE pulse failed: {high}, {i}, {t}.")
          calls := calls + 1
  IO.println s!"Open/dark labels at 9 spans; {calls} closed reads, up to pulse index 10^100."
