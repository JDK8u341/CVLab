import CVLab.FrontBoundaryRecover
import CVLab.FrontSixthAgeTransfer

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.AgeTransfer
open CVLab.FrontFifth.History (phaseOf advancePast)

private def checkWidth {p : BlockProgram high 60} {q : BlockProgram high 64}
    {r : BlockProgram other 61} (before : Directory p (by decide))
    (after : Directory q (by decide)) (middle : Directory r (by decide)) (width : Nat) : IO Nat := do
  let mut ranks : List Nat := []
  for i in List.finRange (Budget 60 64 width) do
    let word := testWord width i
    let tag := save 60 64 width word
    let n := 120+i.val
    let split : Input := [⟨false,width-n⟩,⟨true,19⟩,⟨false,0⟩,⟨true,n-19⟩]
    let index := restore q (by decide) 60 64 width tag
    let between := restore r (by decide) 60 64 width tag
    unless FrontStream.span word == width && tag.val == i.val && tag == save 60 64 width split &&
        (before.encode word).val == (label p (by decide) 120).val &&
        index.val == (after.encode split).val && between.val == (middle.encode word).val &&
        !(ranks.contains index.val) do
      throw (IO.userError s!"Age transfer failed at width {width}, tag {i.val}.")
    ranks := index.val :: ranks
    let past := probePast q
    let row := FrontPair.join (advancePast past word) (fun _ => true)
    let threshold := 128-n
    for offset in (if threshold == 0 then [0] else [threshold-1,threshold]) do
      let actual := after.decode index past (fun _ => true) offset
      let cone := PeriodicColumns.sixthCone (PeriodicColumns.planarRule high) row 64 ((offset : Int)-64)
      unless actual == (FrontFifth.readColumn cone.outer,cone.sixth) &&
          actual.1.1.1.1.1 == decide (threshold ≤ offset) do
        throw (IO.userError s!"Physical threshold failed at width {width}, tag {i.val}, offset {offset}.")
  unless ranks.length == min width 128-120+1 do
    throw (IO.userError "Incorrect number of later actions.")
  return ranks.length

private def checkLong {p : BlockProgram high 60} {q : BlockProgram high u} {late : 60 ≤ u}
    (before : Directory p (by decide)) (after : Directory q late) : IO Unit := do
  let width := 2*u+9
  let limit := Budget 60 u width
  for n in [0,1,limit/2,limit-2,limit-1] do
    if fits : n < limit then
      let i : Fin (Budget 60 u width) := ⟨n,fits⟩
      let word := testWord width i
      let tag := save 60 u width word
      let index := restore q late 60 u width tag
      let answer := (after.get index).run (q.catalog.compress (.inr ⟨0,none⟩))
      unless tag.val == n && (before.encode word).val == (label p (by decide) 120).val &&
          (after.encode word).val == index.val && ((q.witness answer).suffix (by omega)).val == 120+n do
        throw (IO.userError "A large age lost the extra suffix information.")
    else
      throw (IO.userError "Expected at least two later labels.")
  IO.println s!"Tested five tags in a {Nat.log2 (limit-1)+1}-bit alphabet at a {Nat.log2 u+1}-bit age."

/-- Include both genuinely live concatenations and a live suffix longer
    than the horizon on a word that also contains a dead block. -/
private def checkComposition {q : BlockProgram high 204} (target : Directory q (by decide)) : IO Unit := do
  for invalid in [[],[⟨true,119⟩],[⟨true,141⟩,⟨false,1⟩,⟨true,4⟩]] do
    unless (Saved.check? 60 204 invalid).isNone do
      throw (IO.userError "Accepted a word outside the saturated class.")
  let inputs : List Input := [[⟨true,120⟩],[⟨true,137⟩],[⟨false,8⟩,⟨true,122⟩],
    [⟨true,4⟩,⟨false,1⟩,⟨true,121⟩],[⟨false,3⟩,⟨true,500⟩]]
  let mut pairs := 0
  for left in inputs do
    let some a := Saved.check? 60 204 left | throw (IO.userError "Unexpected left rejection.")
    for right in inputs do
      let some b := Saved.check? 60 204 right | throw (IO.userError "Unexpected right rejection.")
      let joint := a.append b
      let some both := Saved.check? 60 204 (left++right) | throw (IO.userError "Rejected a concatenation.")
      let restored := joint.atAge q (by decide)
      let composed := target.compose (a.atAge q (by decide)) (b.atAge q (by decide))
      unless joint.width == both.width && joint.tag.val == both.tag.val &&
          (target.encode (left++right)).val == restored.val && composed.val == restored.val do
        throw (IO.userError "Saved concatenation disagreed with the restored action.")
      pairs := pairs+1
  IO.println s!"Checked {pairs} pairs at age 204 and three out-of-class rejections."

def main : IO Unit := do
  for high in [false,true] do
    let shared ← IO.mkRef (BoundaryPhase.Table.prepare high 0)
    let table ← shared.get
    let p := BlockProgram.prepare (t := 60) (Compiled.prepare high (phaseOf 60))
    let q := BlockProgram.prepare (t := 64) (Compiled.prepare high (phaseOf 64))
    let r := BlockProgram.prepare (t := 61) (Compiled.prepare (!high) (phaseOf 61))
    let before ← IO.mkRef (table.atAge p (by decide) (by decide))
    let after ← IO.mkRef (table.atAge q (by decide) (by decide))
    let middle ← IO.mkRef ((BoundaryPhase.Table.prepare (!high) 1).atAge r (by decide) (by decide))
    let mut counts := []
    for width in [120,121,125,128,141] do
      let total ← checkWidth (← before.get) (← after.get) (← middle.get) width
      counts := total :: counts
    unless counts.reverse == [1,2,6,9,9] do throw (IO.userError "Unexpected capacities.")
    IO.println s!"HighLife {high}, age 60 to 64 with cross-rule reads at 61, class sizes {counts.reverse}."
    let lastSmall := BlockProgram.prepare (t := 204) (Compiled.prepare high (phaseOf 204))
    checkComposition (table.atAge lastSmall (by decide) (by decide))
    let u := 4*10^100+60
    let huge := BlockProgram.prepare (t := u) (Compiled.prepare high (phaseOf u))
    let last ← IO.mkRef (table.atAge huge (by decide) (by decide))
    checkLong (← before.get) (← last.get)
