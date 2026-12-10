import CVLab.FrontInteriorMixed
import CVLab.FrontActionCapacity

open CVLab CVLab.FrontFifth.History
open CVLab.FrontFifth.History.InteriorMixed (Leading)
open CVLab.FrontFifth.History.Segment (bitBlocks)

private def tails : List (List FrontStream.Block) :=
  [[],[⟨false,7⟩],[⟨false,4⟩],[⟨true,3⟩,⟨false,2⟩]]

private def checkKeys (ordinal : OrdinalAdvance s t) : IO (Nat × Nat) := do
  let late := ordinal.late
  let low : Leading t := ⟨7,by omega,by omega⟩
  let high : Leading t := ⟨2*t-23,by omega,by omega⟩
  let codes : List (OrdinalCode s t) :=
    (List.finRange (2*t-6)).map Sum.inl ++ (List.finRange s).map Sum.inr
  let mut rows := []
  let mut reads := 0
  for tail in tails do
    let prepared := InteriorMixed.prepare ordinal tail
    for leading in [low,high] do
      let key := prepared.atLeading leading
      let expected := fun code => (SegmentForm.mixed leading.val tail).runWith ordinal.machine code
      let mut reference := []
      for code in codes do
        let answer := expected code
        unless decide (key.run code = answer) do
          throw (IO.userError s!"Incorrect interior key at age {t} and leading length {leading.val}")
        reference := answer :: reference
        reads := reads+1
      rows := (key,reference) :: rows
  let mut pairs := 0
  for ((a,ar),index) in rows.zipIdx do
    for (b,br) in rows.drop index do
      unless decide (a=b) == decide (ar=br) do
        throw (IO.userError s!"Interior key comparison disagreed with all histories at age {t}")
      pairs := pairs+1
  return (reads,pairs)

private def countInterior (high : Bool) (ordinal : OrdinalAdvance s t) : IO Unit := do
  let late := ordinal.late
  let tails := (List.finRange 128).tail.map (fun d => bitBlocks (MixedTail.unrank d))
  let templates := tails.map (InteriorMixed.prepare ordinal)
  let _ : BEq (InteriorMixed.Shape (OrdinalCode s t)) := ⟨fun a b => decide (a=b)⟩
  let shapes := (templates.map InteriorMixed.Prepared.shape).eraseDups
  let mut nonconstantShapes := 0
  let mut nonconstantActions := 0
  let mut multipleOrigins := 0
  for shape in shapes do
    let related := templates.filter (fun p => p.shape == shape)
    let origins := (related.filterMap InteriorMixed.Prepared.lastInWindow).eraseDups
    if let first :: rest := origins then
      let low := rest.foldl min first
      let high := rest.foldl max first
      let width := 2*t-30
      let mut enumerated := 0
      for position in [:2*t-6] do
        if origins.any (fun j => decide (j ≤ position ∧ position ≤ j+width)) then
          enumerated := enumerated+1
      unless enumerated == width+high-low+1 do
        throw (IO.userError s!"Anchor interval for age {t} had an unexpected hole")
      nonconstantShapes := nonconstantShapes+1
      nonconstantActions := nonconstantActions+enumerated
      if !rest.isEmpty then
        multipleOrigins := multipleOrigins+1
        let biggest := max low high
        if h : biggest-low ≤ 15 ∧ biggest-high ≤ 15 then
          let atLow : Leading t := ⟨2*t-23-(biggest-low),by omega,by omega⟩
          let atHigh : Leading t := ⟨2*t-23-(biggest-high),by omega,by omega⟩
          for a in related do
            if a.lastInWindow == some low then
              for b in related do
                if b.lastInWindow == some high then
                  unless decide (a.atLeading atLow = b.atLeading atHigh) do
                    throw (IO.userError "The extremal templates disagreed after alignment")
        else
          throw (IO.userError "A relative anchor fell outside the window")
  IO.println s!"Rule flag {high}, age {t}: {nonconstantShapes} shapes, {nonconstantActions} nonconstant interior actions, {shapes.length-nonconstantShapes} constant short-tail actions and {multipleOrigins} shapes with multiple origins."

private def huge : IO Unit := do
  for high in [false,true] do
    let t := 4*10^100+(if high then 28 else 29)
    have late : 60 ≤ t := by cases high <;> dsimp [t] <;> omega
    let dead := if high then 4 else 5
    let program ← IO.mkRef (FrontSixth.History.BlockProgram.prepare
      (FrontSixth.History.Compiled.prepare high (phaseOf t)))
    let ready ← program.get
    let tail : List FrontStream.Block := [⟨false,dead-1⟩]
    let prepared ← IO.mkRef (InteriorMixed.prepare (ready.ordinal late) tail)
    let startTime ← IO.monoNanosNow
    for lead in [t,t+1,2*t-23] do
      if h : 7 ≤ lead ∧ lead ≤ 2*t-23 then
        let leading : Leading t := ⟨lead,h⟩
        let index : Fin (2*t-6) := ⟨2*t-dead-lead-7,by omega⟩
        let key := (← prepared.get).atLeading leading
        let answer := ready.catalog.decode late (key.run (.inl index)) blankFuture 0
        unless answer == (FrontFifth.blank,true) do
          throw (IO.userError s!"Incorrect sixth-line pulse at interior length {lead}")
      else
        throw (IO.userError "Experimental length fell outside the verified interior")
    let endTime ← IO.monoNanosNow
    IO.println s!"Rule flag {high}: one prepared tail and three actual sixth-line pulse reads in {(endTime-startTime)/1000} μs after preparation."

def main : IO Unit := do
  let mut reads := 0
  let mut comparisons := 0
  for t in [60,61,62,63] do
    if late : 60 ≤ t then
      for high in [false,true] do
        let five := BlockProgram.prepare (Compiled.prepare high (phaseOf t))
        let six := FrontSixth.History.BlockProgram.prepare (FrontSixth.History.Compiled.prepare high (phaseOf t))
        let (r5,c5) ← checkKeys (fiveOrdinal five (by omega))
        let (r6,c6) ← checkKeys (six.ordinal late)
        reads := reads+r5+r6
        comparisons := comparisons+c5+c6
        countInterior high (six.ordinal late)
  IO.println s!"Checked {reads} outputs and {comparisons} comparisons over all history numbers."
  huge
