import CVLab.FrontSixthActionRank
import CVLab.FrontActionCapacity

open CVLab CVLab.FrontFifth.History
open CVLab.FrontFifth.History.Segment (bitBlocks)
open CVLab.FrontFifth.History.BoundaryActions (novel)

private def checkTails (ordinal : OrdinalAdvance s t) : IO Nat := do
  let prefixLengths := [0,1,6,2*t-22,2*t-16,2*t-1]
  let mut checked := 0
  for leading in prefixLengths do
    for digit in List.finRange 128 do
      if digit.val ≠ 0 then
        let bits := MixedTail.unrank digit
        let profile := ShortTail.profile bits (MixedTail.unrank_length digit)
        let raw := OrdinalAction.compile ordinal (.mixed leading (bitBlocks bits))
        let canonical := OrdinalAction.compile ordinal (.mixed leading (bitBlocks profile.bits))
        unless decide (raw = canonical) do
          throw (IO.userError s!"Tail reduction disagreed at age {t}, prefix {leading}, digit {digit.val}.")
        checked := checked+1
  return checked

/-- Small-age reference. Enumerate every interior placement, then compare
    their behavior on the entire history domain for each possible overlap. -/
private def reference (ordinal : OrdinalAdvance s t) : List (OrdinalAction.Key s t) := Id.run do
  let mut interior : Array (List (InteriorMixed.Key (OrdinalCode s t))) := Array.replicate (2*t-5) []
  for profile in ShortTail.profiles do
    let template := InteriorMixed.prepare ordinal (bitBlocks profile.bits)
    for leading in List.finRange (2*t-29) do
      let atPrefix : InteriorMixed.Leading t := ⟨leading.val+7,by omega,by have := leading.isLt; omega⟩
      let key := template.atLeading atPrefix
      if let some position := key.lastChange then
        interior := interior.modify position (key :: ·)
  let histories : List (OrdinalCode s t) :=
    (List.finRange (2*t-6)).map Sum.inl ++ (List.finRange s).map Sum.inr
  let boundary := (List.range 7) ++ ((List.range 22).map (2*t-22+·))
  let mut unique := []
  for leading in boundary do
    for shape in ShortTail.profiles do
      let key := OrdinalAction.compile ordinal (.mixed leading (bitBlocks shape.bits))
      let value := key.run (.inl ⟨0,by have := ordinal.late; omega⟩)
      let moving := histories.any (fun code => decide (key.run code ≠ value))
      let overlaps := match key.long.sparseLast with
        | none => false
        | some position => (interior[position]?.getD []).any (fun other =>
          histories.all (fun code => decide (key.run code = other.run code)))
      if moving && !overlaps && !(unique.any (fun other => decide (key = other))) then
        unique := key :: unique
  return unique.reverse

private def checkBoundary (ordinal : OrdinalAdvance s t) : IO Nat := do
  let result := novel ordinal
  let expected := reference ordinal
  unless decide (result = expected) do
    throw (IO.userError s!"Boundary catalog disagreed with exhaustive reference at age {t}.")
  return result.length

private def checkFinite (high : Bool) (t : Nat) (late : 60 ≤ t) : IO Nat := do
  let p5 ← IO.mkRef (BlockProgram.prepare (t := t) (Compiled.prepare high (phaseOf t)))
  let p6 ← IO.mkRef (FrontSixth.History.BlockProgram.prepare (t := t)
    (FrontSixth.History.Compiled.prepare high (phaseOf t)))
  let five := fiveOrdinal (← p5.get) (by omega)
  let six := (← p6.get).ordinal late
  let checked5 ← checkTails five
  let checked6 ← checkTails six
  let count5 ← checkBoundary five
  let count6 ← checkBoundary six
  IO.println s!"Age {t}, HighLife {high}, extra five-line keys {count5}, extra six-line keys {count6}."
  (← IO.getStdout).flush
  return checked5+checked6

private def checkLarge (high : Bool) : IO Unit := do
  let t := 4*10^100+63
  have late : 60 ≤ t := by dsimp [t]; omega
  let prepared ← IO.mkRef (FrontSixth.History.BlockProgram.prepare (t := t)
    (FrontSixth.History.Compiled.prepare high (phaseOf t)))
  let p ← prepared.get
  let before ← IO.monoMsNow
  let catalog ← IO.mkRef (novel (p.ordinal late))
  let keys ← catalog.get
  let size := keys.length
  let elapsed := (← IO.monoMsNow)-before
  if size = 0 || size > 812 then
    throw (IO.userError "Expected a nonempty bounded catalog at a large age.")
  let total := FrontSixth.History.ActionRank.count p late
  if positive : 0 < total then
    let last : Fin total := ⟨total-1,by omega⟩
    let key := FrontSixth.History.ActionRank.keyAt p late last
    unless decide (some key = keys.getLast?) do
      throw (IO.userError "Final action rank disagreed with the final boundary key.")
  else
    throw (IO.userError "Expected a nonempty complete action catalog.")
  IO.println s!"{Nat.log2 t+1}-bit age, HighLife {high}, {size} extra six-line keys in {elapsed} ms, {Nat.log2 total+1}-bit total."
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  if args.isEmpty || args.contains "large" then
    for high in [false,true] do
      checkLarge high
  let mut checked := 0
  for t in [60,61,62,63] do
    if args.isEmpty || args.contains (toString t) then
      if late : 60 ≤ t then
        for high in [false,true] do
          checked := checked+(← checkFinite high t late)
  if 0 < checked then
    IO.println s!"Compared {checked} original and canonical short-tail action keys."
