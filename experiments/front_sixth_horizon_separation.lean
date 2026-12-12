import CVLab.FrontSixthHorizonSeparation
import CVLab.FrontBoundaryRecover

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon
open CVLab.FrontFifth.History (phaseOf blankFuture advancePast)

/-- Enumerate only the lower-bound witnesses. No action directory or
    history table is needed to store a field or to pack its bits. -/
private def checkPulses : IO Unit := do
  let total := budget 62 638
  let narrow := Band.size 62 574 638
  let groups := (638-62-5)/4
  unless total == 8184 && narrow == 1153 && Band.size 62 638 638 == narrow &&
      2^12 < 29*groups && total ≤ 2^13 && 2^10 < narrow && narrow ≤ 2^11 do
    throw (IO.userError "Unexpected bit budgets.")
  let start ← IO.monoNanosNow
  let mut seen := Array.replicate total false
  let mut checked := 0
  for b in [:groups] do
    for i in List.finRange 29 do
      let input := Pulse.word 62 638 b i
      let tag := store 62 638 input
      let packed : BitVec 13 := pack (by decide) tag
      unless FrontStream.span input == 1292 && (unpackBits 62 638 packed).val == tag.val &&
          !seen[tag.val]! do
        throw (IO.userError s!"Duplicate tag, wrong width or failed round trip at batch {b}, index {i}.")
      seen := seen.set! tag.val true
      checked := checked+1
  let finish ← IO.monoNanosNow
  unless groups == 142 && checked == 4118 do
    throw (IO.userError "Missing pulse samples.")
  IO.println s!"Full interval {total} symbols (13 bits), late band {narrow} symbols (11 bits). Checked {groups} batches and {checked} distinct full tags with 13-bit round trips in {(finish-start)/1000} μs, without directories."

/-- The first two words have identical old ranks, widths and late-band
    tags. At Life age 70, offset one, they disagree on the sixth line. -/
private def pulses : List Input :=
  [Pulse.word 62 638 0 0,Pulse.word 62 638 0 3,
   Pulse.word 62 638 125 18,Pulse.word 62 638 141 0,Pulse.word 62 638 141 28]

private def resetCases : List Input :=
  [1131,1132,1133,1274,1275,1276].map fun m =>
    [⟨false,1292-m-2⟩,⟨true,m⟩,⟨false,2⟩]

private def longCases : List Input :=
  [124,125,1147,1148,1149,1275,1276,1277].map fun n =>
    [⟨false,1292-n⟩,⟨true,n⟩]

private structure Saved (p : BlockProgram true 62) where
  input : Input
  old : Fin (count p (by decide))
  full : Fin (budget 62 638)
  band : Fin (Band.size 62 574 638)

private def prepare {p : BlockProgram true 62} (before : Directory p (by decide)) :
    IO (List (Saved p)) := do
  let words := pulses ++ resetCases ++ longCases
  let commonPulse := before.encode (pulses.headD [])
  let commonRun := before.encode (longCases.headD [])
  let mut saved := []
  for (input,i) in words.zipIdx do
    let old := before.encode input
    let full := store 62 638 input
    let band := Band.store 62 574 638 input
    unless FrontStream.span input == 1292 do
      throw (IO.userError "Mismatched sample widths.")
    if i < pulses.length && old.val != commonPulse.val then
      throw (IO.userError "Pulse samples have different old ranks.")
    if i ≥ pulses.length + resetCases.length then
      unless old.val == commonRun.val && band.val == min 1152 (finalLive input-124) do
        throw (IO.userError "Saturated run endpoints disagree with the interval formula.")
    let bits : BitVec 11 := BitVec.ofFin (Fin.castLE (by decide) band)
    unless bits.toNat == band.val do throw (IO.userError "Band packing failed.")
    saved := (⟨input,old,full,band⟩ : Saved p) :: saved
  return saved.reverse

private def earlyDifference {p : BlockProgram true 62} {q : BlockProgram false 70}
    (before : Directory p (by decide)) (after : Directory q (by decide))
    (saved : List (Saved p)) : IO Unit := do
  let a :: b :: _ := saved | throw (IO.userError "Missing pulse pair.")
  unless a.old.val == b.old.val && a.full.val != b.full.val && a.band.val == b.band.val do
    throw (IO.userError "The first two inputs should merge only in the late band.")
  for (item,i) in [(a,(0 : Fin 29)),(b,3)] do
    let rank := recover before after 638 item.old 1292 item.full
    let response := after.decode rank blankFuture blankFuture 1
    let row := FrontPair.join (advancePast blankFuture item.input) blankFuture
    let cone := PeriodicColumns.sixthCone (PeriodicColumns.planarRule false) row 70 (-69)
    unless rank.val == (after.encode item.input).val &&
        response == (FrontFifth.readColumn cone.outer,cone.sixth) &&
        response.2 == (Pulse.patternAt i).testBit 7 && response.2 == (i.val == 3) do
      throw (IO.userError s!"Missing early sixth-line separation for pulse {i.val}.")
  IO.println s!"Common old rank {a.old.val}, distinct full tags {a.full.val} and {b.full.val}, common band tag {a.band.val}. Life at age 70 gave sixth-line values 0 and 1 at offset 1 in two direct cones."

private def checkBand {p : BlockProgram true 62} {q : BlockProgram high v} {late : 60 ≤ v}
    (before : Directory p (by decide)) (after : Directory q late)
    (saved : List (Saved p)) : IO Unit := do
  let codes : List (CompactCode high v) :=
    [q.catalog.compress (.inr ⟨0,none⟩),.inl ⟨0,by omega⟩,.inl ⟨2*v-7,by omega⟩]
  let mut first := 0
  for (item,i) in saved.zipIdx do
    let full := recover before after 638 item.old 1292 item.full
    let band := Band.recover before after 574 638 item.old 1292 item.band
    unless full.val == band.val && band.val == (after.encode item.input).val do
      throw (IO.userError s!"Rank mismatch at age {v}, HighLife {high}, input {i}.")
    if i == 0 then first := band.val
    if i == 1 && band.val != first then throw (IO.userError "Late pulse pair split.")
    let key := after.get band
    for code in codes do
      unless key.run code == q.advance late code item.input do
        throw (IO.userError s!"Block mismatch at age {v}, HighLife {high}, input {i}.")
  IO.println s!"HighLife {high}, age {v}, {saved.length} band/full/raw rank comparisons, {saved.length*codes.length} block probes."

private def checkRule {p : BlockProgram true 62} (before : Directory p (by decide))
    (table : BoundaryPhase.Table high 2) (saved : List (Saved p)) : IO Unit := do
  for v in [574,606,638] do
    if late : 60 ≤ v then
      if same : phaseOf v = 2 then
        let q := BlockProgram.prepare (t := v) (Compiled.prepare high (phaseOf v))
        let target ← IO.mkRef (table.atAge q late same)
        checkBand before (← target.get) saved
      else throw (IO.userError "Unexpected phase.")
    else throw (IO.userError "Unexpected target age.")

def main : IO Unit := do
  checkPulses
  let highlife ← IO.mkRef (BoundaryPhase.Table.prepare true 2)
  let life ← IO.mkRef (BoundaryPhase.Table.prepare false 2)
  let p := BlockProgram.prepare (t := 62) (Compiled.prepare true (phaseOf 62))
  let q := BlockProgram.prepare (t := 70) (Compiled.prepare false (phaseOf 70))
  let before ← IO.mkRef ((← highlife.get).atAge p (by decide) (by decide))
  let early ← IO.mkRef ((← life.get).atAge q (by decide) (by decide))
  let prepared ← prepare (← before.get)
  earlyDifference (← before.get) (← early.get) prepared
  checkRule (← before.get) (← highlife.get) prepared
  checkRule (← before.get) (← life.get) prepared
