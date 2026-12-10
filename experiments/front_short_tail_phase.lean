import CVLab.FrontShortTailPhase

open CVLab CVLab.FrontFifth.History
open CVLab.FrontFifth.History.ShortTail
open CVLab.FrontFifth.History.Segment (bitBlocks)

private def checkProfiles (high : Bool) (t : Nat) (late : 60 ≤ t) : IO Nat := do
  let phase := phaseOf t
  let second := t+4
  have secondLate : 60 ≤ second := by dsimp [second]; omega
  have samePhase : phaseOf second = phase := by
    apply Fin.ext
    dsimp [phaseOf,second,phase]
    omega
  let five ← IO.mkRef (BlockProgram.prepare (Compiled.prepare high phase))
  let fiveLater ← IO.mkRef (BlockProgram.prepare (t := second) (Compiled.prepare high (phaseOf second)))
  let six ← IO.mkRef (FrontSixth.History.BlockProgram.prepare (FrontSixth.History.Compiled.prepare high phase))
  let sixLater ← IO.mkRef (FrontSixth.History.BlockProgram.prepare (t := second)
    (FrontSixth.History.Compiled.prepare high (phaseOf second)))
  let program5 ← five.get
  let later5 ← fiveLater.get
  let program6 ← six.get
  let later6 ← sixLater.get
  let firstLead : InteriorMixed.Leading t := ⟨7,by omega,by omega⟩
  let secondLead : InteriorMixed.Leading second := ⟨7,by omega,by omega⟩
  let mut checked := 0
  for shape in profiles do
    let blocks := bitBlocks shape.bits
    let fast5 := phasePrepared program5.catalog.index shape
    let fast6 := phasePrepared program6.catalog.index shape
    let first5 : InteriorMixed.Prepared (CompactCode high t) := fast5.map Sum.inr
    let first6 : InteriorMixed.Prepared (FrontSixth.History.CompactCode high t) := fast6.map Sum.inr
    let second5 : InteriorMixed.Prepared (CompactCode high second) :=
      fast5.map (fun short => .inr (Fin.cast (congrArg (fun p => 6+correction high p) samePhase.symm) short))
    let second6 : InteriorMixed.Prepared (FrontSixth.History.CompactCode high second) :=
      fast6.map (fun short => .inr (Fin.cast (congrArg (FrontSixth.History.shortCount high) samePhase.symm) short))
    unless decide (first5.atLeading firstLead = InteriorMixed.compile (fiveOrdinal program5 (by omega)) firstLead blocks) &&
        decide (first6.atLeading firstLead = InteriorMixed.compile (program6.ordinal late) firstLead blocks) &&
        decide (second5.atLeading secondLead = InteriorMixed.compile (fiveOrdinal later5 (by omega)) secondLead blocks) &&
        decide (second6.atLeading secondLead = InteriorMixed.compile (later6.ordinal secondLate) secondLead blocks) do
      throw (IO.userError s!"Shared phase preparation disagreed with reference compilation at age {t}, profile {shape.1.val}/{shape.2.val}.")
    checked := checked+4
  return checked

def main : IO Unit := do
  let mut checked := 0
  for t in [60,61,62,63] do
    if late : 60 ≤ t then
      for high in [false,true] do
        checked := checked+(← checkProfiles high t late)
  IO.println s!"Compared {checked} phase-cached keys against the original compiler across both rules, both widths and ages 60 through 67."
