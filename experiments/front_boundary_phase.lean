import CVLab.FrontBoundaryRecover

open CVLab.FrontFifth.History (phaseOf)
open CVLab.FrontFifth.History.BoundaryActions (novel)
open CVLab.FrontSixth.History

/-- Regression data from the exhaustive reference at ages 60 through 63. -/
private def observed (high : Bool) (phase : Fin 4) : Nat :=
  if high then (#v[489,597,559,358] : Vector Nat 4)[phase.val]
  else (#v[473,622,624,595] : Vector Nat 4)[phase.val]

private def checkPhysical (high : Bool) (t : Nat) (late : 60 ≤ t) (phase : Fin 4)
    (table : BoundaryPhase.Table high phase) : IO Unit := do
  let expected := table.entries.length
  if same : phaseOf t = phase then
    let program ← IO.mkRef (BlockProgram.prepare (t := t) (Compiled.prepare high (phaseOf t)))
    let ready ← program.get
    let start ← IO.monoMsNow
    let rebuilt ← IO.mkRef (table.atAge ready late same)
    let elapsed := (← IO.monoMsNow)-start
    let original ← IO.mkRef (novel (ready.ordinal late))
    let originalTime := (← IO.monoMsNow)-start-elapsed
    let keys ← original.get
    unless decide ((← rebuilt.get).entries.toList = keys) do
      throw (IO.userError s!"Ordered boundary ranks changed at age {t}.")
    IO.println s!"Restored {keys.length} ordered keys in {elapsed} ms, original method {originalTime} ms."
    let actual := keys.length
    unless actual == expected do
      throw (IO.userError s!"HighLife {high}, age {t}, physical count {actual} disagrees with phase count {expected}.")
    let base := 60+phase.val
    let start := BoundaryPhase.countFrom high base (observed high phase)
    let increment := 16+8*ShortTailCount.shapeCount high phase
    let total := BoundaryPhase.countFrom high t expected
    unless total == start+increment*((t-base)/4) do
      throw (IO.userError s!"The four-step increment disagrees with the total at age {t}.")
    let label := if t < 100 then s!"age {t}" else s!"{Nat.log2 t+1}-bit age"
    let size := if t < 100 then s!"{total} actions" else s!"{Nat.log2 total+1}-bit count"
    IO.println s!"HighLife {high}, phase {phase.val}, {label}, {actual} boundary keys, {size}, +{increment} per four steps."
    (← IO.getStdout).flush
  else
    throw (IO.userError s!"Unexpected phase at age {t}.")

/-- Compare a second cycle with the original counts. Reuse the phase-three
    result for a physical calculation with a 335-bit age. -/
def main (args : List String) : IO Unit := do
  if args.any (fun arg => !["0","1","2","3"].contains arg) then
    throw (IO.userError "Choose phases 0 through 3, or omit all arguments to check every phase.")
  for phase in List.finRange 4 do
    if args.isEmpty || args.contains (toString phase.val) then
      for high in [false,true] do
        let start ← IO.monoMsNow
        let result ← IO.mkRef (BoundaryPhase.Table.prepare high phase)
        let table ← result.get
        let expected := table.entries.length
        let elapsed := (← IO.monoMsNow)-start
        unless expected == observed high phase do
          throw (IO.userError s!"HighLife {high}, phase {phase.val}, count {expected} disagrees with the first cycle.")
        IO.println s!"HighLife {high}, phase {phase.val}, phase calculation took {elapsed} ms."
        (← IO.getStdout).flush
        checkPhysical high (64+phase.val) (by omega) phase table
        if phase.val == 3 then
          checkPhysical high (4*10^100+63) (by decide) phase table
