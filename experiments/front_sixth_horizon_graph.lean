import CVLab.FrontSixthHorizonGraph
import CVLab.FrontBoundaryRecover

open CVLab CVLab.SharedProgram CVLab.FrontSixth.History
open CVLab.FrontSixth.History.ActionRank CVLab.FrontSixth.History.ActionRank.Horizon
open CVLab.FrontFifth.History (phaseOf advancePast canonical)

private abbrev Op := ActionProgram.Op true 62

private def live : Program Op [] .action :=
  .node (.block true 3) .nil (.ret .here)

private def seed : Program Op [] .action :=
  .node (.block true 123) .nil
    (.node (.block false 2) .nil
      (.node .concat (.cons (.there .here) (.cons .here .nil)) (.ret .here)))

/-- Extend a previously computed live interval, without traversing its graph. -/
private def finish : Program Op [.action] .action :=
  .node (.block false 1) .nil
    (.node .concat (.cons (.there .here) (.cons .here .nil))
      (.node (.block true 2) .nil
        (.node .concat (.cons (.there .here) (.cons .here .nil)) (.ret .here))))

/-- The only stored input to each subsequent target query. -/
private structure Batch {p : BlockProgram true 62} (before : Directory p (by decide)) (u : Nat) where
  interval : Entry before u
  tip : Entry before u
  reset : Entry before u

private def prepare {p : BlockProgram true 62} (before : Directory p (by decide)) (later : 62 ≤ u)
    (e : Nat) : IO (Batch before u) := do
  let doubles := ActionProgram.double (Γ := []) true 62 e
  let first := live.bind doubles
  let second := seed.bind doubles
  let interval ← IO.mkRef (Horizon.Graph.evaluate before later first)
  let tip ← IO.mkRef (finish.eval (Value := Horizon.Graph.Value before u) (s := .action)
    (Horizon.Graph.interpret before later) (.cons (s := .action) (← interval.get) .nil))
  let reset ← IO.mkRef (Horizon.Graph.evaluate before later second)
  let batch : Batch before u := ⟨← interval.get,← tip.get,← reset.get⟩
  unless first.nodes == e+1 && second.nodes == e+3 && first.edges == 2*e && second.edges == 2*e+2 &&
      finish.nodes == 4 && finish.edges == 4 && batch.interval.width == 3*2^e &&
      batch.tip.width == 3*2^e+3 && batch.reset.width == 125*2^e do
    throw (IO.userError "Incorrect shared graph size or physical width.")
  for item in [batch.interval,batch.tip,batch.reset] do
    unless item.replay.length ≤ 9 && FrontStream.span item.replay == item.width do
      throw (IO.userError "Replay changed width or exceeded the block bound.")
  IO.println s!"Prepared two closed graphs and one open extension once, {first.nodes+second.nodes+finish.nodes} nodes and {first.edges+second.edges+finish.edges} edges. Exponent {e}, reset span {batch.reset.width}."
  return batch

private def check {p : BlockProgram true 62} {before : Directory p (by decide)}
    {q : BlockProgram high v} {late : 60 ≤ v}
    (batch : Batch before u) (e : Nat) (after : Directory q late) : IO Unit := do
  unless 62 ≤ v && v ≤ u do throw (IO.userError "Target outside the horizon.")
  let width := 3*2^e
  let seedWord : Input := [⟨true,123⟩,⟨false,2⟩]
  let reset := batch.reset.target after
  unless reset.val == (after.power (after.encode seedWord) (2^e)).val do
    throw (IO.userError "Doubled mixed action disagreed with single-age powering.")
  let words : List Input := [[⟨true,width⟩],[⟨true,width⟩,⟨false,1⟩,⟨true,2⟩]]
  let mut cones := 0
  for (item,word) in [batch.interval,batch.tip].zip words do
    let rank := item.target after
    unless rank.val == (after.encode word).val do
      throw (IO.userError "Shared entry disagreed with direct sparse encoding.")
    if v < 100 then
      let past := canonical 0
      let future := fun _ => true
      let row := FrontPair.join (advancePast past word) future
      for offset in ([0,3] : List Nat) do
        let cone := PeriodicColumns.sixthCone (PeriodicColumns.planarRule high) row v ((offset : Int)-v)
        unless after.decode rank past future offset == (FrontFifth.readColumn cone.outer,cone.sixth) do
          throw (IO.userError "Shared entry disagreed with the physical cone.")
        cones := cones+1
  let answer := after.decode (batch.interval.target after) (canonical 0) (fun _ => true) 0
  unless answer.1.1.1.1.1 == decide (2*v ≤ width) do
    throw (IO.userError "Unexpected physical threshold for the live interval.")
  let name := if high then "HighLife" else "Life"
  let age := if v < 100 then s!"age {v}" else s!"{v.log2+1}-bit age"
  IO.println s!"{name}, {age}, three rank checks, {cones} cones, interval outer bit {answer.1.1.1.1.1}."
  (← IO.getStdout).flush

private def targets {p : BlockProgram true 62} {before : Directory p (by decide)}
    (batch : Batch before u) (e : Nat) (table : BoundaryPhase.Table high 2) : IO Unit := do
  for v in [62,66,u] do
    if late : 60 ≤ v then
      if same : phaseOf v = 2 then
        let q := BlockProgram.prepare (t := v) (Compiled.prepare high (phaseOf v))
        let after ← IO.mkRef (table.atAge q late same)
        check batch e (← after.get)
      else throw (IO.userError "Unexpected phase.")
    else throw (IO.userError "Invalid test age.")

def main : IO Unit := do
  let u := 4*10^100+62
  let e := 128
  let p := BlockProgram.prepare (t := 62) (Compiled.prepare true (phaseOf 62))
  let highlife ← IO.mkRef (BoundaryPhase.Table.prepare true 2)
  let source ← IO.mkRef ((← highlife.get).atAge p (by decide) (by decide))
  let saved ← IO.mkRef (← prepare (← source.get) (u := u) (by decide) e)
  let batch ← saved.get
  targets batch e (← highlife.get)
  let life ← IO.mkRef (BoundaryPhase.Table.prepare false 2)
  targets batch e (← life.get)
