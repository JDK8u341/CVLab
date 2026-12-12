import CVLab.FrontBoundaryRecover
import CVLab.FrontSixthOneStepGap
import CVLab.FrontSixthAgeEntry

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.AgeTransfer.Universal
open CVLab.FrontFifth.History (phaseOf advancePast)

private def cone (high : Bool) (t : Nat) (row : Int → Bool) (offset : Nat) : Response :=
  let view := PeriodicColumns.sixthCone (PeriodicColumns.planarRule high) row t ((offset : Int)-t)
  (FrontFifth.readColumn view.outer,view.sixth)

private def check {p : BlockProgram high t} {q : BlockProgram high (t+1)}
    {early : 60 ≤ t} {late : 60 ≤ t+1} (before : Directory p early) (after : Directory q late) :
    IO Unit := do
  let shared := before.encode (OneStep.word high t 0)
  let mut ranks : List Nat := []
  let mut traces : List (Bool × Bool × Bool) := []
  let mut probes := 0
  for i in List.finRange 5 do
    let input := OneStep.word high t i
    let full := Entry.encode before after input
    let j := full.target
    unless FrontStream.span input == 2*t+20 && finalLive input == 0 &&
        shared.val == full.old.val && j.val == (after.encode input).val &&
        !(ranks.contains j.val) do
      throw (IO.userError "The old collision or new separation failed.")
    ranks := j.val :: ranks
    let pre := (after.get j).run (.inl ⟨0,by omega⟩)
    let rest := fun z : Int => z%3 != 2
    let a := q.catalog.decode late pre rest 0
    let b := q.catalog.decode late pre rest 1
    let sample := GapKeys.sample high a b
    unless sample == GapKeys.patternAt high i && !(traces.contains sample) do
      throw (IO.userError "Three-cell prediction failed.")
    traces := sample :: traces
    if t < 100 then
      for live in [true,false] do
        let past := fun z : Int => live && z%5 < 3
        let future := fun z : Int => live && z%3 != 2
        let row := FrontPair.join (advancePast past input) future
        for offset in ([0,1] : List Nat) do
          unless cone high t row offset == before.decode shared past future offset &&
              cone high (t+1) row offset == (if offset == 0 then a else b) &&
              after.decode j past future offset == (if offset == 0 then a else b) do
            throw (IO.userError "Direct physical cone did not match the two ages.")
          probes := probes+2
  let label := if t < 100 then s!"age {t}" else s!"{t.log2+1}-bit age"
  IO.println s!"HighLife {high}, {label}, one old action, {ranks.length} new actions, {probes} direct cones, patterns {traces.reverse}."
  (← IO.getStdout).flush

def main : IO Unit := do
  for high in [false,true] do
    let earlyTable ← IO.mkRef (BoundaryPhase.Table.prepare high (GapKeys.phase high))
    let nextTable ← IO.mkRef (BoundaryPhase.Table.prepare high (GapKeys.phase high+1))
    let base := GapKeys.age high
    for t in [base,base+4,4*10^100+base] do
      if early : 60 ≤ t then
        if first : phaseOf t = GapKeys.phase high then
          if second : phaseOf (t+1) = GapKeys.phase high+1 then
            let p := BlockProgram.prepare (t := t) (Compiled.prepare high (phaseOf t))
            let q := BlockProgram.prepare (t := t+1) (Compiled.prepare high (phaseOf (t+1)))
            let before ← IO.mkRef ((← earlyTable.get).atAge p early first)
            let after ← IO.mkRef ((← nextTable.get).atAge q (by omega) second)
            check (← before.get) (← after.get)
          else throw (IO.userError "Unexpected target phase.")
        else throw (IO.userError "Unexpected initial phase.")
      else throw (IO.userError "Invalid age.")
