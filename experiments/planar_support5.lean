import CVLab.PlanarSupport5
import Lean

open CVLab CVLab.PlanarSupport Lean Elab Command

/-! Round 7 axiom audit (`CVLab.PlanarSupport`, including `PlanarSupport5`) and
    executable witness / cone / separation export for independent Python audit. -/

run_cmd do
  let environment ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked := 0
  let mut shared : CollectAxioms.State := {}
  for (name, info) in environment.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`CVLab.PlanarSupport).isPrefixOf userName then
      if let .axiomInfo premise := info then
        unless premise.isUnsafe && Compiler.isEagerLambdaLiftingName name do
          throwError "Unexpected axiom {name}"
      if let .thmInfo _ := info then
        let (_, next) := ((CollectAxioms.collect name).run environment).run shared
        for i in [shared.axioms.size:next.axioms.size] do
          let axiomName := next.axioms[i]!
          unless allowed.contains axiomName do
            throwError "Theorem {name} depends on unexpected axiom {axiomName}"
        shared := next
        checked := checked + 1
  if checked < 40 then
    throwError "Expected at least 40 CVLab.PlanarSupport theorems, found {checked}"
  logInfo m!"Audited {checked} CVLab.PlanarSupport theorems."

private def fmtPoints (ps : List Point) : String :=
  String.intercalate ";" (ps.map fun p => s!"{p.1},{p.2}")

def main : IO Unit := do
  -- Export all exact universal witnesses for independent Python infinite-plane evolution
  IO.println s!"WITNESS w3Low 3 1 1 {fmtPoints w3Low}"
  IO.println s!"WITNESS w3Steep 3 1 1 {fmtPoints w3Steep}"
  IO.println s!"WITNESS w4Low 4 1 1 {fmtPoints w4Low}"
  IO.println s!"WITNESS w4Steep 4 1 1 {fmtPoints w4Steep}"
  IO.println s!"WITNESS w5Low 5 1 1 {fmtPoints w5Low}"
  IO.println s!"WITNESS w5LifeSteep 5 1 0 {fmtPoints w5LifeSteep}"
  IO.println s!"WITNESS w5HighSteep 5 0 1 {fmtPoints w5HighSteep}"

  -- Export exact t=3,4,5 bounds & separation flags across all 0 <= p <= q <= 15
  for q in [1:16] do
    for p in [0:q+1] do
      let pi : Int := (p : Int)
      let qi : Int := (q : Int)
      let b3 := budget pi qi 3
      let b4 := budget pi qi 4
      let b5H := budget pi qi 5
      let b5L := lifeFive pi qi
      let b10H := budget pi qi 10
      let b10L := lifeBudget5 pi qi 10
      let sep := if 3 * qi < 5 * pi && pi < qi then 1 else 0
      IO.println s!"CONE {p} {q} {b3} {b4} {b5L} {b5H} {b10L} {b10H} {sep}"
