import CVLab
import Lean

open Lean Elab Command

run_cmd do
  let environment ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked := 0
  let mut shared : CollectAxioms.State := {}
  for (name, info) in environment.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`CVLab).isPrefixOf userName then
      if let .axiomInfo premise := info then
        -- Eager lambda lifting adds unsafe declarations for executable code.
        -- The theorem dependency check below accepts none of these names.
        unless premise.isUnsafe && Compiler.isEagerLambdaLiftingName name do
          throwError "Unexpected CVLab axiom {name}"
      if let .thmInfo _ := info then
        -- Visiting a shared dependency once suffices for the union of all theorem dependencies.
        let (_, next) := ((CollectAxioms.collect name).run environment).run shared
        for i in [shared.axioms.size:next.axioms.size] do
          let axiomName := next.axioms[i]!
          unless allowed.contains axiomName do
            throwError "Theorem {name} depends on unexpected axiom {axiomName}"
        shared := next
        checked := checked + 1
  logInfo m!"Audited {checked} CVLab theorems."
