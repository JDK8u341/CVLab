import CVLab
import Lean

open Lean Elab Command

run_cmd do
  let environment ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked := 0
  for (name, info) in environment.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`CVLab).isPrefixOf userName then
      if let .axiomInfo premise := info then
        -- Eager lambda lifting adds unsafe declarations for executable code.
        -- The theorem dependency check below accepts none of these names.
        unless premise.isUnsafe && Compiler.isEagerLambdaLiftingName name do
          throwError "Unexpected CVLab axiom {name}"
      if let .thmInfo _ := info then
        for axiomName in ← collectAxioms name do
          unless allowed.contains axiomName do
            throwError "Theorem {name} depends on unexpected axiom {axiomName}"
        checked := checked + 1
  logInfo m!"Audited {checked} CVLab theorems."
