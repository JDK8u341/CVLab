import CVLab.PlanarDimerClock
import CVLab.PlanarSupportSharp
import CVLab.PlanarSupport5
import CVLab.PlanarIndexLower
import CVLab.PlanarIndexRepair
import CVLab.PlanarScheduler
import CVLab.PlanarCluster
import CVLab.PlanarAsync
import CVLab.PlanarMemo
import CVLab.PlanarDAG
import CVLab.PlanarSynth
import CVLab.PlanarTimeCone
import CVLab.PlanarInteract
import Lean

open Lean Elab Command

/-! Unified theorem & axiom audit across the entire 8-round 2D Planar research arc
    (matching `CVLab/Audit.lean` semantics on the full transitive `CVLab.*` closure
    of all Planar modules). -/

run_cmd do
  let environment ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked := 0
  let mut shared : CollectAxioms.State := {}
  for (name, info) in environment.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`CVLab).isPrefixOf userName then
      if let .axiomInfo premise := info then
        unless premise.isUnsafe && Compiler.isEagerLambdaLiftingName name do
          throwError "Unexpected CVLab axiom {name}"
      if let .thmInfo _ := info then
        let (_, next) := ((CollectAxioms.collect name).run environment).run shared
        for i in [shared.axioms.size:next.axioms.size] do
          let axiomName := next.axioms[i]!
          unless allowed.contains axiomName do
            throwError "Theorem {name} depends on unexpected axiom {axiomName}"
        shared := next
        checked := checked + 1
  logInfo m!"Audited {checked} transitive CVLab theorems across the entire 2D Planar arc (zero unexpected axioms)."
