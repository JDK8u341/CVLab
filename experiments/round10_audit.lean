import CVLab.RecursiveInteraction
import CVLab.InterfaceMinimality
import Lean

open Lean Elab Command

/-! Unified theorem & axiom audit across Round 10 modules
    (`CVLab.RecursiveInteraction` and `CVLab.InterfaceMinimality`),
    checking the complete transitive `CVLab.*` dependency closure for zero `sorryAx`
    and zero unexpected axioms (allowing only `propext`, `Quot.sound`, `Classical.choice`). -/

run_cmd do
  let environment ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let requiredHeadlines := #[
    -- Universal Affine-Isometry Recursive Interaction Dynamics (D₄ ⋉ ℤ²)
    `CVLab.RecursiveInteraction.AffineIso.applyCfg_evolve,
    `CVLab.RecursiveInteraction.AffineIso.iterFast_eq,
    `CVLab.RecursiveInteraction.AffineRecChain.queued_step,
    `CVLab.RecursiveInteraction.AffineRecChain.chain_step_period,
    `CVLab.RecursiveInteraction.AffineRecChain.chain_iter_period,
    `CVLab.RecursiveInteraction.AffineRecChain.chain_complete,
    `CVLab.RecursiveInteraction.AffineRecChain.fastQuery_exact,
    -- Instance 1: Charter §6 180°-Rotation Kickback Ping-Pong + HighLife Separation
    `CVLab.RecursiveInteraction.KickbackRot180.kickback_recurrence,
    `CVLab.RecursiveInteraction.KickbackRot180.kickback_complete,
    `CVLab.RecursiveInteraction.KickbackRot180.kickback_query_exact,
    `CVLab.RecursiveInteraction.KickbackRot180.kickback_highLife_breaks,
    -- Instance 2: Dual-Rule (Life & HighLife) Knight-Slope Block-Puller
    `CVLab.RecursiveInteraction.BlockPullTrans.blockPull_recurrence,
    `CVLab.RecursiveInteraction.BlockPullTrans.blockPull_complete,
    `CVLab.RecursiveInteraction.BlockPullTrans.blockPull_query_exact,
    -- Instance 3: Orientation-Reversing Diagonal Glide-Reflection Blinker Chain + HighLife Separation
    `CVLab.RecursiveInteraction.BlinkerGlideRefl.blinkerGlide_recurrence,
    `CVLab.RecursiveInteraction.BlinkerGlideRefl.blinkerGlide_complete,
    `CVLab.RecursiveInteraction.BlinkerGlideRefl.blinkerGlide_query_exact,
    `CVLab.RecursiveInteraction.BlinkerGlideRefl.blinkerGlide_highLife_breaks,
    -- Physical Seam Necessity & Sharp 30-Class Physical Interface Incompressibility
    `CVLab.Hickerson.InterfaceMinimality.hickerson_edge_physically_necessary,
    `CVLab.Hickerson.InterfaceMinimality.hickerson_all_accessible,
    `CVLab.Hickerson.InterfaceMinimality.hickerson_all_coaccessible,
    `CVLab.Hickerson.InterfaceMinimality.hickerson_bot_interface_min_30,
    `CVLab.Hickerson.InterfaceMinimality.hickerson_top_interface_min_30
  ]
  for h in requiredHeadlines do
    match environment.find? h with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Missing required headline theorem {h}"
  let mut checked := 0
  let mut round10Count := 0
  let mut shared : CollectAxioms.State := {}
  let round10Prefixes := #[
    `CVLab.RecursiveInteraction,
    `CVLab.Hickerson.InterfaceMinimality
  ]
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
        if round10Prefixes.any (fun p => p.isPrefixOf userName) then
          round10Count := round10Count + 1
  logInfo m!"Verified {requiredHeadlines.size} headline theorems and audited {checked} transitive CVLab theorems ({round10Count} Round 10 namespace theorems, zero unexpected axioms)."
