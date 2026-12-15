import CVLab.OpenSlabGrammar
import CVLab.HickersonAutoGrammar
import CVLab.SynthLifeC3Grammar
import CVLab.SynthRuleSepP2
import Lean

open Lean Elab Command

/-! Unified theorem & axiom audit across all 4 Round 9 Open-Slab Grammar & Inverse Synthesis
    modules (`OpenSlabGrammar`, `HickersonAutoGrammar`, `SynthLifeC3Grammar`, `SynthRuleSepP2`),
    checking the complete transitive `CVLab.*` dependency closure for zero `sorryAx` and zero
    unexpected axioms (allowing only standard Lean foundations `propext`, `Quot.sound`, `Classical.choice`). -/

run_cmd do
  let environment ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let requiredHeadlines := #[
    -- General Open-Slab & Frame Indivisibility Theory
    `CVLab.OpenGrammar.word_returns,
    `CVLab.OpenGrammar.OpenFrame.closed_returns,
    `CVLab.OpenGrammar.OpenFrame.substitute_assoc,
    `CVLab.OpenGrammar.context_subst_returns,
    `CVLab.upper_collar_indivisible,
    `CVLab.lower_collar_indivisible,
    `CVLab.checkUpperCollar_sound,
    `CVLab.checkLowerCollar_sound,
    -- L1: Automatic Hickerson c/3 Grammar Recovery + 30-Class Biclique + Global Seam Indivisibility
    `CVLab.Hickerson.AutoGrammar.derived_movesLeft_unique,
    `CVLab.Hickerson.AutoGrammar.derived_movesLeft_exact,
    `CVLab.Hickerson.AutoGrammar.derived_starts_exact,
    `CVLab.Hickerson.AutoGrammar.derived_finishes_exact,
    `CVLab.Hickerson.AutoGrammar.derived_edges_exact,
    `CVLab.Hickerson.AutoGrammar.derived_exit_exact,
    `CVLab.Hickerson.AutoGrammar.biclique_quotient_counts,
    `CVLab.Hickerson.AutoGrammar.biclique_context_subst,
    `CVLab.Hickerson.AutoGrammar.hickerson_every_seam_indivisible,
    -- L3: Zero-Prior Exponentially-Branching Conway's Life c/3 Grammar {L0, L1}^*
    `CVLab.SynthLifeC3.synthC3_returns,
    `CVLab.SynthLifeC3.synthC3_spaceship,
    `CVLab.SynthLifeC3.synthC3_least_period,
    `CVLab.SynthLifeC3.synthC3_injective,
    `CVLab.SynthLifeC3.synthC3_height,
    `CVLab.SynthLifeC3.synthC3_alt_zero_drift,
    `CVLab.SynthLifeC3.synthC3_alt_height,
    `CVLab.SynthLifeC3.synthC3_all_rows_indivisible,
    `CVLab.SynthLifeC3.synthC3_nested_frame,
    -- L4: Cross-Rule Generalization, Two-Way Rule Separation & Formal Width-3 Obstruction
    `CVLab.SynthRuleSepP2.HighLifeW3.highLifeW3_returns,
    `CVLab.SynthRuleSepP2.HighLifeW3.highLifeW3_inWidth3,
    `CVLab.SynthRuleSepP2.HighLifeW3.highLifeW3_least_period,
    `CVLab.SynthRuleSepP2.HighLifeW3.highLifeW3_height,
    `CVLab.SynthRuleSepP2.HighLifeW3.highLifeW3_all_rows_indivisible,
    `CVLab.SynthRuleSepP2.LifeW4.lifeW4_returns,
    `CVLab.SynthRuleSepP2.LifeW4.lifeW4_least_period,
    `CVLab.SynthRuleSepP2.LifeW4.lifeW4_injective,
    `CVLab.SynthRuleSepP2.LifeW4.lifeW4_all_rows_indivisible,
    `CVLab.SynthRuleSepP2.LifeW3Obstruction.life_width3_oscillator_height_bound
  ]
  for h in requiredHeadlines do
    match environment.find? h with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Missing required headline theorem {h}"
  let mut checked := 0
  let mut round9Count := 0
  let mut shared : CollectAxioms.State := {}
  let round9Prefixes := #[
    `CVLab.OpenSlabGrammar, `CVLab.OpenPanel, `CVLab.OpenGrammar, `CVLab.OpenPath, `CVLab.OpenFrame,
    `CVLab.Hickerson.AutoGrammar, `CVLab.SynthLifeC3, `CVLab.SynthRuleSepP2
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
        if round9Prefixes.any (fun p => p.isPrefixOf userName) then
          round9Count := round9Count + 1
  logInfo m!"Verified {requiredHeadlines.size} headline theorems and audited {checked} transitive CVLab theorems ({round9Count} Round 9 namespace theorems, zero unexpected axioms)."
