import CVLab.FiveInputGliderChain

namespace CVLab.FiveInputStoppedRelay

open GuardedGliderOutput RepeatedGliderRelay

private abbrev rule := PlanarRaster.rasterRule

private theorem supported (high : Bool) : rule high = life ∨ rule high = highLife := by
  cases high
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem quiet (high : Bool) : rule high false 0 = false := by cases high <;> decide

private theorem seam_geometry (distance : Nat) : longitudinal (FiveInput.stoppedSeam distance).anchor = 2*(distance : Int) ∧
    transverse (FiveInput.stoppedSeam distance).anchor = 0 := by
  simp [FiveInput.stoppedSeam,longitudinal,transverse]
  omega

private theorem bare (high : Bool) (start : Seam) (slots : List Slot) (time : Nat) :
    evolve (rule high) time (StoppedRelayNetwork.initial start slots false) =
      StoppedRelayNetwork.trace high start slots (start.clock+time) := by
  change evolve (rule high) time (configOr (StoppedRelayNetwork.stops start slots)
    (controls (schedule start slots) start.clock)) = _
  rw [StoppedRelayNetwork.launch_exact high start slots start.clock (Int.le_refl _) time,
    StoppedRelayNetwork.traceAt_exact]

private theorem false_join (high : Bool) (distance : Nat) (cut : FiveInput.OutputCut high distance false)
    (slots : List Slot) (time : Nat) :
    let start := FiveInput.stoppedSeam distance
    evolve (rule high) time (configOr cut.bypass (StoppedRelayNetwork.initial start slots false)) =
      configOr (evolve (rule high) time cut.bypass)
        (evolve (rule high) time (StoppedRelayNetwork.initial start slots false)) := by
  let start := FiveInput.stoppedSeam distance
  have lane := (seam_geometry distance).2
  apply evolve_configOr_until_oppositeCorners (supported high)
  intro tick _ p q liveP liveQ near
  rw [bare] at liveQ
  have left := (cut.bypassBounds tick p liveP).2
  have right := (StoppedRelayNetwork.trace_bounds high start slots (start.clock+tick) q liveQ).2
  change transverse start.anchor = 0 at lane
  unfold transverse at left right lane
  omega

private theorem post_output (high : Bool) (distance : Nat) {payload : Bool}
    (cut : FiveInput.OutputCut high distance payload) (slots : List Slot) (far : 128 ≤ distance)
    (added : slots ≠ []) (later : Nat) :
    let start := FiveInput.stoppedSeam distance
    agreeWithin 1 (probe (finish start slots) later)
      (evolve (rule high) (duration slots+later)
        (configOr cut.rear (configOr cut.bypass (StoppedRelayNetwork.initial start slots payload))))
      (fun p => (payload && slots.all Slot.present) && orbit false (finish start slots).anchor later p) := by
  let start := FiveInput.stoppedSeam distance
  have ⟨advance,lane⟩ := seam_geometry distance
  change longitudinal start.anchor = _ at advance
  change transverse start.anchor = _ at lane
  dsimp only
  cases payload
  · let total := duration slots+later
    have split : evolve (rule high) total (configOr cut.rear (configOr cut.bypass (StoppedRelayNetwork.initial start slots false))) =
        configOr (evolve (rule high) total cut.rear) (configOr (evolve (rule high) total cut.bypass)
          (evolve (rule high) total (StoppedRelayNetwork.initial start slots false))) := by
      rw [evolve_configOr_until (quiet high) _ _ total (fun tick early p q liveP liveQ near => by
        have left := cut.rearBound tick p liveP
        rw [false_join high distance cut slots tick] at liveQ
        rcases Bool.or_eq_true_iff.mp liveQ with bypass | network
        · have beyond := (cut.bypassBounds tick q bypass).1
          unfold longitudinal at left beyond
          omega
        · have beyond := StoppedRelayNetwork.lower high start slots false tick q network
          unfold longitudinal at left beyond advance
          omega),false_join high distance cut slots total]
    rw [show duration slots+later = total from rfl,split]
    intro p near
    have edge := probe_geometry start slots later p near
    have endpoint := finish_longitudinal start slots
    have noRear : evolve (rule high) total cut.rear p = false := by
      apply Bool.eq_false_iff.mpr
      intro live
      have behind := cut.rearBound total p live
      omega
    have noBypass : evolve (rule high) total cut.bypass p = false := by
      apply Bool.eq_false_iff.mpr
      intro live
      have west := (cut.bypassBounds total p live).2
      have nonempty : 0 < slots.length := by cases slots <;> simp_all
      omega
    have point := StoppedRelayNetwork.output high start slots false later p near
    simpa only [configOr,noRear,noBypass,Bool.false_or] using point
  · have clean := cut.trueBypass rfl
    rw [clean]
    have bound (time : Nat) : DiagonalBound (longitudinal start.anchor-33) (evolve (rule high) time cut.rear) := by
      intro p live
      have behind := cut.rearBound time p live
      omega
    exact StoppedRelayNetwork.output_joinBehind high start slots true cut.rear bound later

/-- The original source and the stopped chain share their generation-zero
    plane. A source without a retreating residual gives a permanent port
    at the original distance, independently of depth and waiting time. -/
theorem output (high : Bool) (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool)
    (far : 128 ≤ distance) (added : slots ≠ []) (later : Nat)
    (clear : FiveInput.hasRetreat fourth fifth a b c = false) :
    let start := FiveInput.stoppedSeam distance
    agreeWithin 1 (probe (finish start slots) later)
      (evolve (rule high) (49+4*distance+(duration slots+later)) (FiveInput.stoppedInitial distance slots fourth fifth a b c))
      (fun p => ((a && b && c && fifth && fourth) && slots.all Slot.present) && orbit false (finish start slots).anchor later p) := by
  let start := FiveInput.stoppedSeam distance
  obtain ⟨cut,_,decoded⟩ := FiveInput.outputCut_noRetreat high distance fourth fifth a b c far clear
  have matchPhase : FiveInput.outputPhase 0 = (glider false).piece.cells := by decide +kernel
  have seam : evolve (rule high) (49+4*distance) (FiveInput.stoppedInitial distance slots fourth fifth a b c) =
      configOr cut.rear (configOr cut.bypass (StoppedRelayNetwork.initial start slots (a && b && c && fifth && fourth))) := by
    rw [FiveInput.stopped_handoff high distance slots fourth fifth a b c far,decoded,matchPhase]
    funext p
    simp [start,FiveInput.stoppedSeam,StoppedRelayNetwork.initial,signal,configOr,emptyConfig,Bool.or_assoc] <;> rfl
  rw [evolve_add,seam]
  exact post_output high distance cut slots far added later

def sourceAssignments : List (Bool × Bool × Bool × Bool × Bool) :=
  [false,true].flatMap fun fourth => [false,true].flatMap fun fifth =>
    [false,true].flatMap fun a => [false,true].flatMap fun b => [false,true].map fun c =>
      (fourth,fifth,a,b,c)

theorem supported_assignments : (sourceAssignments.filter (fun (fourth,fifth,a,b,c) =>
    !FiveInput.hasRetreat fourth fifth a b c)).length = 24 := by decide +kernel

end CVLab.FiveInputStoppedRelay
