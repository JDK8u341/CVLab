import CVLab.FiveInputRetreat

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

private theorem retreat_join (high : Bool) (distance : Nat) (input : Fin 8) (fifth : Bool)
    (cut : FiveInput.RetreatHandoff high distance (FiveInput.normalizedRetreat high input fifth))
    (slots : List Slot) (far : 128 ≤ distance) (time : Nat) :
    let start := FiveInput.stoppedSeam distance
    evolve (rule high) time (configOr (configOr cut.rear cut.retreat) (StoppedRelayNetwork.initial start slots false)) =
      configOr (evolve (rule high) time (configOr cut.rear cut.retreat))
        (evolve (rule high) time (StoppedRelayNetwork.initial start slots false)) := by
  let start := FiveInput.stoppedSeam distance
  have ⟨advance,lane⟩ := seam_geometry distance
  change longitudinal start.anchor = _ at advance
  change transverse start.anchor = _ at lane
  apply evolve_configOr_until_oppositeCorners (supported high)
  intro tick _ p q liveP liveQ near
  have lower := StoppedRelayNetwork.lower high start slots false tick q liveQ
  rw [advance] at lower
  by_cases early : tick ≤ FiveInput.retreatDelay distance
  · rw [cut.before_normalize far tick early] at liveP
    rcases Bool.or_eq_true_iff.mp liveP with old | back
    · have left := cut.rearBound tick p old
      unfold longitudinal at left lower
      omega
    · obtain ⟨_,left,dir⟩ := cut.retreatBounds tick p back
      rw [bare] at liveQ
      rcases StoppedRelayNetwork.trace_recessed high start slots (start.clock+tick) q liveQ with inner | ahead
      · rw [lane] at inner
        unfold transverse at dir inner
        omega
      · unfold Seam.key at ahead
        rw [advance] at ahead
        unfold longitudinal at left ahead
        omega
  · let age := tick-FiveInput.retreatDelay distance
    have elapsed : tick = FiveInput.retreatDelay distance+age := by dsimp [age]; omega
    rw [elapsed,cut.after_normalize far age] at liveP
    rcases Bool.or_eq_true_iff.mp liveP with collision | old
    · have left := (FiveInput.normalizedRetreat_bounds high input fifth age p collision).2
      unfold longitudinal at left lower
      omega
    · have left := (cut.westBounds age p old).2
      unfold longitudinal at left lower
      omega

/-- With a retreating source, the entire infinite plane after the seam is
    the superposition of the isolated source and stopped-network traces. -/
theorem retreat_evolve (high : Bool) (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool)
    (far : 128 ≤ distance) (present : FiveInput.hasRetreat fourth fifth a b c = true) (time : Nat) :
    evolve (rule high) (49+4*distance+time) (FiveInput.stoppedInitial distance slots fourth fifth a b c) =
      configOr (evolve (rule high) (49+4*distance+time) (FiveInput.initial distance fourth fifth a b c))
        (evolve (rule high) time (StoppedRelayNetwork.initial (FiveInput.stoppedSeam distance) slots false)) := by
  obtain ⟨_,cut,decoded⟩ := FiveInput.retreatHandoff high distance fourth fifth a b c far present
  rw [evolve_add (rule high) _ time (FiveInput.stoppedInitial distance slots fourth fifth a b c),
    FiveInput.stopped_handoff high distance slots fourth fifth a b c far,
    evolve_add (rule high) _ time (FiveInput.initial distance fourth fifth a b c),decoded]
  exact retreat_join high distance (inputIndex a b c) fifth cut slots far time

private theorem output_zero (high : Bool) (distance : Nat) (fourth fifth a b c : Bool)
    (far : 128 ≤ distance) (later : Nat) :
    let start := FiveInput.stoppedSeam distance
    agreeWithin 1 (probe start later)
      (evolve (rule high) (49+4*distance+later) (FiveInput.stoppedInitial distance [] fourth fifth a b c))
      (fun p => (a && b && c && fifth && fourth) && orbit false start.anchor later p) := by
  let phase : Fin 4 := ⟨later%4,by omega⟩
  have atPhase : 4*(later/4)+(phase : Nat) = later := by dsimp [phase]; omega
  have noSlots : FiveInput.stoppedInitial distance [] fourth fifth a b c = FiveInput.initial distance fourth fifth a b c := by
    funext p
    simp [FiveInput.stoppedInitial,StoppedRelayNetwork.stops,StoppedRelayNetwork.plan,schedule,controls,overlay,
      configOr,emptyConfig]
  have phaseTable : ∀ p : Fin 4, FiveInput.outputPhase p = (glider false).phaseCells (p : Nat) := by
    decide +kernel
  have sameProbe : FiveInput.outputCenter distance (later/4) phase = probe (FiveInput.stoppedSeam distance) later := by
    apply Prod.ext <;>
      simp [FiveInput.outputCenter,FiveInput.center,FiveInput.stoppedSeam,probe,phase,add] <;> rfl
  have sameOrbit :
      shift ((distance : Int)+(later/4 : Nat),(distance : Int)+(later/4 : Nat)) (finitePattern (FiveInput.outputPhase phase)) =
        orbit false (FiveInput.stoppedSeam distance).anchor later := by
    rw [phaseTable]
    have cycles : ((later : Int)/4) = (later/4 : Nat) := by omega
    have index : ((later : Int)%4).toNat = (phase : Nat) := by dsimp [phase]; omega
    unfold orbit
    rw [cycles,index]
    change shift (_,_) _ = shift ((distance : Int)+1*(later/4 : Nat),(distance : Int)+1*(later/4 : Nat)) _
    simp only [Int.one_mul]
  rw [noSlots]
  have read := FiveInput.outputWindow (rule high) (supported high) distance (later/4) phase fourth fifth a b c far
  rw [atPhase,sameProbe] at read
  change agreeWithin 1 _ _ (fun p => (a && b && c && fifth && fourth) &&
    shift ((distance : Int)+(later/4 : Nat),(distance : Int)+(later/4 : Nat)) (finitePattern (FiveInput.outputPhase phase)) p) at read
  rw [sameOrbit] at read
  exact read

/-- An arbitrary stopped chain on the generation-zero plane gives a
    permanent AND window for every assignment of all source and slot bits. -/
theorem output_all (high : Bool) (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool)
    (far : 128 ≤ distance) (later : Nat) :
    let start := FiveInput.stoppedSeam distance
    agreeWithin 1 (probe (finish start slots) later)
      (evolve (rule high) (49+4*distance+(duration slots+later)) (FiveInput.stoppedInitial distance slots fourth fifth a b c))
      (fun p => ((a && b && c && fifth && fourth) && slots.all Slot.present) && orbit false (finish start slots).anchor later p) := by
  let start := FiveInput.stoppedSeam distance
  cases slots with
  | nil =>
    simpa only [finish,duration,Nat.zero_add,List.all_nil,Bool.and_true] using output_zero high distance fourth fifth a b c far later
  | cons head rest =>
    let slots := head::rest
    change agreeWithin 1 (probe (finish start slots) later) _ _
    cases back : FiveInput.hasRetreat fourth fifth a b c with
    | false => exact output high distance slots fourth fifth a b c far (by simp [slots]) later back
    | true =>
      obtain ⟨off,cut,decoded⟩ := FiveInput.retreatHandoff high distance fourth fifth a b c far back
      let time := duration slots+later
      rw [retreat_evolve high distance slots fourth fifth a b c far back time,
        evolve_add (rule high) _ time (FiveInput.initial distance fourth fifth a b c),decoded,off]
      intro p near
      have minProbe := (probe_geometry start slots later p near).1
      have minFinish := finish_longitudinal start slots
      have advance := (seam_geometry distance).1
      change longitudinal start.anchor = _ at advance
      have noSource : evolve (rule high) time (configOr cut.rear cut.retreat) p = false := by
        apply Bool.eq_false_iff.mpr
        intro live
        have cap := cut.source_bound far time p live
        omega
      have point := StoppedRelayNetwork.output high start slots false later p near
      simpa only [configOr,noSource,Bool.false_or,Bool.false_and] using point

def sourceAssignments : List (Bool × Bool × Bool × Bool × Bool) :=
  [false,true].flatMap fun fourth => [false,true].flatMap fun fifth =>
    [false,true].flatMap fun a => [false,true].flatMap fun b => [false,true].map fun c =>
      (fourth,fifth,a,b,c)

theorem supported_assignments : (sourceAssignments.filter (fun (fourth,fifth,a,b,c) =>
    !FiveInput.hasRetreat fourth fifth a b c)).length = 24 := by decide +kernel

end CVLab.FiveInputStoppedRelay
