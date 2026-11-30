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

private theorem false_split (high : Bool) (distance : Nat) (cut : FiveInput.OutputCut high distance false)
    (slots : List Slot) (far : 128 ≤ distance) (time : Nat) :
    let start := FiveInput.stoppedSeam distance
    evolve (rule high) time (configOr cut.rear (configOr cut.bypass (StoppedRelayNetwork.initial start slots false))) =
      configOr (evolve (rule high) time cut.rear) (configOr (evolve (rule high) time cut.bypass)
        (evolve (rule high) time (StoppedRelayNetwork.initial start slots false))) := by
  let start := FiveInput.stoppedSeam distance
  have advance := (seam_geometry distance).1
  change longitudinal start.anchor = _ at advance
  dsimp only
  rw [evolve_configOr_until (quiet high) _ _ time (fun tick early p q liveP liveQ near => by
    have left := cut.rearBound tick p liveP
    rw [false_join high distance cut slots tick] at liveQ
    rcases Bool.or_eq_true_iff.mp liveQ with bypass | network
    · have beyond := (cut.bypassBounds tick q bypass).1
      unfold longitudinal at left beyond
      omega
    · have beyond := StoppedRelayNetwork.lower high start slots false tick q network
      unfold longitudinal at left beyond advance
      omega),false_join high distance cut slots time]

private theorem rear_clear (high : Bool) (distance : Nat) {payload : Bool}
    (cut : FiveInput.OutputCut high distance payload) (far : 128 ≤ distance) (t : Nat) :
    DiagonalBound (longitudinal (FiveInput.stoppedSeam distance).anchor-33) (evolve (rule high) t cut.rear) := by
  intro p live
  have behind := cut.rearBound t p live
  have advance := (seam_geometry distance).1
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
    rw [show duration slots+later = total from rfl,false_split high distance cut slots far total]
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
  · rw [cut.trueBypass rfl]
    exact StoppedRelayNetwork.output_joinBehind high start slots true cut.rear (rear_clear high distance cut far) later

private theorem noRetreat_handoff (high : Bool) (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool)
    (far : 128 ≤ distance) (cut : FiveInput.OutputCut high distance (a && b && c && fifth && fourth))
    (decoded : evolve (rule high) (49+4*distance) (FiveInput.initial distance fourth fifth a b c) =
      configOr cut.rear (configOr cut.bypass
        (if a && b && c && fifth && fourth then
          shift ((distance : Int),(distance : Int)) (finitePattern (FiveInput.outputPhase 0)) else emptyConfig))) :
    let start := FiveInput.stoppedSeam distance
    evolve (rule high) (49+4*distance) (FiveInput.stoppedInitial distance slots fourth fifth a b c) =
      configOr cut.rear (configOr cut.bypass (StoppedRelayNetwork.initial start slots (a && b && c && fifth && fourth))) := by
  let start := FiveInput.stoppedSeam distance
  have matchPhase : FiveInput.outputPhase 0 = (glider false).piece.cells := by decide +kernel
  rw [FiveInput.stopped_handoff high distance slots fourth fifth a b c far,decoded,matchPhase]
  funext p
  simp [start,FiveInput.stoppedSeam,StoppedRelayNetwork.initial,signal,configOr,emptyConfig,Bool.or_assoc] <;> rfl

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
  rw [evolve_add,noRetreat_handoff high distance slots fourth fifth a b c far cut decoded]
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
  obtain ⟨_,cut,_,_,_,decoded⟩ := FiveInput.retreatHandoff high distance fourth fifth a b c far present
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
  rw [FiveInput.stoppedInitial_nil]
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
      obtain ⟨off,cut,_,_,_,decoded⟩ := FiveInput.retreatHandoff high distance fourth fifth a b c far back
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

private theorem query_join (high : Bool) (distance : Nat) {payload : Bool}
    (cut : FiveInput.OutputCut high distance payload) (slots : List Slot) (far : 128 ≤ distance)
    (time : Nat) (rear front : Config) (rearRead : evolve (rule high) time cut.rear = rear)
    (bypassRead : evolve (rule high) time cut.bypass = if payload then emptyConfig else front) :
    let start := FiveInput.stoppedSeam distance
    evolve (rule high) time (configOr cut.rear (configOr cut.bypass (StoppedRelayNetwork.initial start slots payload))) =
      configOr (configOr rear (if payload then emptyConfig else front))
        (StoppedRelayNetwork.querySlots high start slots payload time) := by
  let start := FiveInput.stoppedSeam distance
  dsimp only
  cases payload with
  | false =>
    rw [false_split high distance cut slots far time,rearRead,bypassRead,StoppedRelayNetwork.querySlots_exact]
    funext p
    simp only [configOr,Bool.or_assoc,Bool.false_eq_true,if_false,start]
  | true =>
    rw [cut.trueBypass rfl]
    change evolve (rule high) time (configOr cut.rear (StoppedRelayNetwork.initial start slots true)) = _
    rw [StoppedRelayNetwork.joinBehind high start slots true cut.rear (rear_clear high distance cut far),rearRead]
    funext p
    simp [configOr,emptyConfig,start]

/-- Whole-plane point evaluator for the original source and stopped
    chain after their handoff. Flight uses translated phase data. The
    only replays are the bounded source collision and a local station. -/
def query (high : Bool) (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool) (time : Nat) : Config :=
  let input := inputIndex a b c
  let payload := a && b && c && fifth && fourth
  let source :=
    if FiveInput.hasRetreat fourth fifth a b c = true ∧ FiveInput.retreatDelay distance < time then
      let age := time-FiveInput.retreatDelay distance
      configOr (FiveInput.normalizedRetreatFrame high input fifth age) (FiveInput.westFrame high input fifth distance age)
    else
      configOr (FiveInput.rearFrame high input fifth distance time)
        (if payload then emptyConfig else FiveInput.frontFrame input fifth fourth distance time)
  configOr source (StoppedRelayNetwork.querySlots high (FiveInput.stoppedSeam distance) slots payload time)

theorem query_exact (high : Bool) (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool)
    (far : 128 ≤ distance) (time : Nat) :
    evolve (rule high) (49+4*distance+time) (FiveInput.stoppedInitial distance slots fourth fifth a b c) =
      query high distance slots fourth fifth a b c time := by
  let payload := a && b && c && fifth && fourth
  let start := FiveInput.stoppedSeam distance
  cases back : FiveInput.hasRetreat fourth fifth a b c with
  | false =>
    obtain ⟨cut,_,rear,bypass,decoded⟩ := FiveInput.outputCut_noRetreat_frames high distance fourth fifth a b c far back
    have seam := noRetreat_handoff high distance slots fourth fifth a b c far cut decoded
    have noCut : ¬ (FiveInput.hasRetreat fourth fifth a b c = true ∧ FiveInput.retreatDelay distance < time) := by simp [back]
    rw [evolve_add,seam,query]
    dsimp only
    simp only [if_neg noCut]
    change evolve (rule high) time (configOr cut.rear (configOr cut.bypass (StoppedRelayNetwork.initial start slots payload))) =
      configOr (configOr (FiveInput.rearFrame high (inputIndex a b c) fifth distance time)
        (if payload then emptyConfig else FiveInput.frontFrame (inputIndex a b c) fifth fourth distance time))
        (StoppedRelayNetwork.querySlots high start slots payload time)
    exact query_join high distance cut slots far time _ _ (rear time) (bypass time)
  | true =>
    obtain ⟨off,cut,rear,retreat,west,decoded⟩ := FiveInput.retreatHandoff high distance fourth fifth a b c far back
    rw [retreat_evolve high distance slots fourth fifth a b c far back time,
      evolve_add (rule high) _ time (FiveInput.initial distance fourth fifth a b c),decoded,
      StoppedRelayNetwork.querySlots_exact,query]
    dsimp only
    rw [off]
    by_cases early : time ≤ FiveInput.retreatDelay distance
    · have noCut : ¬ (FiveInput.hasRetreat fourth fifth a b c = true ∧ FiveInput.retreatDelay distance < time) := by omega
      rw [if_neg noCut,cut.before_normalize far time early,rear,retreat] <;> rfl
    · let age := time-FiveInput.retreatDelay distance
      have later : FiveInput.hasRetreat fourth fifth a b c = true ∧ FiveInput.retreatDelay distance < time :=
        ⟨back,by omega⟩
      have elapsed : time = FiveInput.retreatDelay distance+age := by dsimp [age]; omega
      have source := cut.after_normalize far age
      rw [← elapsed,FiveInput.normalizedRetreatFrame_exact,west] at source
      rw [if_pos later,source]

/-- With all source inputs present, only the rear source tracks remain
    outside the stopped protocol after the seam. -/
theorem fullInput_exact (high : Bool) (distance : Nat) (slots : List Slot) (far : 128 ≤ distance) (time : Nat) :
    evolve (rule high) (49+4*distance+time) (FiveInput.stoppedInitial distance slots true true true true true) =
      configOr (FiveInput.rearFrame high 7 true distance time)
        (evolve (rule high) time (StoppedRelayNetwork.initial (FiveInput.stoppedSeam distance) slots true)) := by
  rw [query_exact high distance slots true true true true true far time,query,
    ← StoppedRelayNetwork.querySlots_exact]
  have none : FiveInput.hasRetreat true true true true true = false := by decide +kernel
  funext p
  simp [none,inputIndex,configOr,emptyConfig]

/-- Whole-plane point query from generation zero, including all source,
    relay and retreat transients. -/
def queryAt (high : Bool) (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool) (time : Nat) : Config :=
  let seam := 49+4*distance
  if time < seam then FiveInput.preHandoffFrame high distance slots fourth fifth a b c time
  else query high distance slots fourth fifth a b c (time-seam)

theorem queryAt_exact (high : Bool) (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool)
    (far : 128 ≤ distance) (time : Nat) :
    evolve (rule high) time (FiveInput.stoppedInitial distance slots fourth fifth a b c) =
      queryAt high distance slots fourth fifth a b c time := by
  let seam := 49+4*distance
  by_cases early : time < seam
  · rw [queryAt,if_pos early]
    exact FiveInput.preHandoffFrame_exact high distance slots fourth fifth a b c far time (by omega)
  · rw [queryAt,if_neg early]
    have answer := query_exact high distance slots fourth fifth a b c far (time-seam)
    have elapsed : 49+4*distance+(time-seam) = time := by dsimp [seam] at early ⊢; omega
    rw [elapsed] at answer
    exact answer

/-- An entire chain has a phase-dependent source envelope and a depth
    reserve for its stations. Both envelopes are relative to its anchor. -/
def chainBand (high : Bool) (depth time : Nat) : TransverseBand :=
  let source := FiveInput.sourceBand high time
  ⟨min source.lo (-6*(depth : Int)-4),source.hi⟩

private theorem chainBand_source {high : Bool} {time depth : Nat} {p : Point}
    (source : (FiveInput.sourceBand high time).contains p) : (chainBand high depth time).contains p :=
  TransverseBand.weaken (Int.min_le_left _ _) (Int.le_refl _) source

private theorem chainBand_network {high : Bool} {time depth : Nat} {p : Point}
    (lower : -6*(depth : Int)-4 ≤ transverse p) (upper : transverse p ≤ -1) :
    (chainBand high depth time).contains p := by
  have top : (-1 : Int) ≤ (FiveInput.sourceCoreBand high).hi := by cases high <;> decide
  exact ⟨Int.le_trans (Int.min_le_right _ _) lower,
    Int.le_trans upper (Int.le_trans top (FiveInput.sourceBand.core_bounds high time).2)⟩

theorem evolution_band (high : Bool) (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool)
    (far : 128 ≤ distance) (time : Nat) :
    (chainBand high slots.length time).Bounded
      (evolve (rule high) time (FiveInput.stoppedInitial distance slots fourth fifth a b c)) := by
  let seam := 49+4*distance
  let start := FiveInput.stoppedSeam distance
  let input := inputIndex a b c
  intro p live
  rw [queryAt_exact high distance slots fourth fifth a b c far time,queryAt] at live
  by_cases sourcePrefix : time < seam
  · rw [if_pos sourcePrefix] at live
    have where_ := FiveInput.stoppedPrefix_band high distance slots fourth fifth a b c time (by omega) p live
    have lo := where_.1
    have hi := where_.2
    change min (FiveInput.sourceCoreBand high).lo (-6*(slots.length : Int)-4) ≤ transverse p at lo
    change transverse p ≤ (FiveInput.sourceCoreBand high).hi at hi
    have source := FiveInput.sourceBand.core_bounds high time
    have wider : (chainBand high slots.length time).lo ≤
        min (FiveInput.sourceCoreBand high).lo (-6*(slots.length : Int)-4) :=
      Int.le_min.mpr ⟨Int.le_trans (Int.min_le_left _ _) source.1,Int.min_le_right _ _⟩
    exact ⟨Int.le_trans wider lo,Int.le_trans hi source.2⟩
  · rw [if_neg sourcePrefix,query] at live
    let age := time-seam
    rcases Bool.or_eq_true_iff.mp live with source | network
    · apply chainBand_source
      change (if FiveInput.hasRetreat fourth fifth a b c = true ∧ FiveInput.retreatDelay distance < age then
          configOr (FiveInput.normalizedRetreatFrame high input fifth (age-FiveInput.retreatDelay distance))
            (FiveInput.westFrame high input fifth distance (age-FiveInput.retreatDelay distance))
        else configOr (FiveInput.rearFrame high input fifth distance age)
          (if a && b && c && fifth && fourth then emptyConfig else FiveInput.frontFrame input fifth fourth distance age)) p = true
        at source
      split at source
      · rename_i chosen
        let localAge := age-FiveInput.retreatDelay distance
        rcases Bool.or_eq_true_iff.mp source with collision | old
        · have align : time%8 = (1+localAge)%8 := by dsimp [localAge,age,seam,FiveInput.retreatDelay] at *; omega
          rw [FiveInput.sourceBand.clock_eq high align]
          change FiveInput.normalizedRetreatFrame high input fifth localAge p = true at collision
          rw [← FiveInput.normalizedRetreatFrame_exact] at collision
          exact FiveInput.normalizedRetreat_band high input fifth localAge p collision
        · exact FiveInput.sourceBand.of_core time (FiveInput.westFrame_band high input fifth distance localAge p old)
      · apply FiveInput.sourceBand.of_core time
        rcases Bool.or_eq_true_iff.mp source with old | front
        · exact FiveInput.rearFrame_band high input fifth distance age p old
        · split at front
          · cases front
          · exact FiveInput.frontFrame_band high input fifth fourth distance age p front
    · rw [← StoppedRelayNetwork.querySlots_exact] at network
      obtain ⟨lo,hi⟩ := StoppedRelayNetwork.evolution_band high start slots _ age p network
      have lane := (seam_geometry distance).2
      change transverse start.anchor = 0 at lane
      simp only [RepeatedGliderRelay.lowerBand,RepeatedGliderRelay.upperBand,lane,Int.zero_sub] at lo hi
      exact chainBand_network lo hi

def sourceAssignments : List (Bool × Bool × Bool × Bool × Bool) :=
  [false,true].flatMap fun fourth => [false,true].flatMap fun fifth =>
    [false,true].flatMap fun a => [false,true].flatMap fun b => [false,true].map fun c =>
      (fourth,fifth,a,b,c)

theorem supported_assignments : (sourceAssignments.filter (fun (fourth,fifth,a,b,c) =>
    !FiveInput.hasRetreat fourth fifth a b c)).length = 24 := by decide +kernel

end CVLab.FiveInputStoppedRelay
