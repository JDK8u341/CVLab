import CVLab.FiveInputGliderChain
import CVLab.ParallelRepeatedGliderRelay

namespace CVLab.FiveInputRelayComposition

open RepeatedGliderRelay
open GuardedGliderOutput

private abbrev rule := PlanarRaster.rasterRule

private theorem supported (high : Bool) : rule high = life ∨ rule high = highLife := by
  cases high
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem quiet (high : Bool) : rule high false 0 = false := by cases high <;> decide

private theorem vacuum (high : Bool) (t : Nat) : evolve (rule high) t emptyConfig = emptyConfig := by
  induction t with
  | zero => rfl
  | succ n ih => rw [evolve,ih,step_empty _ (quiet high)]

private theorem join_empty_left (x : Config) : configOr emptyConfig x = x := by
  funext p
  rfl

private theorem join_empty_right (x : Config) : configOr x emptyConfig = x := by
  funext p
  simp [configOr,emptyConfig]

private theorem join_comm (x y : Config) : configOr x y = configOr y x := by
  funext p
  exact Bool.or_comm _ _

def firstCut (distance : Nat) : Seam := ⟨(49+4*distance : Nat),(distance,distance)⟩

def initial (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool) : Config :=
  configOr (FiveInput.initial distance fourth fifth a b c) (controls (schedule (firstCut distance) slots) 0)

/-- Extending the slot list adds receivers at time zero, with the suffix
    positioned by the seam of the prefix. -/
theorem initial_append (distance : Nat) (first rest : List Slot) (fourth fifth a b c : Bool) :
    initial distance (first++rest) fourth fifth a b c =
      configOr (initial distance first fourth fifth a b c)
        (controls (schedule (finish (firstCut distance) first) rest) 0) := by
  have merge (left right : List Config) (p : Point) : overlay (left++right) p =
      (overlay left p || overlay right p) := by
    induction left with
    | nil => rfl
    | cons head tail ih =>
      change (head p || overlay (tail++right) p) = ((head p || overlay tail p) || overlay right p)
      rw [ih,Bool.or_assoc]
  funext p
  simp only [initial,schedule_append,controls,List.map_append,configOr]
  rw [merge,Bool.or_assoc]

private def joined {high : Bool} {distance : Nat} {payload : Bool}
    (cut : FiveInput.OutputCut high distance payload) (slots : List Slot) : Config :=
  configOr cut.rear (configOr cut.retreat (configOr cut.bypass
    (RepeatedGliderRelay.initial (firstCut distance) slots payload)))

private theorem signal_match : FiveInput.outputPhase 0 = (glider false).piece.cells := by decide +kernel

private theorem start_run (high : Bool) (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool) (far : 128 ≤ distance) :
    ∃ cut : FiveInput.OutputCut high distance (a && b && c && fifth && fourth),
      evolve (rule high) (49+4*distance) (initial distance slots fourth fifth a b c) = joined cut slots := by
  let start := firstCut distance
  let source := FiveInput.initial distance fourth fifth a b c
  let launchers := controls (schedule start slots) 0
  have apart (tick : Nat) (early : tick < 49+4*distance) :
      StencilSeparate (evolve (rule high) tick source) (evolve (rule high) tick launchers) := by
    intro p q liveP liveQ near
    have t := FiveInput.beforeOutputEast high distance fourth fifth a b c far tick (by omega) p liveP
    rw [show launchers = controls (schedule start slots) 0 from rfl,schedule_flight,Int.zero_add] at liveQ
    have front := launchers_east start slots tick q liveQ
    simp only [start,firstCut,Prod.fst,Int.natCast_add,Int.natCast_mul] at front
    omega
  obtain ⟨cut,decode⟩ := FiveInput.outputCut high distance fourth fifth a b c far
  refine ⟨cut,?_⟩
  change evolve (rule high) (49+4*distance) (configOr source launchers) = _
  rw [evolve_configOr_until (quiet high) _ _ _ apart,show source = FiveInput.initial distance fourth fifth a b c from rfl,
    decode,show launchers = controls (schedule start slots) 0 from rfl,schedule_flight,Int.zero_add,signal_match]
  funext p
  simp [joined,RepeatedGliderRelay.initial,firstCut,start,signal,configOr,Bool.or_assoc] <;> rfl

private theorem start_run_present (high : Bool) (distance : Nat) (slots : List Slot) (far : 128 ≤ distance) :
    ∃ rear : Config, (∀ t, DiagonalBound 13 (evolve (rule high) t rear)) ∧
      evolve (rule high) (49+4*distance) (initial distance slots true true true true true) =
        configOr rear (RepeatedGliderRelay.initial (firstCut distance) slots true) := by
  obtain ⟨cut,prepared⟩ := start_run high distance slots true true true true true far
  have noRetreat := cut.directions.resolve_right (by simp)
  have noBypass := cut.trueBypass rfl
  refine ⟨cut.rear,cut.rearBound,?_⟩
  rw [prepared]
  unfold joined
  simp only [noRetreat,noBypass,join_empty_left] <;> rfl

private theorem no_payload (distance : Nat) (slots : List Slot) :
    RepeatedGliderRelay.initial (firstCut distance) slots false =
      controls (schedule (firstCut distance) slots) (firstCut distance).clock := by
  funext p
  rfl

private theorem evolve_lateral (high : Bool) (left right : Config) (low highEdge : Int) (gap : low+4 ≤ highEdge)
    (behind : ∀ (tick : Nat) p, evolve (rule high) tick left p = true → transverse p ≤ low)
    (ahead : ∀ (tick : Nat) p, evolve (rule high) tick right p = true → highEdge ≤ transverse p) (time : Nat) :
    evolve (rule high) time (configOr left right) = configOr (evolve (rule high) time left) (evolve (rule high) time right) := by
  induction time with
  | zero => rfl
  | succ n ih =>
    rw [evolve,ih,GuardedGliderOutput.step_transverse (rule high) (supported high) _ _ low highEdge gap
      (behind n) (ahead n)]
    rfl

private theorem bypass_run (high : Bool) (distance : Nat) (payload : Bool) (cut : FiveInput.OutputCut high distance payload)
    (slots : List Slot) (ticks : Nat) :
    let core := RepeatedGliderRelay.initial (firstCut distance) slots payload
    evolve (rule high) ticks (configOr cut.bypass core) =
      configOr (evolve (rule high) ticks cut.bypass) (evolve (rule high) ticks core) := by
  dsimp only
  cases payload
  · have lower (t : Nat) (p : Point)
        (h : evolve (rule high) t cut.bypass p = true) : -2 ≤ transverse p :=
      (cut.bypassBounds t p h).2
    have upper (t : Nat) (p : Point)
        (h : evolve (rule high) t (RepeatedGliderRelay.initial (firstCut distance) slots false) p = true) : transverse p ≤ -6 := by
      rw [no_payload,schedule_flight] at h
      have line := (control_approach (firstCut distance) slots _ p h).2
      simpa [firstCut,transverse] using line
    let core := RepeatedGliderRelay.initial (firstCut distance) slots false
    change evolve (rule high) ticks (configOr cut.bypass core) = configOr (evolve (rule high) ticks cut.bypass) _
    rw [join_comm cut.bypass core,evolve_lateral high core cut.bypass (-6) (-2) (by decide) upper lower,
      join_comm (evolve (rule high) ticks core) (evolve (rule high) ticks cut.bypass)]
  · rw [cut.trueBypass rfl,join_empty_left,vacuum,join_empty_left]

private theorem front_run (high : Bool) (distance : Nat) (payload : Bool) (cut : FiveInput.OutputCut high distance payload)
    (slots : List Slot) (ticks : Nat) :
    let core := RepeatedGliderRelay.initial (firstCut distance) slots payload
    evolve (rule high) ticks (configOr cut.retreat (configOr cut.bypass core)) =
      configOr (evolve (rule high) ticks cut.retreat)
        (configOr (evolve (rule high) ticks cut.bypass) (evolve (rule high) ticks core)) := by
  dsimp only
  rcases cut.directions with empty | ⟨off,noBypass⟩
  · rw [empty,join_empty_left,vacuum,join_empty_left]
    exact bypass_run high distance payload cut slots ticks
  · rw [noBypass,join_empty_left,vacuum,join_empty_left]
    have pureControls : RepeatedGliderRelay.initial (firstCut distance) slots payload =
        controls (schedule (firstCut distance) slots) (firstCut distance).clock := by
      rw [off,no_payload]
    rw [pureControls]
    apply evolve_configOr_until (quiet high)
    intro n before p q liveP liveQ near
    have boundP := (cut.retreatBounds n p liveP).2
    rw [schedule_flight] at liveQ
    have boundQ := (control_approach (firstCut distance) slots _ q liveQ).1
    simp only [firstCut,longitudinal,Prod.fst,Prod.snd] at boundQ boundP
    omega

private def coast (slots : List Slot) : Nat := (slots.length+80)/2

private def regroup (slots : List Slot) : Nat := duration slots+coast slots

private def rearLevel (distance : Nat) (slots : List Slot) : Int :=
  longitudinal (finish (firstCut distance) slots).anchor-22-↑(coast slots/2)

private theorem components_run (high : Bool) (distance : Nat) (payload : Bool) (cut : FiveInput.OutputCut high distance payload)
    (slots : List Slot) (space : regroup slots+149 ≤ 4*distance) (time : Nat) (before : time ≤ regroup slots) :
    let core := RepeatedGliderRelay.initial (firstCut distance) slots payload
    evolve (rule high) time (joined cut slots) =
      configOr (evolve (rule high) time cut.rear)
        (configOr (evolve (rule high) time cut.retreat)
          (configOr (evolve (rule high) time cut.bypass) (evolve (rule high) time core))) := by
  dsimp only
  unfold joined
  rw [evolve_configOr_until (quiet high) _ _ _ (fun tick early p q P Q near => by
    have left := cut.rearBound tick p P
    rw [front_run high distance payload cut slots tick] at Q
    have right : 4*(distance : Int)-113 ≤ 2*longitudinal q+tick := by
      rcases Bool.or_eq_true_iff.mp Q with retreat | leading
      · have h := (cut.retreatBounds tick q retreat).1
        omega
      · rcases Bool.or_eq_true_iff.mp leading with bypass | chain
        · have h := (cut.bypassBounds tick q bypass).1
          omega
        · have h := flightLower high (firstCut distance) slots payload tick q chain
          simp only [firstCut,longitudinal,Prod.fst,Prod.snd] at h ⊢
          omega
    unfold longitudinal at left right
    omega),front_run high distance payload cut slots time]

private theorem terminal_longitudinal (distance : Nat) (slots : List Slot) :
    2*longitudinal (finish (firstCut distance) slots).anchor =
      4*(distance : Int)+(duration slots : Int)+(slots.length : Int) := by
  rw [finish_anchor,duration_exact]
  simp only [firstCut,longitudinal,add,Prod.fst,Prod.snd,Int.natCast_add,Int.natCast_mul]
  omega

private theorem excludes_bypass (high : Bool) (distance : Nat) (payload : Bool) (cut : FiveInput.OutputCut high distance payload)
    (slots : List Slot) (nonempty : slots ≠ []) (later time : Nat) (p : Point)
    (near : within 1 (probe (finish (firstCut distance) slots) later) p) :
    evolve (rule high) time cut.bypass p = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  have lane := (cut.bypassBounds time p live).2
  have port := (probe_geometry (firstCut distance) slots later p near).2
  have positive : 0 < slots.length := by cases slots <;> simp_all
  simp only [firstCut,transverse,Prod.fst,Prod.snd] at port lane
  omega

private theorem later_run (high : Bool) (distance : Nat) (slots : List Slot) (payload : Bool)
    (cut : FiveInput.OutputCut high distance payload) (term : Terminal high (firstCut distance) slots payload)
    (far : 128 ≤ distance) (space : regroup slots+149 ≤ 4*distance) (nonempty : slots ≠ []) (time : Nat) :
    let tail := configOr (evolve (rule high) (regroup slots) cut.rear)
      (configOr (evolve (rule high) (regroup slots) cut.retreat) (evolve (rule high) (coast slots) term.unused))
    DiagonalBound (rearLevel distance slots+↑((time+1)/2 : Nat)) (evolve (rule high) time tail) ∧
      evolve (rule high) (regroup slots+time) (joined cut slots) =
        configOr (evolve (rule high) time tail)
          (configOr (evolve (rule high) (regroup slots+time) cut.bypass)
            (evolve (rule high) (coast slots+time) term.lead)) := by
  let tail := configOr (evolve (rule high) (regroup slots) cut.rear)
    (configOr (evolve (rule high) (regroup slots) cut.retreat) (evolve (rule high) (coast slots) term.unused))
  let leading := configOr (evolve (rule high) (regroup slots) cut.bypass)
    (evolve (rule high) (coast slots) term.lead)
  have finish := terminal_longitudinal distance slots
  have enough : 71 ≤ duration slots := by
    cases slots
    · contradiction
    · simp only [duration]; omega
  have coastRoom : (slots.length : Int)+78 ≤ (coast slots : Int)+2*↑(coast slots/2) := by
    unfold coast
    omega
  have bound : DiagonalBound (rearLevel distance slots) tail := by
    intro p live
    unfold rearLevel
    rcases Bool.or_eq_true_iff.mp live with rear | moving
    · have cap := cut.rearBound (regroup slots) p rear
      unfold coast
      omega
    · rcases Bool.or_eq_true_iff.mp moving with ret | unused
      · have cap := (cut.retreatBounds (regroup slots) p ret).2
        unfold regroup at cap
        omega
      · have cap := term.unusedBound (coast slots) p unused
        omega
  have leading_exact (t : Nat) :
      evolve (rule high) t leading = configOr (evolve (rule high) (regroup slots+t) cut.bypass)
        (evolve (rule high) (coast slots+t) term.lead) := by
    unfold leading
    cases payload
    · rw [term.noLead rfl,vacuum,vacuum,join_empty_right,join_empty_right,evolve_add]
    · rw [cut.trueBypass rfl,vacuum,vacuum,join_empty_left,join_empty_left,evolve_add]
  have ready : evolve (rule high) (regroup slots) (joined cut slots) = configOr tail leading := by
    rw [components_run high distance payload cut slots space _ (Nat.le_refl _)]
    change configOr (evolve (rule high) _ cut.rear) (configOr (evolve (rule high) _ cut.retreat)
      (configOr (evolve (rule high) _ cut.bypass)
        (evolve (rule high) (duration slots+coast slots) (RepeatedGliderRelay.initial (firstCut distance) slots payload)))) = _
    rw [term.split (coast slots)]
    funext p
    simp [tail,leading,configOr,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
  refine ⟨bound.evolve (supported high) time,?_⟩
  rw [evolve_add,ready,evolve_configOr_diagonalFront (rule high) (supported high) bound time (fun tick early p live => by
    rw [leading_exact] at live
    unfold rearLevel
    rcases Bool.or_eq_true_iff.mp live with bypass | front
    · have cap := (cut.bypassBounds (regroup slots+tick) p bypass).1
      unfold regroup at cap
      omega
    · have cap := term.leadFlight (coast slots+tick) p front
      change 2*((distance : Int)+(distance : Int))+↑(duration slots)-38 ≤ 2*longitudinal p-↑(coast slots+tick) at cap
      omega),leading_exact]

private theorem joined_output (high : Bool) (distance : Nat) (slots : List Slot) (payload : Bool)
    (cut : FiveInput.OutputCut high distance payload) (far : 128 ≤ distance)
    (space : regroup slots+149 ≤ 4*distance) (nonempty : slots ≠ [])
    (later : Nat) :
    agreeWithin 1 (probe (finish (firstCut distance) slots) later)
      (evolve (rule high) (duration slots+later) (joined cut slots))
      (fun p => (payload && slots.all Slot.present) && orbit false (finish (firstCut distance) slots).anchor later p) := by
  intro p near
  have lower := (probe_geometry (firstCut distance) slots later p near).1
  have finish := terminal_longitudinal distance slots
  have bypass (t : Nat) : evolve (rule high) t cut.bypass p = false :=
    excludes_bypass high distance payload cut slots nonempty later t p near
  by_cases early : later ≤ coast slots
  · let time := duration slots+later
    have valid : time ≤ regroup slots := by unfold time regroup; omega
    rw [components_run high distance payload cut slots space time valid]
    have old : evolve (rule high) time cut.rear p = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      have bound := cut.rearBound time p hit
      omega
    have ret : evolve (rule high) time cut.retreat p = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      have bound := (cut.retreatBounds time p hit).2
      omega
    simp only [configOr,old,ret,bypass time,Bool.false_or]
    exact output high (firstCut distance) slots payload later p near
  · let age := later-coast slots
    have elapsed : later = coast slots+age := by dsimp [age]; omega
    have time : duration slots+later = regroup slots+age := by unfold regroup; omega
    obtain ⟨term⟩ := terminalCut high (firstCut distance) slots payload
    have late := later_run high distance slots payload cut term far space nonempty age
    dsimp only at late
    rw [time,late.2]
    have gone : evolve (rule high) age
        (configOr (evolve (rule high) (regroup slots) cut.rear)
          (configOr (evolve (rule high) (regroup slots) cut.retreat) (evolve (rule high) (coast slots) term.unused))) p = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      have bound := late.1 p hit
      unfold rearLevel at bound
      omega
    simp only [configOr,gone,bypass (regroup slots+age),Bool.false_or]
    rw [← elapsed]
    exact term.read later p near

/-- The return flight only needs a wait depending on the number of slots.
    The port remains exact after the wait, even if return traffic collides. -/
theorem output_of_room (high : Bool) (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool)
    (far : 128 ≤ distance) (space : duration slots+(slots.length+80)/2+149 ≤ 4*distance)
    (nonempty : slots ≠ []) (later : Nat) :
    agreeWithin 1 (probe (finish (firstCut distance) slots) later)
      (evolve (rule high) (49+4*distance+(duration slots+later)) (initial distance slots fourth fifth a b c))
      (fun p => ((a && b && c && fifth && fourth) && slots.all Slot.present) &&
        orbit false (finish (firstCut distance) slots).anchor later p) := by
  obtain ⟨cut,prepared⟩ := start_run high distance slots fourth fifth a b c far
  rw [evolve_add,prepared]
  exact joined_output high distance slots _ cut far space nonempty later

/-- The original distance bound also gives a permanent port. -/
theorem output (high : Bool) (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool)
    (space : 128+duration slots ≤ distance) (nonempty : slots ≠ []) (later : Nat) :
    agreeWithin 1 (probe (finish (firstCut distance) slots) later)
      (evolve (rule high) (49+4*distance+(duration slots+later)) (initial distance slots fourth fifth a b c))
      (fun p => ((a && b && c && fifth && fourth) && slots.all Slot.present) &&
        orbit false (finish (firstCut distance) slots).anchor later p) := by
  apply output_of_room high distance slots fourth fifth a b c (by omega) _ nonempty later
  have size := duration_exact slots
  omega

/-- The all-present branch can use the original distance at any depth. -/
theorem output_all_present (high : Bool) (distance : Nat) (slots : List Slot)
    (far : 128 ≤ distance) (present : slots.all Slot.present = true) (later : Nat) :
    agreeWithin 1 (probe (finish (firstCut distance) slots) later)
      (evolve (rule high) (49+4*distance+(duration slots+later)) (initial distance slots true true true true true))
      (orbit false (finish (firstCut distance) slots).anchor later) := by
  obtain ⟨rear,bounded,prepared⟩ := start_run_present high distance slots far
  have diagonalGap : 13+59 ≤ longitudinal (firstCut distance).anchor := by
    change 13+59 ≤ (distance : Int)+(distance : Int)
    omega
  rw [evolve_add,prepared,
    allPresent_joinBehind high (firstCut distance) slots present rear 13 (bounded 0) diagonalGap]
  intro p near
  have noRear : evolve (rule high) (duration slots+later) rear p = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have lower := (probe_geometry (firstCut distance) slots later p near).1
    have upper := bounded _ p live
    have finish := terminal_longitudinal distance slots
    omega
  have value := RepeatedGliderRelay.output high (firstCut distance) slots true later p near
  simpa only [configOr,noRear,Bool.false_or,present,Bool.true_and] using value

/-- A successful prefix increases the longitudinal reserve available to
    an unrestricted suffix. Both parts are laid out at generation zero. -/
theorem output_after_prefix (high : Bool) (distance : Nat) (first rest : List Slot)
    (far : 128 ≤ distance) (present : first.all Slot.present = true)
    (room : duration rest+(rest.length+6)/2+73 ≤ 4*distance+duration first+first.length)
    (later : Nat) :
    agreeWithin 1 (probe (finish (firstCut distance) (first++rest)) later)
      (evolve (rule high) (49+4*distance+(duration first+(duration rest+later)))
        (initial distance (first++rest) true true true true true))
      (fun p => rest.all Slot.present && orbit false (finish (firstCut distance) (first++rest)).anchor later p) := by
  let start := firstCut distance
  let middle := finish start first
  obtain ⟨rear,bounded,prepared⟩ := start_run_present high distance (first++rest) far
  have gap : 13+59 ≤ longitudinal start.anchor := by
    change 13+59 ≤ (distance : Int)+(distance : Int)
    omega
  have enrolled := presentPrefix_joinBehind high start first rest present rear 13 (bounded 0) gap
  have remaining (t : Nat) : DiagonalBound 13 (evolve (rule high) t (evolve (rule high) (duration first) rear)) := by
    rw [← evolve_add]
    exact bounded _
  have roomAhead : (duration rest : Int)+↑((rest.length+6)/2 : Nat)+47 ≤ 2*longitudinal middle.anchor-2*13 := by
    have advance := terminal_longitudinal distance first
    change 2*longitudinal middle.anchor = _ at advance
    omega
  rw [evolve_add,prepared,evolve_add,enrolled,finish_append]
  simpa only [Bool.true_and] using
    output_joinBehind high middle rest true (evolve (rule high) (duration first) rear) 13 remaining roomAhead later

/-- A fixed-distance family with arbitrarily many freely selected slots.
    An enabled prefix with the same timings supplies the required reserve. -/
theorem output_fixed_distance (high : Bool) (rest : List Slot) (later : Nat) :
    let first := rest.map (fun slot => {slot with present := true})
    agreeWithin 1 (probe (finish (firstCut 128) (first++rest)) later)
      (evolve (rule high) (561+(2*duration rest+later)) (initial 128 (first++rest) true true true true true))
      (fun p => rest.all Slot.present && orbit false (finish (firstCut 128) (first++rest)).anchor later p) := by
  dsimp only
  let first := rest.map (fun slot => {slot with present := true})
  have size : first.length = rest.length := by simp [first]
  have present : first.all Slot.present = true := by
    simp [first,List.all_eq_true]
  have same : duration first = duration rest := by
    rw [duration_exact,duration_exact,size]
    simp [first,List.map_map,Function.comp_def]
  have room : duration rest+(rest.length+6)/2+73 ≤ 4*128+duration first+first.length := by rw [same,size]; omega
  have read := output_after_prefix high 128 first rest (by decide) present room later
  rw [same,show duration rest+(duration rest+later) = 2*duration rest+later by omega] at read
  exact read

theorem marker_and (high : Bool) (distance : Nat) (slots : List Slot) (fourth fifth a b c : Bool)
    (space : 128+duration slots ≤ distance) (nonempty : slots ≠ []) (cycles : Nat) :
    evolve (rule high) (49+4*distance+(duration slots+4*cycles)) (initial distance slots fourth fifth a b c)
        (marker (finish (firstCut distance) slots) cycles) =
      ((a && b && c && fifth && fourth) && slots.all Slot.present) := by
  let start := firstCut distance
  let tip := finish start slots
  let payload := a && b && c && fifth && fourth
  have nearby : within 1 (probe tip (4*cycles)) (marker tip cycles) := by
    have div : 4*cycles/4 = cycles := by omega
    have mod : 4*cycles%4 = 0 := by omega
    unfold probe RepeatedGliderRelay.marker
    rw [div,mod,if_pos (by decide : 0 < 2)]
    simp only [add,Prod.fst,Prod.snd]
    omega
  have physical := output high distance slots fourth fifth a b c space nonempty (4*cycles) _ nearby
  have clean := RepeatedGliderRelay.output high start slots payload (4*cycles) _ nearby
  exact physical.trans (clean.symm.trans (RepeatedGliderRelay.marker_and high start slots payload cycles))

/-- The first five inputs keep their original positions. All remaining
    inputs have adjacent relay stages, with zero extra waiting. -/
def adjacentSlots (n : Nat) (bits : Fin (n+6) → Bool) : List Slot :=
  (List.finRange (n+1)).map fun i => ⟨0,bits ⟨i.val+5,by omega⟩⟩

def readAdjacent (high : Bool) (n : Nat) (bits : Fin (n+6) → Bool) : Bool :=
  let slots := adjacentSlots n bits
  let distance := 128+71*(n+1)
  evolve (rule high) (49+4*distance+71*(n+1))
    (initial distance slots (bits 4) (bits 3) (bits 0) (bits 1) (bits 2))
    (marker (finish (firstCut distance) slots) 0)

theorem readAdjacent_exact (high : Bool) (n : Nat) (bits : Fin (n+6) → Bool) :
    readAdjacent high n bits = (List.finRange (n+6)).all bits := by
  let slots := adjacentSlots n bits
  let distance := 128+71*(n+1)
  have gaps : (slots.map Slot.gap).sum = 0 := by
    have zeros (indices : List (Fin (n+1))) : (indices.map (fun _ => (0 : Nat))).sum = 0 := by
      induction indices with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    simpa [slots,adjacentSlots,List.map_map,Function.comp_def] using zeros (List.finRange (n+1))
  have size : slots.length = n+1 := by simp [slots,adjacentSlots]
  have elapsed : duration slots = 71*(n+1) := by rw [duration_exact,gaps,size]; omega
  have nonempty : slots ≠ [] := by
    intro h
    rw [h] at size
    simp at size
  have observed := marker_and high distance slots (bits 4) (bits 3) (bits 0) (bits 1) (bits 2)
    (by simp [elapsed,distance]) nonempty 0
  rw [elapsed,Nat.mul_zero,Nat.add_zero] at observed
  unfold readAdjacent
  rw [observed]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff,List.all_eq_true,slots,adjacentSlots,List.all_map,Function.comp_def]
  constructor
  · rintro ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,tail⟩ i _
    by_cases small : i.val < 5
    · have value : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
        simp only [Fin.ext_iff]
        change i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4
        omega
      rcases value with rfl | rfl | rfl | rfl | rfl <;> assumption
    · let j : Fin (n+1) := ⟨i.val-5,by omega⟩
      have matchIndex : (⟨j.val+5,by omega⟩ : Fin (n+6)) = i := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [← matchIndex]
      exact tail j (List.mem_ofFn.mpr ⟨j,rfl⟩)
  · intro everything
    have any (i : Fin (n+6)) : bits i = true := everything i (List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact ⟨⟨⟨⟨⟨any 0,any 1⟩,any 2⟩,any 3⟩,any 4⟩,fun _ _ => any _⟩

private theorem readAdjacent_compare (high : Bool) (n : Nat) :
    readAdjacent high n = RepeatedGliderRelay.readAdjacent high (n+5) := by
  funext bits
  rw [readAdjacent_exact,RepeatedGliderRelay.readAdjacent_exact]

/-- No sum of terms inspecting at most `n+5` inputs expresses this physical read. -/
theorem readAdjacent_degree (high : Bool) (n : Nat) : ¬ SlotDegree (n+5) (readAdjacent high n) := by
  rw [readAdjacent_compare]
  exact RepeatedGliderRelay.readAdjacent_degree high (n+5)

/-- The verified conjunction solver also decides the hybrid layout for
    independent restrictions on all five source bits and all receivers. -/
theorem synthesize_sound (high : Bool) {n : Nat} (allowed : Fin (n+6) → Bool → Bool) (target : Bool)
    {bits : Fin (n+6) → Bool} (returned : synthesize (n := n+5) allowed target = some bits) :
    (∀ i, allowed i (bits i) = true) ∧ readAdjacent high n bits = target := by
  rw [readAdjacent_compare]
  exact RepeatedGliderRelay.synthesize_sound high allowed target returned

theorem synthesize_complete (high : Bool) {n : Nat} (allowed : Fin (n+6) → Bool → Bool) (target : Bool)
    {bits : Fin (n+6) → Bool} (legal : ∀ i, allowed i (bits i) = true)
    (answer : readAdjacent high n bits = target) : (synthesize (n := n+5) allowed target).isSome = true := by
  rw [readAdjacent_compare] at answer
  exact RepeatedGliderRelay.synthesize_complete high allowed target legal answer

end CVLab.FiveInputRelayComposition
