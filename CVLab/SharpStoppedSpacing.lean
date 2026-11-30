import CVLab.ParallelStoppedChains

namespace CVLab.ParallelStoppedChains

open GuardedGliderOutput RepeatedGliderRelay ParallelFiveInputSources RelayReturnStop

private abbrev rule := PlanarRaster.rasterRule

private def diagonal (n : Int) : Point := (n,n)

private def zeroWaitSlot (distance : Nat) (far : 128 ≤ distance) (anchor : Point) (depth : Nat) : ChainSlot :=
  ⟨⟨anchor,distance,far⟩,List.replicate depth 0⟩

private def uniformFill (slot : ChainSlot) (source : SourceInputs) (present : Bool) : ChainInputs slot :=
  ⟨source,fun _ => present⟩

private def uniformStations (depth : Nat) (present : Bool) : List Slot :=
  List.replicate depth ⟨0,present⟩

private theorem uniform_seed (distance : Nat) (far : 128 ≤ distance) (anchor : Point) (depth : Nat)
    (source : SourceInputs) (present : Bool) :
    (zeroWaitSlot distance far anchor depth).seed (uniformFill _ source present) =
      shift anchor (FiveInput.stoppedInitial distance (uniformStations depth present)
        source.fourth source.fifth source.a source.b source.c) := by
  have stations : (zeroWaitSlot distance far anchor depth).stations (uniformFill _ source present) =
      uniformStations depth present := by
    apply List.ext_getElem
    · simp [zeroWaitSlot,uniformStations]
    · intro i hi hj
      simp [ChainSlot.stations,zeroWaitSlot,uniformFill,uniformStations]
  unfold ChainSlot.seed
  rw [stations]
  rfl

private theorem uniform_size (distance : Nat) (far : 128 ≤ distance) (anchor : Point) (depth : Nat) :
    (zeroWaitSlot distance far anchor depth).waits.length = depth := by simp [zeroWaitSlot]

private theorem uniform_on (depth : Nat) : (uniformStations depth true).all Slot.present = true := by
  apply List.all_eq_true.mpr
  intro slot present
  have same := (List.mem_replicate.mp present).2
  rw [same]

private theorem uniform_off (depth : Nat) : (uniformStations depth false).all (fun slot => !slot.present) = true := by
  apply List.all_eq_true.mpr
  intro slot present
  have same := (List.mem_replicate.mp present).2
  rw [same]
  rfl

private theorem uniform_succ (depth : Nat) :
    uniformStations (depth+1) true = uniformStations depth true ++ [⟨0,true⟩] := by
  simp only [uniformStations,List.replicate_succ',List.replicate_zero]

private theorem uniform_duration (depth : Nat) (present : Bool) :
    duration (uniformStations depth present) = 71*depth := by
  rw [duration_exact]
  simp [uniformStations,Slot.gap]

private def tip (depth : Nat) : Point := (128+15*(depth : Int),128+21*(depth : Int))

private theorem uniform_tip (depth : Nat) (present : Bool) :
    (finish (FiveInput.stoppedSeam 128) (uniformStations depth present)).anchor = tip depth := by
  rw [finish_anchor]
  simp [uniformStations,Slot.gap,FiveInput.stoppedSeam,tip,add]

private def full : SourceInputs := ⟨true,true,true,true,true⟩
private def lifeReturn : SourceInputs := ⟨true,true,false,true,true⟩
private def onlyReceiver : SourceInputs := ⟨true,false,false,false,false⟩

private theorem union_mixes (r : Rule) (a b beforeA beforeB afterA afterB : Config) (clock : Nat) (p : Point)
    (viewA : agreeWithin 1 p (evolve r clock a) beforeA)
    (viewB : agreeWithin 1 p (evolve r clock b) beforeB)
    (readA : evolve r (clock+1) a p = afterA p) (readB : evolve r (clock+1) b p = afterB p)
    (mixed : step r (configOr beforeA beforeB) p = true ∧ afterA p = false ∧ afterB p = false) :
    ¬ ∀ time, evolve r time (configOr a b) = configOr (evolve r time a) (evolve r time b) := by
  intro independent
  have joined : agreeWithin 1 p (configOr (evolve r clock a) (evolve r clock b)) (configOr beforeA beforeB) := by
    intro q near
    simp only [configOr,viewA q near,viewB q near]
  have next := congrFun (independent (clock+1)) p
  change step r (evolve r clock (configOr a b)) p = (evolve r (clock+1) a p || evolve r (clock+1) b p) at next
  rw [independent clock,step_local r joined,mixed.1,readA,readB,mixed.2.1,mixed.2.2] at next
  cases next

private theorem forward_normal (anchor base : Point) (age offset : Nat) :
    shift (sub base (add anchor (diagonal (age/4 : Nat)))) (orbit false anchor ((age+offset : Nat) : Int)) =
      orbit false base ((age%4+offset : Nat) : Int) := by
  unfold orbit
  have cycles : (((age+offset : Nat) : Int)/4) = (age/4 : Nat)+(((age%4+offset : Nat) : Int)/4) := by omega
  have phase : (((age+offset : Nat) : Int)%4).toNat = (((age%4+offset : Nat) : Int)%4).toNat := by omega
  rw [← shift_add,phase]
  apply congrArg (fun loc => shift loc (finitePattern ((glider false).phaseCells (((age%4+offset : Nat) : Int)%4).toNat)))
  change add (sub base (add anchor (diagonal (age/4 : Nat))))
      (add anchor (diagonal (1*(((age+offset : Nat) : Int)/4)))) =
    add base (diagonal (1*(((age%4+offset : Nat) : Int)/4)))
  rw [cycles]
  apply Prod.ext <;> simp only [add,sub,diagonal,Prod.fst,Prod.snd,Int.one_mul] <;> omega

private def lifeBase : Point := (29,-13)
private def lifeProbe : Point := (18,-18)
private def leftLifeDistance (depth : Nat) : Nat := 128+9*depth
private def lifeClock (depth : Nat) : Nat := 1152+72*depth
private def flightAge (depth : Nat) : Nat := 591+depth
private def lifeAnchor (depth : Nat) : Point :=
  sub lifeBase (add (tip depth) (diagonal (flightAge depth/4 : Nat)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 300000000 in
private theorem lifeMix : ∀ phase : Fin 4,
    step life (configOr (FiveInput.normalizedRetreatFrame false 3 true 239)
      (orbit false lifeBase (phase.val : Int))) lifeProbe = true ∧
    FiveInput.normalizedRetreatFrame false 3 true 240 lifeProbe = false ∧
    orbit false lifeBase (((phase.val+1 : Nat) : Int)) lifeProbe = false := by
  decide +kernel

private theorem lifeLeft_read (depth age : Nat) (p : Point) (near : within 1 lifeProbe p) :
    evolve life (lifeClock depth+age)
      ((zeroWaitSlot (leftLifeDistance depth) (by unfold leftLifeDistance; omega) (0,0) 0).seed
        (uniformFill _ lifeReturn false)) p =
      FiveInput.normalizedRetreatFrame false 3 true (239+age) p := by
  let distance := leftLifeDistance depth
  have far : 128 ≤ distance := by unfold distance leftLifeDistance; omega
  rw [uniform_seed]
  change evolve life (lifeClock depth+age) (shift (0,0) (FiveInput.stoppedInitial distance [] true true false true true)) p = _
  rw [evolve_shift,FiveInput.stoppedInitial_nil]
  have noShift : sub p (0,0) = p := by cases p; simp [sub]
  change evolve life (lifeClock depth+age) (FiveInput.initial distance true true false true true) (sub p (0,0)) = _
  have time : lifeClock depth+age = 49+4*distance+(FiveInput.retreatDelay distance+(239+age)) := by
    unfold lifeClock distance leftLifeDistance FiveInput.retreatDelay
    omega
  rw [noShift,time]
  apply FiveInput.return011Frame distance (239+age) far p
  unfold lifeProbe at near
  omega

private theorem lifeRight_read (depth offset : Nat) (p : Point) (near : within 1 lifeProbe p) :
    evolve life (lifeClock depth+offset)
      ((zeroWaitSlot 128 (by decide) (lifeAnchor depth) depth).seed (uniformFill _ full true)) p =
      orbit false lifeBase (((flightAge depth%4+offset : Nat) : Int)) p := by
  let waits := uniformStations depth true
  let start := FiveInput.stoppedSeam 128
  let frame := (finish start waits).anchor
  let age := flightAge depth
  let anchor := lifeAnchor depth
  let localPoint := sub p anchor
  let elapsed := duration waits+(age+offset)
  have atClock : lifeClock depth+offset = 49+4*128+elapsed := by
    unfold lifeClock elapsed age flightAge
    rw [uniform_duration]
    omega
  rw [uniform_seed,atClock,evolve_shift]
  change shift anchor (evolve life (49+4*128+elapsed)
    (FiveInput.stoppedInitial 128 waits true true true true true)) p = _
  have h := FiveInputStoppedRelay.fullInput_exact false 128 waits (by decide) elapsed
  change evolve life (49+4*128+elapsed) (FiveInput.stoppedInitial 128 waits true true true true true) =
    configOr (FiveInput.rearFrame false 7 true 128 elapsed)
      (evolve life elapsed (StoppedRelayNetwork.initial start waits true)) at h
  rw [h]
  have passed := StoppedRelayNetwork.terminal_exact false start waits (uniform_on depth) (age+offset)
  change evolve life elapsed (StoppedRelayNetwork.initial start waits true) =
    configOr (StoppedRelayNetwork.stops start waits) (orbit false frame (((age+offset : Nat) : Int))) at passed
  rw [passed]
  have endPoint : frame = tip depth := uniform_tip depth true
  have ahead : longitudinal frame-58 < longitudinal localPoint ∧ 13 < longitudinal localPoint := by
    unfold localPoint anchor lifeAnchor lifeBase at *
    rw [endPoint]
    unfold lifeProbe at near
    simp only [longitudinal,tip,sub,add,diagonal,Prod.fst,Prod.snd]
    omega
  have noRear : FiveInput.rearFrame false 7 true 128 elapsed localPoint = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have p := FiveInput.rearFrame_longitudinal false 7 true 128 elapsed localPoint live
    omega
  have noStops : StoppedRelayNetwork.stops start waits localPoint = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have band := StoppedRelayNetwork.stops_behind_finish start waits localPoint live
    change longitudinal localPoint ≤ longitudinal frame-58 at band
    omega
  change (FiveInput.rearFrame false 7 true 128 elapsed localPoint ||
    (StoppedRelayNetwork.stops start waits localPoint || orbit false frame ((age+offset : Nat) : Int) localPoint)) = _
  simp only [noRear,noStops,Bool.false_or]
  have flight := congrFun (forward_normal (tip depth) lifeBase age offset) p
  rw [endPoint]
  exact flight

private theorem life_deep_fails (depth stride : Nat) (narrow : stride < 6*depth+43) :
    ¬ GuaranteesDepthStride false depth stride := by
  intro certified
  let left := zeroWaitSlot (leftLifeDistance depth) (by unfold leftLifeDistance; omega) (0,0) 0
  let right := zeroWaitSlot 128 (by decide) (lifeAnchor depth) depth
  let a := uniformFill left lifeReturn false
  let b := uniformFill right full true
  have gap : transverse left.source.anchor+(stride : Int) ≤ transverse right.source.anchor := by
    simp only [left,right,zeroWaitSlot,lifeAnchor,lifeBase,tip,diagonal,transverse,sub,add,Prod.fst,Prod.snd]
    omega
  have independent := certified left right a b (uniform_size _ _ _ _) gap
  let phase : Fin 4 := ⟨flightAge depth%4,by omega⟩
  have exactMix := lifeMix phase
  apply union_mixes life (left.seed a) (right.seed b) _ _ _ _ (lifeClock depth) lifeProbe
    (fun p near => by simpa only [Nat.add_zero] using lifeLeft_read depth 0 p near)
    (fun p near => by simpa only [Nat.add_zero] using lifeRight_read depth 0 p near)
    (lifeLeft_read depth 1 lifeProbe (by decide)) (lifeRight_read depth 1 lifeProbe (by decide))
    exactMix
  exact independent

private def highClock (passedCount : Nat) : Nat := 627+71*passedCount

private def contactShift (phase : Nat) : Point :=
  if phase = 0 then (8,-11) else (7,-12)

private def contactProbe (phase : Nat) : Point :=
  if phase = 0 then (10,3) else if phase = 1 then (10,2) else (9,2)

private def highDistance (passedCount : Nat) : Nat := 512+71*passedCount

private def receiverAnchor (passedCount : Nat) : Point :=
  diagonal ((highClock passedCount/4 : Nat)-(2*(highDistance passedCount : Int)-6))

private def contactAnchor (passedCount : Nat) : Point :=
  sub (contactShift (highClock passedCount%4)) (tip passedCount)

private def receiverSlice (phase offset : Nat) : Config :=
  shift (diagonal (-(↑((phase+offset)/4) : Int)))
    (finitePattern (ReturnRelay.receiverTravel.phaseCells ((phase+offset)%4)))

private def contactSlice (phase offset : Nat) : Config :=
  shift (contactShift phase) (contactProgramFrame true true false (66+offset))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem highMix : ∀ phase : Fin 4,
    step highLife (configOr (receiverSlice phase 0) (contactSlice phase 0)) (contactProbe phase) = true ∧
      receiverSlice phase 1 (contactProbe phase) = false ∧
      contactSlice phase 1 (contactProbe phase) = false := by
  decide +kernel

private theorem highLeft_read (passedCount offset : Nat) (localTime : offset ≤ 1) (p : Point)
    (near : within 1 (contactProbe (highClock passedCount%4)) p) :
    evolve highLife (highClock passedCount+offset)
      ((zeroWaitSlot (highDistance passedCount) (by unfold highDistance; omega) (receiverAnchor passedCount) 0).seed
        (uniformFill _ onlyReceiver false)) p =
      receiverSlice (highClock passedCount%4) offset p := by
  let d := highDistance passedCount
  let t := highClock passedCount
  let anchor := receiverAnchor passedCount
  rw [uniform_seed]
  change evolve highLife (t+offset) (shift anchor (FiveInput.stoppedInitial d [] true false false false false)) p = _
  rw [evolve_shift,FiveInput.stoppedInitial_nil]
  have early : t+offset ≤ cutTime d := by
    unfold t d highClock highDistance cutTime
    omega
  have nearX : 0 ≤ p.1 := by
    unfold contactProbe at near
    split at near
    · omega
    · split at near <;> omega
  have clear : (d : Int) < (sub p anchor).1 := by
    unfold anchor receiverAnchor diagonal sub
    simp only [Prod.fst]
    unfold d highDistance highClock
    omega
  have read := FiveInput.receiverRead_ahead true d true false false false false
    (by unfold d highDistance; omega) (t+offset) early (sub p anchor) clear
  change evolve highLife (t+offset) (FiveInput.initial d true false false false false) (sub p anchor) = _
  change evolve highLife (t+offset) (FiveInput.initial d true false false false false) (sub p anchor) = _ at read
  rw [read]
  have cycles : (↑((t+offset)/4) : Int) = (t/4 : Nat)+((t%4+offset)/4 : Nat) := by omega
  have phase : (t+offset)%4 = (t%4+offset)%4 := by omega
  change shift (diagonal (2*(d : Int)-6-((t+offset)/4 : Nat)))
      (finitePattern (ReturnRelay.receiverTravel.phaseCells ((t+offset)%4))) (sub p anchor) =
    receiverSlice (t%4) offset p
  rw [phase,receiverSlice]
  have same : sub (sub p anchor) (diagonal (2*(d : Int)-6-((t+offset)/4 : Nat))) =
      sub p (diagonal (-(↑((t%4+offset)/4) : Int))) := by
    rw [cycles]
    change sub (sub p (diagonal ((t/4 : Nat)-(2*(d : Int)-6))))
        (diagonal (2*(d : Int)-6-((t/4 : Nat)+((t%4+offset)/4 : Nat)))) =
      sub p (diagonal (-(↑((t%4+offset)/4) : Int)))
    apply Prod.ext <;> simp only [sub,diagonal,Prod.fst,Prod.snd] <;> omega
  simp only [shift,same]

private theorem highRight_read (passedCount offset : Nat) (localTime : offset ≤ 1) (p : Point)
    (near : within 1 (contactProbe (highClock passedCount%4)) p) :
    evolve highLife (highClock passedCount+offset)
      ((zeroWaitSlot 128 (by decide) (contactAnchor passedCount) (passedCount+1)).seed (uniformFill _ full true)) p =
      contactSlice (highClock passedCount%4) offset p := by
  let passed := uniformStations passedCount true
  let start := FiveInput.stoppedSeam 128
  let frame := (finish start passed).anchor
  let anchor := contactAnchor passedCount
  let localPoint := sub p anchor
  let elapsed := duration passed+(66+offset)
  have atClock : highClock passedCount+offset = 49+4*128+elapsed := by
    unfold highClock elapsed
    rw [uniform_duration]
    omega
  rw [uniform_seed,atClock,evolve_shift]
  change shift anchor (evolve highLife (49+4*128+elapsed)
    (FiveInput.stoppedInitial 128 (uniformStations (passedCount+1) true) true true true true true)) p = _
  rw [uniform_succ]
  have h := FiveInputStoppedRelay.fullInput_exact true 128 (passed++[⟨0,true⟩]) (by decide) elapsed
  change evolve highLife (49+4*128+elapsed) (FiveInput.stoppedInitial 128 (passed++[⟨0,true⟩]) true true true true true) =
    configOr (FiveInput.rearFrame true 7 true 128 elapsed)
      (evolve highLife elapsed (StoppedRelayNetwork.initial start (passed++[⟨0,true⟩]) true)) at h
  rw [h]
  have contact := StoppedRelayNetwork.lastContact_exact true start passed (uniform_on passedCount) (66+offset) (by omega)
  change evolve highLife elapsed (StoppedRelayNetwork.initial start (passed++[⟨0,true⟩]) true) =
    configOr (StoppedRelayNetwork.stops start passed) (shift frame (contactProgramFrame true true false (66+offset))) at contact
  rw [contact]
  have endPoint : frame = tip passedCount := uniform_tip passedCount true
  have nearLong : 0 ≤ longitudinal p := by
    unfold contactProbe at near
    split at near
    · unfold longitudinal; omega
    · split at near <;> unfold longitudinal <;> omega
  have deltaLong : longitudinal (contactShift (highClock passedCount%4)) ≤ 0 := by
    unfold contactShift
    split <;> decide
  have ahead : longitudinal frame-58 < longitudinal localPoint ∧ 13 < longitudinal localPoint := by
    unfold localPoint anchor contactAnchor
    rw [endPoint]
    unfold longitudinal at nearLong deltaLong
    simp only [longitudinal,tip,sub,Prod.fst,Prod.snd] at *
    omega
  have noRear : FiveInput.rearFrame true 7 true 128 elapsed localPoint = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have point := FiveInput.rearFrame_longitudinal true 7 true 128 elapsed localPoint live
    omega
  have noStops : StoppedRelayNetwork.stops start passed localPoint = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have point := StoppedRelayNetwork.stops_behind_finish start passed localPoint live
    change longitudinal localPoint ≤ longitudinal frame-58 at point
    omega
  change (FiveInput.rearFrame true 7 true 128 elapsed localPoint ||
      (StoppedRelayNetwork.stops start passed localPoint || contactProgramFrame true true false (66+offset) (sub localPoint frame))) = _
  simp only [noRear,noStops,Bool.false_or]
  have same : sub localPoint frame = sub p (contactShift (highClock passedCount%4)) := by
    unfold localPoint anchor contactAnchor
    rw [endPoint]
    apply Prod.ext <;> simp only [sub,Prod.fst,Prod.snd] <;> omega
  rw [same]
  rfl

private theorem high_deep_fails (passedCount stride : Nat) (narrow : stride < 6*(passedCount+1)+14) :
    ¬ GuaranteesDepthStride true (passedCount+1) stride := by
  intro certified
  let left := zeroWaitSlot (highDistance passedCount) (by unfold highDistance; omega) (receiverAnchor passedCount) 0
  let right := zeroWaitSlot 128 (by decide) (contactAnchor passedCount) (passedCount+1)
  let a := uniformFill left onlyReceiver false
  let b := uniformFill right full true
  have gap : transverse left.source.anchor+(stride : Int) ≤ transverse right.source.anchor := by
    have shiftProof : transverse (contactShift (highClock passedCount%4)) = 19 := by
      unfold contactShift
      split <;> decide
    simp only [left,right,zeroWaitSlot,receiverAnchor,diagonal,contactAnchor,transverse,sub,tip,Prod.fst,Prod.snd]
    unfold transverse at shiftProof
    omega
  have independent := certified left right a b (uniform_size _ _ _ _) gap
  let phase : Fin 4 := ⟨highClock passedCount%4,by omega⟩
  let p := contactProbe phase
  have center : within 1 p p := by omega
  have exactMix := highMix phase
  apply union_mixes highLife (left.seed a) (right.seed b) _ _ _ _ (highClock passedCount) p
    (fun q near => by simpa only [Nat.add_zero] using highLeft_read passedCount 0 (by decide) q near)
    (fun q near => by simpa only [Nat.add_zero] using highRight_read passedCount 0 (by decide) q near)
    (highLeft_read passedCount 1 (by decide) p center) (highRight_read passedCount 1 (by decide) p center)
    exactMix
  exact independent

private theorem disabledLifeRead (distance : Nat) (slots : List Slot) (far : 128 ≤ distance) (age : Nat) (p : Point)
    (disabled : slots.all (fun s => !s.present) = true)
    (afterWest : 60-2*(distance : Int)-(age/4 : Nat) < p.1) (beforeStops : longitudinal p < 2*(distance : Int)-28) :
    evolve life (49+4*distance+(FiveInput.retreatDelay distance+age))
      (FiveInput.stoppedInitial distance slots true true false true true) p =
      FiveInput.normalizedRetreatFrame false 3 true age p := by
  let start := FiveInput.stoppedSeam distance
  have evolved := FiveInputStoppedRelay.retreat_evolve false distance slots true true false true true
    far (by decide +kernel) (FiveInput.retreatDelay distance+age)
  rw [StoppedRelayNetwork.disabled_exact false start slots _ disabled] at evolved
  have read := FiveInput.return011Frame distance age far p afterWest
  have noStops : StoppedRelayNetwork.stops start slots p = false := by
    apply Bool.eq_false_iff.mpr
    intro active
    have low := (StoppedRelayNetwork.stops_bounds start slots p active).1
    change (distance : Int)+(distance : Int)-28 ≤ longitudinal p at low
    omega
  change evolve (rule false) _ _ p = _
  rw [evolved]
  change (evolve life _ (FiveInput.initial distance true true false true true) p ||
    StoppedRelayNetwork.stops start slots p) = _
  rw [read,noStops,Bool.or_false]

private def smallLifeOffset : Point := (56,-33)

private def smallLifeA (t : Nat) : Config := FiveInput.normalizedRetreatFrame false 3 true (240+t)
private def smallLifeB (t : Nat) : Config := shift smallLifeOffset (FiveInput.normalizedRetreatFrame false 3 true (520+t))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 300000000 in
private theorem smallLifeMix :
    step life (configOr (smallLifeA 0) (smallLifeB 0)) lifeProbe = true ∧
      smallLifeA 1 lifeProbe = false ∧ smallLifeB 1 lifeProbe = false := by
  decide +kernel

private theorem smallLifeLeft_read (offset : Nat) (p : Point) (near : within 1 lifeProbe p) :
    evolve life (1433+offset) ((zeroWaitSlot 163 (by decide) (0,0) 0).seed (uniformFill _ lifeReturn false)) p =
      smallLifeA offset p := by
  rw [uniform_seed,evolve_shift]
  have same : sub p (0,0) = p := by cases p; simp [sub]
  change evolve life (1433+offset) (FiveInput.stoppedInitial 163 [] true true false true true) (sub p (0,0)) = _
  rw [same]
  have clock : 1433+offset = 49+4*163+(FiveInput.retreatDelay 163+(240+offset)) := by
    unfold FiveInput.retreatDelay
    omega
  rw [clock]
  apply disabledLifeRead 163 [] (by decide) (240+offset) p (by decide)
  · unfold lifeProbe at near
    omega
  · unfold lifeProbe longitudinal at *
    omega

private theorem smallLifeRight_read (depth offset : Nat) (p : Point) (near : within 1 lifeProbe p) :
    evolve life (1433+offset)
      ((zeroWaitSlot 128 (by decide) smallLifeOffset depth).seed (uniformFill _ lifeReturn false)) p =
      smallLifeB offset p := by
  rw [uniform_seed,evolve_shift]
  change evolve life (1433+offset) (FiveInput.stoppedInitial 128 (uniformStations depth false) true true false true true)
    (sub p smallLifeOffset) = _
  have clock : 1433+offset = 49+4*128+(FiveInput.retreatDelay 128+(520+offset)) := by
    unfold FiveInput.retreatDelay
    omega
  rw [clock]
  apply disabledLifeRead 128 _ (by decide) (520+offset) _ (uniform_off depth)
  · unfold lifeProbe at near
    simp [sub,smallLifeOffset]
    omega
  · unfold lifeProbe at near
    simp [sub,smallLifeOffset,longitudinal]
    omega

private theorem life_shallow_fails (depth stride : Nat) (narrow : stride < 90) :
    ¬ GuaranteesDepthStride false depth stride := by
  intro certified
  let left := zeroWaitSlot 163 (by decide) (0,0) 0
  let right := zeroWaitSlot 128 (by decide) smallLifeOffset depth
  let a := uniformFill left lifeReturn false
  let b := uniformFill right lifeReturn false
  have gap : transverse left.source.anchor+(stride : Int) ≤ transverse right.source.anchor := by
    change (0 : Int)+(stride : Int) ≤ 89
    omega
  have independent := certified left right a b (uniform_size _ _ _ _) gap
  apply union_mixes life (left.seed a) (right.seed b) (smallLifeA 0) (smallLifeB 0)
    (smallLifeA 1) (smallLifeB 1) 1433 lifeProbe
    (smallLifeLeft_read 0) (smallLifeRight_read depth 0)
    (smallLifeLeft_read 1 lifeProbe (by decide)) (smallLifeRight_read depth 1 lifeProbe (by decide)) smallLifeMix
  exact independent

private def highBareSource : SourceInputs := ⟨false,false,false,false,true⟩
private def smallHighOffset : Point := (263,237)
private def smallHighProbe : Point := (256,249)

private def smallHighA (offset : Nat) : Config :=
  FiveInputStoppedRelay.queryAt true 128 [] true false false false false (16+offset)

private def smallHighB (offset : Nat) : Config :=
  shift smallHighOffset (FiveInputStoppedRelay.queryAt true 128 [] false false false false true (16+offset))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem smallHighMix :
    step highLife (configOr (smallHighA 0) (smallHighB 0)) smallHighProbe = true ∧
      smallHighA 1 smallHighProbe = false ∧ smallHighB 1 smallHighProbe = false := by
  decide +kernel

private theorem smallHighLeft_model (offset : Nat) :
    evolve highLife (16+offset)
      ((zeroWaitSlot 128 (by decide) (0,0) 0).seed (uniformFill _ onlyReceiver false)) = smallHighA offset := by
  rw [uniform_seed,evolve_shift]
  have same : evolve highLife (16+offset) (FiveInput.stoppedInitial 128 [] true false false false false) =
    smallHighA offset := FiveInputStoppedRelay.queryAt_exact true 128 [] true false false false false (by decide) _
  change shift (0,0) (evolve highLife (16+offset) (FiveInput.stoppedInitial 128 [] true false false false false)) = _
  rw [same]
  funext p
  have zero : sub p (0,0) = p := by cases p; simp [sub]
  exact congrArg (smallHighA offset) zero

private theorem smallHighRight_read (depth offset : Nat) (short : offset ≤ 1) (p : Point) (near : within 1 smallHighProbe p) :
    evolve highLife (16+offset)
      ((zeroWaitSlot 128 (by decide) smallHighOffset depth).seed (uniformFill _ highBareSource false)) p =
      smallHighB offset p := by
  rw [uniform_seed,evolve_shift]
  let slots := uniformStations depth false
  let start := FiveInput.stoppedSeam 128
  have early : 16+offset < cutTime 128 := by have h : cutTime 128 = 489 := rfl; omega
  have separated := FiveInput.disabled_before_contact true 128 slots false false false false true
    (by decide) (16+offset) early (uniform_off depth)
  change evolve highLife (16+offset) (FiveInput.stoppedInitial 128 slots false false false false true) =
    configOr (evolve highLife (16+offset) (FiveInput.initial 128 false false false false true))
      (StoppedRelayNetwork.stops start slots) at separated
  change shift smallHighOffset (evolve highLife (16+offset) (FiveInput.stoppedInitial 128 slots false false false false true)) p = _
  rw [separated]
  have noStops : StoppedRelayNetwork.stops start slots (sub p smallHighOffset) = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have low := (StoppedRelayNetwork.stops_bounds start slots (sub p smallHighOffset) live).1
    unfold smallHighProbe at near
    simp only [start,FiveInput.stoppedSeam,longitudinal,smallHighOffset,sub,Prod.fst,Prod.snd] at low
    omega
  have isolated : evolve highLife (16+offset) (FiveInput.stoppedInitial 128 [] false false false false true) =
    FiveInputStoppedRelay.queryAt true 128 [] false false false false true (16+offset) :=
    FiveInputStoppedRelay.queryAt_exact true 128 [] false false false false true (by decide) _
  rw [FiveInput.stoppedInitial_nil] at isolated
  simp only [shift,configOr,smallHighB,noStops,Bool.or_false,isolated]

private theorem high_shallow_fails (depth stride : Nat) (narrow : stride < 27) :
    ¬ GuaranteesDepthStride true depth stride := by
  intro certified
  let left := zeroWaitSlot 128 (by decide) (0,0) 0
  let right := zeroWaitSlot 128 (by decide) smallHighOffset depth
  let a := uniformFill left onlyReceiver false
  let b := uniformFill right highBareSource false
  have gap : transverse left.source.anchor+(stride : Int) ≤ transverse right.source.anchor := by
    change (0 : Int)+(stride : Int) ≤ 26
    omega
  have independent := certified left right a b (uniform_size _ _ _ _) gap
  apply union_mixes highLife (left.seed a) (right.seed b) (smallHighA 0) (smallHighB 0)
    (smallHighA 1) (smallHighB 1) 16 smallHighProbe
    (fun p _ => congrFun (smallHighLeft_model 0) p) (smallHighRight_read depth 0 (by decide))
    (congrFun (smallHighLeft_model 1) smallHighProbe) (smallHighRight_read depth 1 (by decide) smallHighProbe (by decide))
    smallHighMix
  exact independent

/-- The exact minimum guaranteed transverse spacing. This classification
    quantifies over all waits, source distances, fillings and longitudinal offsets. -/
theorem guaranteesDepthStride_iff (high : Bool) (depth stride : Nat) :
    GuaranteesDepthStride high depth stride ↔ strideFor high depth ≤ stride := by
  refine ⟨?_,stride_suffices high depth stride⟩
  intro independent
  cases high
  · change max 90 (6*depth+43) ≤ stride
    exact Nat.max_le.mpr
      ⟨by by_cases safe : 90 ≤ stride
          · exact safe
          · exact False.elim ((life_shallow_fails depth stride (by omega)) independent),
        by by_cases safe : 6*depth+43 ≤ stride
           · exact safe
           · exact False.elim ((life_deep_fails depth stride (by omega)) independent)⟩
  · change max 27 (6*depth+14) ≤ stride
    refine Nat.max_le.mpr ⟨?_,?_⟩
    · by_cases safe : 27 ≤ stride
      · exact safe
      · exact False.elim ((high_shallow_fails depth stride (by omega)) independent)
    · cases depth with
      | zero => by_cases safe : 27 ≤ stride
                · omega
                · exact False.elim ((high_shallow_fails 0 stride (by omega)) independent)
      | succ depth => by_cases safe : 6*(depth+1)+14 ≤ stride
                      · exact safe
                      · exact False.elim ((high_deep_fails depth stride (by omega)) independent)

end CVLab.ParallelStoppedChains
