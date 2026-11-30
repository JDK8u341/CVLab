import CVLab.RelayReturnStop
import CVLab.StencilCorners

namespace CVLab.StoppedRelayNetwork

open RepeatedGliderRelay RelayReturnStop

private abbrev rule := PlanarRaster.rasterRule

private theorem supported (high : Bool) : rule high = life ∨ rule high = highLife := by
  cases high
  · exact Or.inl rfl
  · exact Or.inr rfl

structure Station where
  seam : Seam
  slot : Slot

/-- The wait doubles on the return leg. The eater is placed at the seam
    before that wait. -/
def Station.event (station : Station) : Int := station.seam.clock+8*(station.slot.gap : Int)

def Station.key (station : Station) : Int := station.seam.key+8*(station.slot.gap : Int)

def Station.stop (station : Station) : Config := shift station.seam.anchor (finitePattern stopCells)

def Station.atClock (high : Bool) (station : Station) (clock : Int) : Config :=
  shift station.seam.anchor (returnAt high station.slot.present (clock-station.event))

def plan (start : Seam) : List Slot → List Station
  | [] => []
  | head::tail => ⟨start,head⟩ :: plan (start.wait head.gap).next tail

def stops (start : Seam) (slots : List Slot) : Config := overlay ((plan start slots).map Station.stop)

/-- A direct query scans the stations. Each receiver is evaluated by an
    orbit, a fixed-size replay of at most 136 ticks, or a stationary shape. -/
def trace (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) : Config :=
  overlay ((plan start slots).map (fun station => station.atClock high clock))

theorem plan_append (start : Seam) (first rest : List Slot) :
    plan start (first++rest) = plan start first ++ plan (finish start first) rest := by
  induction first generalizing start with
  | nil => rfl
  | cons head tail ih => simp [plan,finish,ih]

private theorem advance (start : Seam) (gap : Nat) :
    let next := (start.wait gap).next
    longitudinal next.anchor = longitudinal start.anchor+2*(gap : Int)+36 ∧
      transverse next.anchor = transverse start.anchor-6 ∧
      next.key = start.key+8*(gap : Int)+143 ∧
      next.clock = start.clock+4*(gap : Int)+71 := by
  have point : (start.wait gap).next.anchor = ((start.anchor.1+gap)+15,(start.anchor.2+gap)+21) := rfl
  have clock : (start.wait gap).next.clock = start.clock+4*(gap : Int)+71 := rfl
  dsimp only
  simp only [Seam.key,point,clock,longitudinal,transverse,Prod.fst,Prod.snd,and_true]
  omega

private theorem fromStart (start : Seam) (slots : List Slot) (station : Station) (member : station ∈ plan start slots) :
    longitudinal start.anchor ≤ longitudinal station.seam.anchor ∧
      transverse station.seam.anchor ≤ transverse start.anchor ∧
      start.key ≤ station.seam.key ∧ start.clock ≤ station.seam.clock := by
  induction slots generalizing start with
  | nil => simp [plan] at member
  | cons head tail ih =>
    rw [plan,List.mem_cons] at member
    rcases member with rfl | atTail
    · simp
    · have bounds := ih _ atTail
      have step := advance start head.gap
      dsimp only at step
      omega

private def Ordered (first next : Station) : Prop :=
  longitudinal first.seam.anchor+36 ≤ longitudinal next.seam.anchor ∧
    transverse next.seam.anchor+6 ≤ transverse first.seam.anchor ∧ first.key+143 ≤ next.key

private theorem ordered (start : Seam) (slots : List Slot) : (plan start slots).Pairwise Ordered := by
  induction slots generalizing start with
  | nil => exact .nil
  | cons head tail ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih _⟩
    intro station used
    have bound := fromStart (start.wait head.gap).next tail station used
    have next := advance start head.gap
    dsimp only at next
    change longitudinal start.anchor+36 ≤ longitudinal station.seam.anchor ∧
      transverse station.seam.anchor+6 ≤ transverse start.anchor ∧
      start.key+8*(head.gap : Int)+143 ≤ station.seam.key+8*(station.slot.gap : Int)
    omega

theorem Station.atClock_bounds (high : Bool) (station : Station) (clock : Int) (q : Point)
    (live : station.atClock high clock q = true) :
    let a := station.seam.anchor
    (transverse a-9 ≤ transverse q ∧ transverse q ≤ transverse a-6) ∧
      longitudinal a-28 ≤ longitudinal q ∧
      (longitudinal q ≤ longitudinal a-22 ∨ 2*longitudinal q+clock ≤ station.key+102) ∧
      (transverse q ≤ transverse a-7 ∨ station.key+87 ≤ 2*longitudinal q+clock) := by
  have h := returnAt_bounds high station.slot.present (clock-station.event) (sub q station.seam.anchor) live
  simp only [transverse,longitudinal,sub,Station.key,Station.event,Seam.key,Prod.fst,Prod.snd] at h ⊢
  omega

private theorem Station.step (high : Bool) (station : Station) (clock : Int) :
    step (rule high) (station.atClock high clock) = station.atClock high (clock+1) := by
  unfold Station.atClock
  rw [step_shift,returnAt_step,show clock-station.event+1 = clock+1-station.event by omega]

private theorem compatible (high : Bool) (first next : Station) (clock : Int) (order : Ordered first next) :
    OppositeCorners (first.atClock high clock) (next.atClock high clock) := by
  intro a b aliveA aliveB near
  have throughA := first.atClock_bounds high clock a aliveA
  have throughB := next.atClock_bounds high clock b aliveB
  dsimp only at throughA throughB
  obtain ⟨_,minB,_,edge⟩ := throughB
  rcases edge with lane | flight
  · have minA := throughA.1.1
    simp only [transverse] at lane minA order
    unfold Ordered transverse at order
    omega
  · rcases throughA.2.2.1 with west | flightA
    · unfold Ordered at order
      unfold longitudinal at order minB west
      omega
    · unfold Ordered at order
      unfold longitudinal at flightA flight
      omega

/-- Independent local clocked traces exactly reproduce the single-plane
    evolution of any length of returning receivers and stationary eaters. -/
theorem evolve_exact (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (ticks : Nat) :
    evolve (rule high) ticks (trace high start slots clock) = trace high start slots (clock+ticks) := by
  induction ticks with
  | zero => simp [evolve]
  | succ n prior =>
    rw [evolve,prior]
    unfold trace
    have apart := List.pairwise_map.mpr ((ordered start slots).imp (fun {a b} h => compatible high a b (clock+n) h))
    rw [step_overlay_oppositeCorners (supported high) _ apart,List.map_map]
    apply congrArg overlay
    apply List.map_congr_left
    intro station _
    rw [Function.comp_apply,Station.step,Int.natCast_succ,Int.add_assoc]

private theorem Station.raw (station : Station) (clock : Int) :
    shift station.seam.anchor (orbit true (0,0) (clock-station.event)) =
      orbit true (station.seam.wait station.slot.gap).anchor (clock-(station.seam.wait station.slot.gap).clock) := by
  let lag := clock-station.seam.clock
  let gap : Int := station.slot.gap
  have lagA : clock-station.event = lag-8*gap := by unfold Station.event lag gap; omega
  have lagB : clock-(station.seam.wait station.slot.gap).clock = lag-4*gap := by
    change clock-(station.seam.clock+4*gap) = lag-4*gap
    unfold lag
    omega
  have anchor : (station.seam.wait station.slot.gap).anchor = add station.seam.anchor (gap,gap) := rfl
  rw [lagA,lagB,anchor]
  unfold orbit
  rw [← shift_add]
  have phase : ((lag-8*gap)%4).toNat = ((lag-4*gap)%4).toNat := by omega
  rw [phase]
  apply congrArg (fun origin => shift origin (finitePattern ((glider true).phaseCells ((lag-4*gap)%4).toNat)))
  change add station.seam.anchor (add (0,0) ((-1)*((lag-8*gap)/4),(-1)*((lag-8*gap)/4))) =
    add (add station.seam.anchor (gap,gap)) ((-1)*((lag-4*gap)/4),(-1)*((lag-4*gap)/4))
  apply Prod.ext <;> simp only [add,Prod.fst,Prod.snd] <;> omega

private theorem Station.before (high : Bool) (station : Station) (clock : Int) (early : clock ≤ station.seam.clock) :
    station.atClock high clock = configOr station.stop
      ((Receiver.mk (station.seam.wait station.slot.gap) station.slot.present).atClock clock) := by
  unfold Station.atClock Station.stop Receiver.atClock
  rw [returnAt_before high station.slot.present (clock-station.event) (by unfold Station.event; omega)]
  have raw := Station.raw station clock
  cases on : station.slot.present
  · funext p
    simp [on,shift,configOr,emptyConfig]
  · simp only [on,if_true]
    funext p
    have atPoint := congrFun raw p
    exact congrArg (fun b => shift station.seam.anchor (finitePattern stopCells) p || b) atPoint

/-- Before the starting seam all absorbers are already placed and the
    incoming receivers are the same signed launches as the plain chain. -/
theorem trace_before (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (early : clock ≤ start.clock) :
    trace high start slots clock = configOr (stops start slots) (controls (schedule start slots) clock) := by
  induction slots generalizing start with
  | nil => rfl
  | cons head tail ih =>
    let next := (start.wait head.gap).next
    let station : Station := ⟨start,head⟩
    let receiver : Receiver := ⟨start.wait head.gap,head.present⟩
    have clockNext := (advance start head.gap).2.2.2
    have nextReady : clock ≤ next.clock := by dsimp [next]; omega
    change configOr (station.atClock high clock) (trace high next tail clock) =
      configOr (configOr station.stop (stops next tail))
        (configOr (receiver.atClock clock) (controls (schedule next tail) clock))
    rw [station.before high clock early,ih _ nextReady]
    funext q
    simp [configOr,station,receiver,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

private theorem station_le_finish (start : Seam) (slots : List Slot) (station : Station) (used : station ∈ plan start slots) :
    longitudinal station.seam.anchor+36 ≤ longitudinal (finish start slots).anchor ∧
      station.key+143 ≤ (finish start slots).key ∧
      station.seam.clock+4*(station.slot.gap : Int)+71 ≤ (finish start slots).clock := by
  induction slots generalizing start with
  | nil => simp [plan] at used
  | cons head tail ih =>
    rw [plan,List.mem_cons] at used
    rcases used with rfl | later
    · let next := (start.wait head.gap).next
      have Δ := advance start head.gap
      dsimp only at Δ
      have elapsed := finish_clock next tail
      have distance := finish_longitudinal next tail
      change longitudinal start.anchor+36 ≤ longitudinal (finish next tail).anchor ∧
        start.key+8*(head.gap : Int)+143 ≤ (finish next tail).key ∧ start.clock+4*(head.gap : Int)+71 ≤ (finish next tail).clock
      change longitudinal next.anchor = _ ∧ _ ∧ next.key = _ ∧ next.clock = _ at Δ
      unfold Seam.key at Δ ⊢
      omega
    · exact ih _ later

/-- A false input leaves the moving output port empty for all phases,
    even while some of the returning receivers are still being absorbed. -/
theorem empty_port (high : Bool) (start : Seam) (slots : List Slot) (later : Nat) :
    agreeWithin 1 (probe (finish start slots) later)
      (trace high start slots ((finish start slots).clock+later)) emptyConfig := by
  intro p nearby
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨cfg,used,here⟩ := overlay_live.mp live
  obtain ⟨station,member,rfl⟩ := List.mem_map.mp used
  have behind := station_le_finish start slots station member
  have range := station.atClock_bounds high ((finish start slots).clock+later) p here
  have lower := (probe_geometry start slots later p nearby).1
  dsimp only at range
  rcases range.2.2.1 with west | returning
  · omega
  · unfold Seam.key at behind
    omega

def largestGap : List Slot → Nat
  | [] => 0
  | head::tail => max head.gap (largestGap tail)

private theorem withinLargest (start : Seam) (slots : List Slot) (station : Station) (used : station ∈ plan start slots) :
    station.slot.gap ≤ largestGap slots := by
  induction slots generalizing start with
  | nil => simp [plan] at used
  | cons head tail ih =>
    rw [plan,List.mem_cons] at used
    rcases used with rfl | later
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih _ later) (Nat.le_max_right _ _)

/-- By this explicit time every receiver has been absorbed, and the entire
    plane consists of the original stationary eaters. -/
theorem settles (high : Bool) (start : Seam) (slots : List Slot) (later : Nat)
    (enough : 4*largestGap slots+64 ≤ later) :
    trace high start slots ((finish start slots).clock+later) = stops start slots := by
  unfold trace stops
  apply congrArg overlay
  apply List.map_congr_left
  intro station member
  have endTime := (station_le_finish start slots station member).2.2
  have waited := withinLargest start slots station member
  have late : 135 ≤ (finish start slots).clock+later-station.event := by
    unfold Station.event
    omega
  unfold Station.atClock Station.stop
  rw [returnAt_restored high station.slot.present _ late]

/-- The settling bound is attained for every wait by one enabled slot. -/
theorem settling_sharp (high : Bool) (start : Seam) (gap : Nat) :
    let slots : List Slot := [⟨gap,true⟩]
    trace high start slots ((finish start slots).clock+(4*gap+63 : Nat)) ≠ stops start slots := by
  dsimp only
  let entry : Station := ⟨start,⟨gap,true⟩⟩
  let p := add start.anchor (-13,-5)
  have time : (finish start [⟨gap,true⟩]).clock+↑(4*gap+63 : Nat)-entry.event = 134 := by
    rw [finish_clock]
    simp only [duration,entry,Station.event,Nat.add_zero]
    omega
  have loc : sub p start.anchor = (-13,-5) := by
    apply Prod.ext <;> simp only [sub,p,add,Prod.fst,Prod.snd] <;> omega
  intro eq
  have point := congrFun eq p
  change (returnAt high true ((finish start [⟨gap,true⟩]).clock+↑(4*gap+63 : Nat)-entry.event)
      (sub p start.anchor) || false) = (finitePattern stopCells (sub p start.anchor) || false) at point
  simp only [time,loc,Bool.or_false,(returning134 high).1,(returning134 high).2] at point
  cases point

private theorem wait_zero (start : Seam) : start.wait 0 = start := by
  rcases start with ⟨clock,⟨x,y⟩⟩
  change Seam.mk (clock+0) (x+0,y+0) = _
  simp

private theorem advance_zero (start : Seam) :
    longitudinal start.next.anchor = longitudinal start.anchor+36 ∧
      transverse start.next.anchor = transverse start.anchor-6 ∧
      start.next.key = start.key+143 ∧ start.next.clock = start.clock+71 := by
  simpa [wait_zero] using advance start 0

private def stopAt (start : Seam) : Config := shift start.anchor (finitePattern stopCells)

private theorem stopAt_bounds (start : Seam) (p : Point) (live : stopAt start p = true) :
    transverse start.anchor-9 ≤ transverse p ∧ transverse p ≤ transverse start.anchor-7 ∧
      longitudinal start.anchor-28 ≤ longitudinal p ∧ longitudinal p ≤ longitudinal start.anchor-22 := by
  have bounds := stopBounds (sub p start.anchor) live
  simp only [transverse,longitudinal,sub,Prod.fst,Prod.snd] at bounds ⊢
  omega

private def firstStop (start : Seam) (slots : List Slot) : Config := if slots.isEmpty then emptyConfig else stopAt start

private def pending (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) : Config :=
  match slots with
  | [] => emptyConfig
  | head::tail => configOr ((Receiver.mk (start.wait head.gap) head.present).atClock clock)
    (trace high (start.wait head.gap).next tail clock)

private theorem trace_first_stop (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (early : clock ≤ start.clock) :
    trace high start slots clock = configOr (firstStop start slots) (pending high start slots clock) := by
  cases slots with
  | nil => rfl
  | cons head tail =>
    change configOr ((Station.mk start head).atClock high clock) _ = configOr (stopAt start) _
    rw [Station.before high ⟨start,head⟩ clock early]
    funext p
    simp [configOr,Station.stop,stopAt,pending,Bool.or_assoc,trace] <;> rfl

private theorem pending_step (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (early : clock ≤ start.clock) :
    step (rule high) (pending high start slots clock) = pending high start slots (clock+1) := by
  cases slots with
  | nil => exact step_empty _ (by cases high <;> decide)
  | cons head tail =>
    let next := (start.wait head.gap).next
    let rx := Receiver.mk (start.wait head.gap) head.present
    have apart : OppositeCorners (rx.atClock clock) (trace high next tail clock) := by
      intro a b liveA liveB near
      obtain ⟨cfg,used,here⟩ := overlay_live.mp liveB
      obtain ⟨s,mem,rfl⟩ := List.mem_map.mp used
      have order := (List.pairwise_cons.mp (ordered start (head::tail))).1 s mem
      apply compatible high ⟨start,head⟩ s clock order a b _ here near
      rw [Station.before high ⟨start,head⟩ clock early]
      exact Bool.or_eq_true_iff.mpr (Or.inr liveA)
    change step (rule high) (configOr (rx.atClock clock) (trace high next tail clock)) = _
    rw [step_configOr_oppositeCorners (supported high) apart,receiver_step]
    have after := evolve_exact high next tail clock 1
    change step (rule high) (trace high next tail clock) = trace high next tail (clock+1) at after
    rw [after]
    rfl

private theorem pending_evolve (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (time : Nat)
    (early : clock+time ≤ start.clock) :
    evolve (rule high) time (pending high start slots clock) = pending high start slots (clock+time) := by
  induction time with
  | zero => simp [evolve]
  | succ tick ih =>
    rw [evolve,ih (by omega),pending_step high start slots (clock+tick) (by omega),Int.natCast_succ,Int.add_assoc]

private theorem receiver_key (start : Seam) (gap : Nat) : (start.wait gap).key = start.key+8*(gap : Int) := by
  have anchor : (start.wait gap).anchor = (start.anchor.1+gap,start.anchor.2+gap) := rfl
  have clock : (start.wait gap).clock = start.clock+4*(gap : Int) := rfl
  simp only [Seam.key,longitudinal,anchor,clock,Prod.fst,Prod.snd]
  omega

/-- The stages are laid out on a single plane. Every slot contributes a
    stationary eater and optionally a receiver. -/
def initial (start : Seam) (slots : List Slot) (payload : Bool) : Config :=
  configOr (if payload then signal start.anchor else emptyConfig)
    (configOr (stops start slots) (controls (schedule start slots) start.clock))

private theorem initial_trace (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool) :
    initial start slots payload = configOr (if payload then signal start.anchor else emptyConfig)
      (trace high start slots start.clock) := by
  rw [trace_before high start slots start.clock (Int.le_refl _)]
  rfl

private def clusterAt (start : Seam) (tail : List Slot) : Config :=
  shift start.anchor (finitePattern (contactCluster (!tail.isEmpty)))

private theorem next_sub (start : Seam) (p : Point) : sub (sub p start.anchor) (15,21) = sub p start.next.anchor := by
  have a : start.next.anchor = add start.anchor (15,21) := rfl
  rw [a]
  apply Prod.ext <;> simp only [sub,add,Prod.fst,Prod.snd] <;> omega

private theorem sub_zero (p : Point) : sub p (0,0) = p := by apply Prod.ext <;> simp [sub]

private theorem cluster_seed_at (start : Seam) (tail : List Slot) :
    clusterAt start tail = configOr (stopAt start) (configOr (firstStop start.next tail)
      (configOr (signal start.anchor) (orbit true start.anchor 0))) := by
  unfold clusterAt
  rw [contact_seed]
  cases tail <;> funext p <;>
    simp [shift,configOr,stopAt,firstStop,signal,orbit_zero,emptyConfig,next_sub,sub_zero]

private theorem pending_clear (high : Bool) (start : Seam) (tail : List Slot) (tick : Nat) (early : tick ≤ 71)
    (b : Point) (live : pending high start.next tail (start.clock+tick) b = true) :
    longitudinal start.anchor+80 ≤ longitudinal b ∨ transverse b ≤ transverse start.anchor-19 := by
  cases tail with
  | nil => cases live
  | cons head tail =>
    let second := start.next
    let third := (second.wait head.gap).next
    have toSecond := advance_zero start
    have toThird := advance second head.gap
    dsimp only at toThird
    have atSecond : start.clock+tick ≤ second.clock := by dsimp [second]; omega
    have highKey (s : Seam) (gap : Nat) (value : start.next.key ≤ s.key) (bit : Bool)
        (read : (Receiver.mk (s.wait gap) bit).atClock (start.clock+tick) b = true) :
        longitudinal start.anchor+80 ≤ longitudinal b := by
      have point := (receiver_bounds ⟨s.wait gap,bit⟩ (start.clock+tick) b read).1
      change (s.wait gap).key+93 ≤ 2*longitudinal b+(start.clock+↑tick) at point
      rw [receiver_key] at point
      unfold Seam.key at point value toSecond
      omega
    change configOr ((Receiver.mk (second.wait head.gap) head.present).atClock (start.clock+tick))
      (trace high third tail (start.clock+tick)) b = true at live
    rcases Bool.or_eq_true_iff.mp live with nearRx | later
    · exact Or.inl (highKey second head.gap (Int.le_refl _) head.present nearRx)
    · obtain ⟨cfg,used,here⟩ := overlay_live.mp later
      obtain ⟨s,member,rfl⟩ := List.mem_map.mp used
      have fromThird := fromStart third tail s member
      have beyond : start.clock+tick ≤ s.seam.clock := by dsimp [third] at fromThird; omega
      rw [Station.before high s (start.clock+tick) beyond] at here
      rcases Bool.or_eq_true_iff.mp here with static | flying
      · have lane := (stopAt_bounds s.seam b static).2.1
        dsimp [third,second] at fromThird toThird
        omega
      · have laterKey : start.next.key ≤ s.seam.key := by
          change second.key ≤ s.seam.key
          change _ ∧ _ ∧ third.key = _ ∧ _ at toThird
          omega
        exact Or.inl (highKey s.seam s.slot.gap laterKey s.slot.present flying)

private theorem cluster_evolve (high : Bool) (start : Seam) (tail : List Slot) (time : Nat) (early : time ≤ 71) :
    evolve (rule high) time (initial start (⟨0,true⟩::tail) true) =
      configOr (evolve (rule high) time (clusterAt start tail))
        (pending high start.next tail (start.clock+time)) := by
  have shape : initial start (⟨0,true⟩::tail) true =
      configOr (clusterAt start tail) (pending high start.next tail start.clock) := by
    rw [initial_trace high]
    change configOr (signal start.anchor) (configOr ((Station.mk start ⟨0,true⟩).atClock high start.clock)
      (trace high (start.wait 0).next tail start.clock)) = _
    rw [Station.before high ⟨start,⟨0,true⟩⟩ start.clock (Int.le_refl _)]
    change configOr _ (configOr (configOr (stopAt start)
      (if true then orbit true (start.wait 0).anchor (start.clock-(start.wait 0).clock) else emptyConfig)) _) = _
    rw [wait_zero,Int.sub_self,trace_first_stop high start.next tail start.clock (by have h := advance_zero start; omega),
      cluster_seed_at]
    funext p
    simp [configOr,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]
  have waitLimit := (advance_zero start).2.2.2
  rw [shape,evolve_configOr_until_oppositeCorners (supported high) _ _ time (fun tick inside a b A B near => by
    rw [pending_evolve high start.next tail start.clock tick (by omega)] at B
    have range := pending_clear high start tail tick (by omega) b B
    rw [clusterAt,evolve_shift] at A
    have localBounds := contact_bounds high (!tail.isEmpty) tick (by omega) (sub a start.anchor) A
    simp only [longitudinal,transverse,sub,Prod.fst,Prod.snd] at localBounds range
    omega),pending_evolve high start.next tail start.clock time (by omega)]

/-- One zero-wait contact consumes its chosen receiver and hands the
    forward carrier to the next seam, leaving its own eater intact. -/
theorem pass_zero_wait (high : Bool) (start : Seam) (tail : List Slot) :
    evolve (rule high) 71 (initial start (⟨0,true⟩::tail) true) =
      configOr (stopAt start) (initial start.next tail true) := by
  have clock : start.clock+(71 : Nat) = start.next.clock := (advance_zero start).2.2.2.symm
  rw [cluster_evolve high start tail 71 (by decide),clock,clusterAt,evolve_shift,contact_exit,initial_trace high,
    trace_first_stop high start.next tail start.next.clock (Int.le_refl _)]
  cases tail <;> funext p <;>
    simp [configOr,shift,stopAt,firstStop,signal,next_sub,emptyConfig,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]

theorem trace_bounds (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (p : Point)
    (live : trace high start slots clock p = true) :
    longitudinal start.anchor-28 ≤ longitudinal p ∧ transverse p ≤ transverse start.anchor-6 := by
  obtain ⟨cfg,used,here⟩ := overlay_live.mp live
  obtain ⟨s,member,rfl⟩ := List.mem_map.mp used
  have order := fromStart start slots s member
  have bounds := s.atClock_bounds high clock p here
  dsimp only at bounds
  omega

private theorem stop_signal_evolve (high : Bool) (start : Seam) (time : Nat) :
    evolve (rule high) time (configOr (stopAt start) (signal start.anchor)) =
      configOr (stopAt start) (orbit false start.anchor time) := by
  have left := congrArg (shift start.anchor) (bypass_exact high time)
  rw [← evolve_shift] at left
  have sum : add start.anchor (0,0) = start.anchor := by apply Prod.ext <;> simp [add]
  change evolve (rule high) time (configOr (stopAt start) (shift start.anchor (orbit false (0,0) 0))) =
    configOr (stopAt start) (shift start.anchor (orbit false (0,0) time)) at left
  rw [orbit_shift,orbit_shift,sum,orbit_zero] at left
  exact left

/-- With no receiver in the first slot, its forward carrier keeps the old
    lane while every remaining receiver follows the independent return trace. -/
theorem skip_zero_wait (high : Bool) (start : Seam) (tail : List Slot) (time : Nat) :
    evolve (rule high) time (initial start (⟨0,false⟩::tail) true) =
      configOr (configOr (stopAt start) (orbit false start.anchor time)) (trace high start.next tail (start.clock+time)) := by
  have shape : initial start (⟨0,false⟩::tail) true =
      configOr (configOr (stopAt start) (signal start.anchor)) (trace high start.next tail start.clock) := by
    rw [initial_trace high]
    change configOr (signal start.anchor) (configOr (stopAt start)
      (trace high (start.wait 0).next tail start.clock)) = _
    rw [wait_zero]
    funext p
    simp [configOr,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]
  rw [shape,evolve_configOr_until (by cases high <;> decide) _ _ time (fun tick _ a b liveA liveB near => by
    rw [stop_signal_evolve] at liveA
    rw [evolve_exact] at liveB
    have ⟨lo,hi⟩ := trace_bounds high start.next tail (start.clock+tick) b liveB
    have advance := advance_zero start
    rcases Bool.or_eq_true_iff.mp liveA with rest | forward
    · have h := (stopAt_bounds start a rest).2.2.2
      unfold longitudinal at lo h advance
      omega
    · have h := (orbit_geometry false start.anchor tick a forward).1
      unfold transverse at h hi advance
      omega),stop_signal_evolve,evolve_exact]

def zeroSlots (bits : List Bool) : List Slot := bits.map (fun bit => ⟨0,bit⟩)

private theorem no_payload (high : Bool) (start : Seam) (slots : List Slot) (time : Nat) :
    evolve (rule high) time (initial start slots false) = trace high start slots (start.clock+time) := by
  rw [initial_trace high]
  exact evolve_exact high start slots start.clock time

private theorem no_slots (high : Bool) (start : Seam) (time : Nat) :
    evolve (rule high) time (initial start [] true) = orbit false start.anchor time := by
  have seed : initial start [] true = orbit false start.anchor 0 := by
    rw [orbit_zero]
    funext p
    change (signal start.anchor p || false) = signal start.anchor p
    exact Bool.or_false _
  rw [seed,orbit_evolve,Int.zero_add]

private theorem orbit_lower (start : Seam) (time : Nat) (p : Point) (live : orbit false start.anchor time p = true) :
    longitudinal start.anchor-28 ≤ longitudinal p := by
  have bound := (orbit_geometry false start.anchor time p live).2.2.1
  omega

private theorem previous_stop (high : Bool) (start : Seam) (suffix : Config) (time : Nat)
    (bound : ∀ t < time, ∀ p, evolve (rule high) t suffix p = true → longitudinal start.next.anchor-28 ≤ longitudinal p) :
    evolve (rule high) time (configOr (stopAt start) suffix) = configOr (stopAt start) (evolve (rule high) time suffix) := by
  have still (t : Nat) : evolve (rule high) t (stopAt start) = stopAt start := by
    simp only [stopAt,evolve_shift,stable]
  rw [evolve_configOr_until (by cases high <;> decide) _ _ time (fun t early a b A B near => by
    rw [still] at A
    have nearStop := (stopAt_bounds start a A).2.2.2
    have live := bound t early b B
    have gap := (advance_zero start).1
    unfold longitudinal at nearStop live gap
    omega),still]

/-- The stopped protocol, including an optional forward signal, never
    carries activity behind this fixed diagonal of its first seam. -/
theorem zeroWait_lower (high : Bool) (start : Seam) (bits : List Bool) (payload : Bool) (time : Nat) (p : Point)
    (live : evolve (rule high) time (initial start (zeroSlots bits) payload) p = true) :
    longitudinal start.anchor-28 ≤ longitudinal p := by
  induction bits generalizing start payload time p with
  | nil =>
    cases payload
    · rw [no_payload] at live
      cases live
    · change evolve (rule high) time (initial start [] true) p = true at live
      rw [no_slots] at live
      exact orbit_lower start time p live
  | cons head bits ih =>
    cases payload
    · rw [no_payload] at live
      exact (trace_bounds high start _ _ p live).1
    · cases head
      · change evolve (rule high) time (initial start (⟨0,false⟩::zeroSlots bits) true) p = true at live
        rw [skip_zero_wait] at live
        rcases Bool.or_eq_true_iff.mp live with old | more
        · rcases Bool.or_eq_true_iff.mp old with stop | forward
          · exact (stopAt_bounds start p stop).2.2.1
          · exact orbit_lower start time p forward
        · have y := (trace_bounds high start.next (zeroSlots bits) (start.clock+time) p more).1
          have x := (advance_zero start).1
          omega
      · change evolve (rule high) time (initial start (⟨0,true⟩::zeroSlots bits) true) p = true at live
        have next := advance_zero start
        by_cases early : time ≤ 71
        · rw [cluster_evolve high start (zeroSlots bits) time early] at live
          rcases Bool.or_eq_true_iff.mp live with active | remains
          · rw [clusterAt,evolve_shift] at active
            have bound := (contact_bounds high (!(zeroSlots bits).isEmpty) time early (sub p start.anchor) active).1
            simp only [longitudinal,sub,Prod.fst,Prod.snd] at bound ⊢
            omega
          · have inside : trace high start.next (zeroSlots bits) (start.clock+time) p = true := by
              rw [trace_first_stop high start.next (zeroSlots bits) (start.clock+time) (by omega)]
              exact Bool.or_eq_true_iff.mpr (Or.inr remains)
            have lower := (trace_bounds high start.next (zeroSlots bits) _ p inside).1
            omega
        · let later := time-71
          have elapsed : time = 71+later := by dsimp [later]; omega
          rw [elapsed,evolve_add,pass_zero_wait,previous_stop high start _ later (fun n _ q alive =>
            ih start.next true n q alive)] at live
          rcases Bool.or_eq_true_iff.mp live with stop | nextLive
          · exact (stopAt_bounds start p stop).2.2.1
          · have lower := ih start.next true later p nextLive
            omega

private theorem output_false (high : Bool) (start : Seam) (slots : List Slot) (later : Nat) :
    agreeWithin 1 (probe (finish start slots) later)
      (evolve (rule high) (duration slots+later) (initial start slots false)) emptyConfig := by
  rw [no_payload,show start.clock+↑(duration slots+later) = (finish start slots).clock+later by rw [finish_clock]; omega]
  exact empty_port high start slots later

/-- The single-plane stopped relay computes arbitrary-length conjunction
    with zero waits and all input bits free. The port is exact in every phase. -/
theorem zeroWait_output (high : Bool) (start : Seam) (bits : List Bool) (payload : Bool) (later : Nat) :
    let slots := zeroSlots bits
    agreeWithin 1 (probe (finish start slots) later)
      (evolve (rule high) (duration slots+later) (initial start slots payload))
      (fun p => (payload && bits.all id) && orbit false (finish start slots).anchor later p) := by
  dsimp only
  induction bits generalizing start payload with
  | nil =>
    cases payload
    · exact output_false high start [] later
    · simp only [zeroSlots,List.map_nil,finish,duration,Nat.zero_add]
      rw [no_slots]
      intro p _
      simp
  | cons head bits ih =>
    cases payload
    · exact output_false high start (zeroSlots (head::bits)) later
    · let rest := zeroSlots bits
      let slots := zeroSlots (head::bits)
      let tip := finish start.next rest
      have cut : finish start slots = tip := by simp [slots,zeroSlots,finish,wait_zero,tip,rest]
      have elapsed : duration slots+later = 71+(duration rest+later) := by
        change 71+duration rest+later = _
        omega
      intro p near
      change within 1 (probe (finish start slots) later) p at near
      rw [cut] at near
      have lower := (probe_geometry start.next rest later p near).1
      have moved := finish_longitudinal start.next rest
      have first := advance_zero start
      have gone : stopAt start p = false := by
        apply Bool.eq_false_iff.mpr
        intro live
        have upper := (stopAt_bounds start p live).2.2.2
        change longitudinal tip.anchor+2*↑(later/4)-19 ≤ longitudinal p at lower
        change 2*longitudinal tip.anchor = _ at moved
        omega
      cases head
      · change evolve (rule high) (duration slots+later) (initial start (⟨0,false⟩::rest) true) p = _
        rw [skip_zero_wait]
        have clock : start.clock+↑(duration slots+later) = tip.clock+later := by
          rw [elapsed,show tip.clock = start.next.clock+duration rest from finish_clock _ _]
          omega
        have noRest := empty_port high start.next rest later p near
        change trace high start.next rest (tip.clock+later) p = false at noRest
        have away : orbit false start.anchor (↑(duration slots+later) : Int) p = false := by
          apply Bool.eq_false_iff.mpr
          intro live
          have band := (orbit_geometry false start.anchor (duration slots+later : Nat) p live).1
          have far := (probe_geometry start.next rest later p near).2
          omega
        simp only [configOr,gone,away,clock,noRest,Bool.false_or,List.all_cons,id,Bool.true_and,Bool.false_and]
      · change evolve (rule high) (duration slots+later) (initial start (⟨0,true⟩::rest) true) p = _
        rw [elapsed,evolve_add,pass_zero_wait,previous_stop high start _ _ (fun n _ q live =>
          zeroWait_lower high start.next bits true n q live)]
        have value := ih start.next true p near
        simpa [configOr,gone,zeroSlots,finish,wait_zero,rest,tip] using value

private def laneRead (high : Bool) (clock : Int) (p : Point) : List Station → Bool
  | [] => false
  | head::tail =>
    if transverse head.seam.anchor-9 ≤ transverse p ∧ transverse p ≤ transverse head.seam.anchor-6 then
      head.atClock high clock p
    else laneRead high clock p tail

private theorem laneRead_exact (high : Bool) (clock : Int) (p : Point) (pieces : List Station)
    (ordered : pieces.Pairwise Ordered) :
    laneRead high clock p pieces = overlay (pieces.map fun station => station.atClock high clock) p := by
  induction pieces with
  | nil => rfl
  | cons head tail prior =>
    obtain ⟨after,orderedTail⟩ := List.pairwise_cons.mp ordered
    change (if _ then _ else _) = (head.atClock high clock p || overlay (tail.map fun station => station.atClock high clock) p)
    split
    · rename_i inLane
      have rest : overlay (tail.map fun station => station.atClock high clock) p = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        obtain ⟨piece,used,live⟩ := overlay_live.mp hit
        obtain ⟨station,member,rfl⟩ := List.mem_map.mp used
        have lanes := (after station member).2.1
        have ceiling := (station.atClock_bounds high clock p live).1.2
        omega
      simp [rest]
    · rename_i outOfLane
      have inactive : head.atClock high clock p = false := by
        apply Bool.eq_false_iff.mpr
        intro live
        exact outOfLane (head.atClock_bounds high clock p live).1
      simp only [inactive,Bool.false_or]
      exact prior orderedTail

/-- An exact point query for pure return traffic. The transverse lookup
    evaluates at most one station for the queried cell. -/
def traceAt (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) : Config :=
  fun p => laneRead high clock p (plan start slots)

theorem traceAt_exact (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) :
    traceAt high start slots clock = trace high start slots clock := by
  funext p
  exact laneRead_exact high clock p _ (ordered start slots)

private def pendingAt (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) : Config :=
  match slots with
  | [] => emptyConfig
  | head::tail => configOr ((Receiver.mk (start.wait head.gap) head.present).atClock clock)
    (traceAt high (start.wait head.gap).next tail clock)

private theorem pendingAt_exact (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) :
    pendingAt high start slots clock = pending high start slots clock := by
  cases slots <;> simp [pendingAt,pending,traceAt_exact]

/-- Whole-plane point evaluator for the zero-wait protocol. It scans a
    finite list of slots, replaying at most one bounded contact or absorption. -/
def query (high : Bool) : Seam → List Bool → Bool → Nat → Config
  | start, [], payload, tick => if payload then orbit false start.anchor tick else emptyConfig
  | start, bit::tail, false, tick => traceAt high start (zeroSlots (bit::tail)) (start.clock+tick)
  | start, false::tail, true, tick => configOr (configOr (stopAt start) (orbit false start.anchor tick))
    (traceAt high start.next (zeroSlots tail) (start.clock+tick))
  | start, true::tail, true, tick =>
    if tick ≤ 71 then configOr (shift start.anchor (contactFrame high (!tail.isEmpty) tick))
      (pendingAt high start.next (zeroSlots tail) (start.clock+tick))
    else configOr (stopAt start) (query high start.next tail true (tick-71))

theorem query_exact (high : Bool) (start : Seam) (bits : List Bool) (payload : Bool) (time : Nat) :
    evolve (rule high) time (initial start (zeroSlots bits) payload) = query high start bits payload time := by
  induction bits generalizing start payload time with
  | nil =>
    cases payload
    · exact no_payload high start [] time
    · exact no_slots high start time
  | cons bit tail ih =>
    cases payload
    · rw [no_payload,query,traceAt_exact]
    · cases bit
      · change evolve (rule high) time (initial start (⟨0,false⟩::zeroSlots tail) true) = _
        rw [skip_zero_wait,query,traceAt_exact]
      · change evolve (rule high) time (initial start (⟨0,true⟩::zeroSlots tail) true) = _
        by_cases early : time ≤ 71
        · rw [cluster_evolve high start (zeroSlots tail) time early,query,if_pos early,pendingAt_exact,
              clusterAt,evolve_shift,contactFrame_exact high _ time early]
          have vacant : (zeroSlots tail).isEmpty = tail.isEmpty := by cases tail <;> rfl
          rw [vacant]
        · rw [query,if_neg early]
          have elapsed : time = 71+(time-71) := by omega
          rw [show evolve (rule high) time (initial start (⟨0,true⟩::zeroSlots tail) true) =
            evolve (rule high) (71+(time-71)) (initial start (⟨0,true⟩::zeroSlots tail) true) from
              congrArg (fun t => evolve (rule high) t (initial start (⟨0,true⟩::zeroSlots tail) true)) elapsed,
            evolve_add,pass_zero_wait]
          rw [previous_stop high start _ _ (fun n _ p live => zeroWait_lower high start.next tail true n p live),ih]

/-- The initial placement can be read at any signed clock before the seam,
    and then evolved by the same exact local station evaluator. -/
theorem launch_exact (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (early : clock ≤ start.clock) (time : Nat) :
    evolve (rule high) time (configOr (stops start slots) (controls (schedule start slots) clock)) =
      traceAt high start slots (clock+time) := by
  rw [← trace_before high start slots clock early,evolve_exact,traceAt_exact]

/-- A persistently bounded rear may be adjoined without changing any part
    of the stopped zero-wait protocol. -/
theorem zeroWait_joinBehind (high : Bool) (start : Seam) (bits : List Bool) (payload : Bool) (rear : Config)
    (bounded : ∀ time, DiagonalBound (longitudinal start.anchor-33) (evolve (rule high) time rear))
    (time : Nat) :
    evolve (rule high) time (configOr rear (initial start (zeroSlots bits) payload)) =
      configOr (evolve (rule high) time rear) (query high start bits payload time) := by
  rw [← query_exact]
  apply evolve_configOr_until (by cases high <;> decide)
  intro t _ a b aliveA aliveB near
  have back := bounded t a aliveA
  have front := zeroWait_lower high start bits payload t b aliveB
  unfold longitudinal at back front
  omega

theorem zeroWait_output_joinBehind (high : Bool) (start : Seam) (bits : List Bool) (payload : Bool) (rear : Config)
    (bounded : ∀ time, DiagonalBound (longitudinal start.anchor-33) (evolve (rule high) time rear))
    (later : Nat) :
    let slots := zeroSlots bits
    agreeWithin 1 (probe (finish start slots) later)
      (evolve (rule high) (duration slots+later) (configOr rear (initial start slots payload)))
      (fun p => (payload && bits.all id) && orbit false (finish start slots).anchor later p) := by
  dsimp only
  rw [zeroWait_joinBehind high start bits payload rear bounded,← query_exact]
  intro p near
  have absent : evolve (rule high) (duration (zeroSlots bits)+later) rear p = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have edge := bounded _ p live
    have target := (probe_geometry start (zeroSlots bits) later p near).1
    have moved := finish_longitudinal start (zeroSlots bits)
    omega
  simpa only [configOr,absent,Bool.false_or] using zeroWait_output high start bits payload later p near

end CVLab.StoppedRelayNetwork
