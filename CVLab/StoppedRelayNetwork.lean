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

private theorem Station.before_event (high : Bool) (station : Station) (clock : Int) (early : clock ≤ station.event) :
    station.atClock high clock = configOr station.stop
      ((Receiver.mk (station.seam.wait station.slot.gap) station.slot.present).atClock clock) := by
  unfold Station.atClock Station.stop Receiver.atClock
  rw [returnAt_before high station.slot.present (clock-station.event) (by omega)]
  have raw := Station.raw station clock
  cases on : station.slot.present
  · funext p
    simp [on,shift,configOr,emptyConfig]
  · simp only [on,if_true]
    funext p
    have atPoint := congrFun raw p
    exact congrArg (fun b => shift station.seam.anchor (finitePattern stopCells) p || b) atPoint

private theorem Station.before (high : Bool) (station : Station) (clock : Int) (early : clock ≤ station.seam.clock) :
    station.atClock high clock = configOr station.stop
      ((Receiver.mk (station.seam.wait station.slot.gap) station.slot.present).atClock clock) := by
  apply station.before_event high clock
  unfold Station.event
  omega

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

def firstStop (start : Seam) (slots : List Slot) : Config := if slots.isEmpty then emptyConfig else stopAt start

theorem firstStop_at (start : Seam) (slots : List Slot) :
    firstStop start slots = if !slots.isEmpty then shift start.anchor (finitePattern stopCells) else emptyConfig := by
  cases slots <;> rfl

def pending (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) : Config :=
  match slots with
  | [] => emptyConfig
  | head::tail => configOr ((Receiver.mk (start.wait head.gap) head.present).atClock clock)
    (trace high (start.wait head.gap).next tail clock)

private def pendingLimit (start : Seam) : List Slot → Int
  | [] => start.clock
  | head::_ => (Station.mk start head).event

private theorem pending_room (start : Seam) (slots : List Slot) : start.clock ≤ pendingLimit start slots := by
  cases slots <;> simp [pendingLimit,Station.event] <;> omega

private theorem trace_first_stop_until (high : Bool) (start : Seam) (slots : List Slot) (clock : Int)
    (early : clock ≤ pendingLimit start slots) :
    trace high start slots clock = configOr (firstStop start slots) (pending high start slots clock) := by
  cases slots with
  | nil => rfl
  | cons head tail =>
    change configOr ((Station.mk start head).atClock high clock) _ = configOr (stopAt start) _
    rw [Station.before_event high ⟨start,head⟩ clock early]
    funext p
    simp [configOr,Station.stop,stopAt,pending,Bool.or_assoc,trace] <;> rfl

theorem trace_first_stop (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (early : clock ≤ start.clock) :
    trace high start slots clock = configOr (firstStop start slots) (pending high start slots clock) :=
  trace_first_stop_until high start slots clock (Int.le_trans early (pending_room start slots))

private theorem pending_step (high : Bool) (start : Seam) (slots : List Slot) (clock : Int)
    (early : clock ≤ pendingLimit start slots) :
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
      rw [Station.before_event high ⟨start,head⟩ clock early]
      exact Bool.or_eq_true_iff.mpr (Or.inr liveA)
    change step (rule high) (configOr (rx.atClock clock) (trace high next tail clock)) = _
    rw [step_configOr_oppositeCorners (supported high) apart,receiver_step]
    have after := evolve_exact high next tail clock 1
    change step (rule high) (trace high next tail clock) = trace high next tail (clock+1) at after
    rw [after]
    rfl

private theorem pending_evolve (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (time : Nat)
    (early : clock+time ≤ pendingLimit start slots) :
    evolve (rule high) time (pending high start slots clock) = pending high start slots (clock+time) := by
  induction time with
  | zero => simp [evolve]
  | succ tick ih =>
    rw [evolve,ih (by omega),pending_step high start slots (clock+tick) (by omega),Int.natCast_succ,Int.add_assoc]

/-- The launches can run independently of the first eater up to the
    starting seam. The later eaters remain in the pending configuration. -/
theorem evolve_pending_before (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (time : Nat)
    (early : clock+time ≤ start.clock) :
    evolve (rule high) time (pending high start slots clock) = pending high start slots (clock+time) :=
  pending_evolve high start slots clock time (Int.le_trans early (pending_room start slots))

theorem stops_bounds (start : Seam) (slots : List Slot) (p : Point) (live : stops start slots p = true) :
    longitudinal start.anchor-28 ≤ longitudinal p ∧ transverse p ≤ transverse start.anchor-7 := by
  obtain ⟨cfg,used,here⟩ := overlay_live.mp live
  obtain ⟨station,member,rfl⟩ := List.mem_map.mp used
  have before := fromStart start slots station member
  have bounds := stopAt_bounds station.seam p here
  omega

/-- Before the seam, every pending cell belongs to an eastern launch or
    to an eater at least one lane past the first. -/
theorem pending_before_bounds (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (early : clock ≤ start.clock)
    (p : Point) (live : pending high start slots clock p = true) :
    start.anchor.1+19+(start.clock-clock)/4 ≤ p.1 ∨ transverse p ≤ transverse start.anchor-13 := by
  cases slots with
  | nil => cases live
  | cons head tail =>
    let next := (start.wait head.gap).next
    have advance := advance start head.gap
    change _ ∧ transverse next.anchor = _ ∧ _ ∧ next.clock = _ at advance
    have before : clock ≤ next.clock := by omega
    change configOr ((Receiver.mk (start.wait head.gap) head.present).atClock clock) (trace high next tail clock) p = true at live
    rw [trace_before high next tail clock before] at live
    rcases Bool.or_eq_true_iff.mp live with receiver | remaining
    · have active : controls (schedule start (head::tail)) clock p = true := Bool.or_eq_true_iff.mpr (Or.inl receiver)
      exact Or.inl (launchers_east start (head::tail) clock p active)
    · rcases Bool.or_eq_true_iff.mp remaining with static | receiver
      · have lane := (stops_bounds next tail p static).2
        exact Or.inr (by omega)
      · have active : controls (schedule start (head::tail)) clock p = true := Bool.or_eq_true_iff.mpr (Or.inr receiver)
        exact Or.inl (launchers_east start (head::tail) clock p active)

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

private theorem wait_geometry (start : Seam) (gap : Nat) :
    longitudinal (start.wait gap).anchor = longitudinal start.anchor+2*(gap : Int) ∧
      transverse (start.wait gap).anchor = transverse start.anchor ∧
      (start.wait gap).clock = start.clock+4*(gap : Int) := by
  have p : (start.wait gap).anchor = (start.anchor.1+gap,start.anchor.2+gap) := rfl
  have c : (start.wait gap).clock = start.clock+4*(gap : Int) := rfl
  simp only [p,c,longitudinal,transverse,Prod.fst,Prod.snd,and_true]
  omega

private def clusterAt (own : Bool) (start : Seam) (tail : List Slot) : Config :=
  shift start.anchor (finitePattern (contactProgram own (!tail.isEmpty)))

private theorem next_sub (start : Seam) (p : Point) : sub (sub p start.anchor) (15,21) = sub p start.next.anchor := by
  have a : start.next.anchor = add start.anchor (15,21) := rfl
  rw [a]
  apply Prod.ext <;> simp only [sub,add,Prod.fst,Prod.snd] <;> omega

private theorem sub_zero (p : Point) : sub p (0,0) = p := by apply Prod.ext <;> simp [sub]

private theorem cluster_seed_at (own : Bool) (start : Seam) (tail : List Slot) :
    clusterAt own start tail = configOr (if own then stopAt start else emptyConfig)
      (configOr (firstStop start.next tail) (configOr (signal start.anchor) (orbit true start.anchor 0))) := by
  unfold clusterAt
  rw [contact_seed_program]
  cases own <;> cases tail <;> funext p <;>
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

theorem trace_bounds (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (p : Point)
    (live : trace high start slots clock p = true) :
    longitudinal start.anchor-28 ≤ longitudinal p ∧ transverse p ≤ transverse start.anchor-6 := by
  obtain ⟨cfg,used,here⟩ := overlay_live.mp live
  obtain ⟨s,member,rfl⟩ := List.mem_map.mp used
  have order := fromStart start slots s member
  have bounds := s.atClock_bounds high clock p here
  dsimp only at bounds
  omega

/-- A return trace cell is either inside the recessed lane or beyond the
    incoming characteristic of the first seam. -/
theorem trace_recessed (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (p : Point)
    (live : trace high start slots clock p = true) :
    transverse p ≤ transverse start.anchor-7 ∨ start.key+87 ≤ 2*longitudinal p+clock := by
  obtain ⟨cfg,used,here⟩ := overlay_live.mp live
  obtain ⟨s,member,rfl⟩ := List.mem_map.mp used
  have order := fromStart start slots s member
  have bounds := (s.atClock_bounds high clock p here).2.2.2
  unfold Station.key at bounds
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

private theorem approach_evolve (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot)
    (time : Nat) (early : time ≤ 4*gap) :
    evolve (rule high) time (initial start (⟨gap,true⟩::tail) true) =
      configOr (configOr (stopAt start) (orbit false start.anchor time))
        (pending high start (⟨gap,true⟩::tail) (start.clock+time)) := by
  let slots : List Slot := ⟨gap,true⟩::tail
  let cut := start.wait gap
  let next := cut.next
  let rx : Receiver := ⟨cut,true⟩
  have shape : initial start slots true =
      configOr (configOr (stopAt start) (signal start.anchor)) (pending high start slots start.clock) := by
    rw [initial_trace high,trace_first_stop high start slots start.clock (Int.le_refl _)]
    change configOr (signal start.anchor) (configOr (stopAt start) _) = _
    funext p
    simp [configOr,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]
  have limit : pendingLimit start slots = start.clock+8*(gap : Int) := rfl
  have advanceEdge := advance start gap
  change longitudinal next.anchor = _ ∧ transverse next.anchor = _ ∧ _ at advanceEdge
  have past (tick : Nat) (before : tick < time) :
      StencilSeparate (evolve (rule high) tick (configOr (stopAt start) (signal start.anchor)))
        (evolve (rule high) tick (pending high start slots start.clock)) := by
    intro a b liveA liveB near
    rw [stop_signal_evolve] at liveA
    rw [pending_evolve high start slots start.clock tick (by rw [limit]; omega)] at liveB
    change configOr (rx.atClock (start.clock+tick)) (trace high next tail (start.clock+tick)) b = true at liveB
    rcases Bool.or_eq_true_iff.mp liveB with receiver | later
    · have launch := (receiver_bounds rx (start.clock+tick) b receiver).1
      change cut.key+93 ≤ 2*longitudinal b+(start.clock+↑tick) at launch
      rw [show cut.key = start.key+8*(gap : Int) from receiver_key start gap] at launch
      rcases Bool.or_eq_true_iff.mp liveA with static | forward
      · have maxA := (stopAt_bounds start a static).2.2.2
        unfold Seam.key at launch
        unfold longitudinal at maxA launch
        omega
      · have maxA := (orbit_geometry false start.anchor tick a forward).2.2.2
        unfold Seam.key at launch
        unfold longitudinal at maxA launch
        omega
    · have remaining := trace_bounds high next tail (start.clock+tick) b later
      rcases Bool.or_eq_true_iff.mp liveA with static | forward
      · have maxA := (stopAt_bounds start a static).2.2.2
        unfold longitudinal at maxA remaining advanceEdge
        omega
      · have laneA := (orbit_geometry false start.anchor tick a forward).1
        unfold transverse at laneA remaining advanceEdge
        omega
  rw [shape,evolve_configOr_until (by cases high <;> decide) _ _ time past,
    stop_signal_evolve,pending_evolve high start slots start.clock time (by rw [limit]; omega)]

private def contactBody (start : Seam) (gap : Nat) (tail : List Slot) : Config :=
  if gap = 0 then clusterAt true (start.wait gap) tail
  else configOr (stopAt start) (clusterAt false (start.wait gap) tail)

private theorem body_seed (start : Seam) (gap : Nat) (tail : List Slot) :
    let cut := start.wait gap
    contactBody start gap tail = configOr (stopAt start) (configOr (firstStop cut.next tail)
      (configOr (signal cut.anchor) (orbit true cut.anchor 0))) := by
  dsimp only
  by_cases zero : gap = 0
  · subst gap
    simp only [contactBody,if_pos rfl,wait_zero,cluster_seed_at,if_true]
  · simp only [contactBody,if_neg zero,cluster_seed_at,Bool.false_eq_true,if_false]
    rfl

private theorem stopAt_still (high : Bool) (start : Seam) (time : Nat) :
    evolve (rule high) time (stopAt start) = stopAt start := by
  simp only [stopAt,evolve_shift,stable]

private theorem shifted_bounds (high own : Bool) (cut : Seam) (tail : List Slot)
    (time : Nat) (early : time ≤ 71) (p : Point)
    (live : evolve (rule high) time (clusterAt own cut tail) p = true) :
    longitudinal cut.anchor+(if own then (-28 : Int) else -19) ≤ longitudinal p ∧
      longitudinal p ≤ longitudinal cut.anchor+50 ∧ transverse cut.anchor-15 ≤ transverse p := by
  rw [clusterAt,evolve_shift] at live
  have range := contact_bounds_program high own (!tail.isEmpty) time early (sub p cut.anchor) live
  simp only [longitudinal,transverse,sub,Prod.fst,Prod.snd] at range ⊢
  omega

private theorem body_positive (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot)
    (positive : gap ≠ 0) (time : Nat) (early : time ≤ 71) :
    evolve (rule high) time (contactBody start gap tail) =
      configOr (stopAt start) (evolve (rule high) time (clusterAt false (start.wait gap) tail)) := by
  have apart (tick : Nat) (before : tick < time) :
      StencilSeparate (evolve (rule high) tick (stopAt start))
        (evolve (rule high) tick (clusterAt false (start.wait gap) tail)) := by
    intro a b liveA liveB near
    rw [stopAt_still] at liveA
    have left := (stopAt_bounds start a liveA).2.2.2
    have right := (shifted_bounds high false (start.wait gap) tail tick (by omega) b liveB).1
    have advance := (wait_geometry start gap).1
    unfold longitudinal at left right advance
    simp only [Bool.false_eq_true,if_false] at right
    omega
  rw [contactBody,if_neg positive,evolve_configOr_until (by cases high <;> decide) _ _ time apart,stopAt_still]

private theorem body_bounds (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot)
    (time : Nat) (early : time ≤ 71) (p : Point)
    (live : evolve (rule high) time (contactBody start gap tail) p = true) :
    longitudinal start.anchor-28 ≤ longitudinal p ∧
      longitudinal p ≤ longitudinal (start.wait gap).anchor+50 ∧ transverse (start.wait gap).anchor-15 ≤ transverse p := by
  have waits := wait_geometry start gap
  by_cases zero : gap = 0
  · rw [contactBody,if_pos zero] at live
    have bounds := shifted_bounds high true (start.wait gap) tail time early p live
    simp only [if_true] at bounds
    omega
  · rw [body_positive high start gap tail zero time early] at live
    rcases Bool.or_eq_true_iff.mp live with static | contact
    · have bounds := stopAt_bounds start p static
      omega
    · have bounds := shifted_bounds high false (start.wait gap) tail time early p contact
      simp only [Bool.false_eq_true,if_false] at bounds
      omega

private theorem contact_evolve (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot)
    (time : Nat) (early : time ≤ 71) :
    let cut := start.wait gap
    evolve (rule high) (4*gap+time) (initial start (⟨gap,true⟩::tail) true) =
      configOr (evolve (rule high) time (contactBody start gap tail))
        (pending high cut.next tail (cut.clock+time)) := by
  let cut := start.wait gap
  have waitClock : start.clock+↑(4*gap : Nat) = cut.clock := by
    have clocks := (wait_geometry start gap).2.2
    change cut.clock = _ at clocks
    omega
  have nextClock : cut.next.clock = cut.clock+71 := (advance_zero cut).2.2.2
  have pendingRoom := pending_room cut.next tail
  have combine : evolve (rule high) (4*gap) (initial start (⟨gap,true⟩::tail) true) =
      configOr (contactBody start gap tail) (pending high cut.next tail cut.clock) := by
    rw [approach_evolve high start gap tail (4*gap) (Nat.le_refl _),waitClock]
    rw [show ((4*gap : Nat) : Int) = 4*(gap : Int) by omega,orbit_cycles]
    change configOr (configOr (stopAt start) (signal cut.anchor))
      (configOr ((Receiver.mk cut true).atClock cut.clock) (trace high cut.next tail cut.clock)) = _
    rw [trace_first_stop high cut.next tail cut.clock (by omega),body_seed]
    funext p
    simp [Receiver.atClock,configOr,Int.sub_self,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm,cut]
  dsimp only
  rw [evolve_add,combine,evolve_configOr_until_oppositeCorners (supported high) _ _ time (fun tick inside a b liveA liveB near => by
    rw [pending_evolve high cut.next tail cut.clock tick (by omega)] at liveB
    have range := pending_clear high cut tail tick (by omega) b liveB
    have localBounds := body_bounds high start gap tail tick (by omega) a liveA
    change _ ∧ longitudinal a ≤ longitudinal cut.anchor+50 ∧ transverse cut.anchor-15 ≤ transverse a at localBounds
    unfold longitudinal transverse at range localBounds
    omega),pending_evolve high cut.next tail cut.clock time (by omega)]

private theorem body_exit (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot) :
    let cut := start.wait gap
    evolve (rule high) 71 (contactBody start gap tail) =
      configOr (stopAt start) (configOr (firstStop cut.next tail) (signal cut.next.anchor)) := by
  dsimp only
  by_cases zero : gap = 0
  · subst gap
    rw [contactBody,if_pos rfl,wait_zero,clusterAt,evolve_shift,contact_exit_program]
    cases tail <;> funext p <;>
      simp [configOr,shift,stopAt,firstStop,signal,next_sub,emptyConfig]
  · rw [body_positive high start gap tail zero 71 (by decide),clusterAt,evolve_shift,contact_exit_program]
    cases tail <;> funext p <;>
      simp [configOr,shift,stopAt,firstStop,signal,next_sub,emptyConfig]

/-- One enabled contact hands off the usual carrier and keeps the eater
    at the seam before the wait, for every nonnegative wait. -/
theorem pass_slot (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot) :
    evolve (rule high) (4*gap+71) (initial start (⟨gap,true⟩::tail) true) =
      configOr (stopAt start) (initial (start.wait gap).next tail true) := by
  let cut := start.wait gap
  have clock : cut.clock+(71 : Nat) = cut.next.clock := (advance_zero cut).2.2.2.symm
  rw [contact_evolve high start gap tail 71 (by decide),body_exit,clock,initial_trace high,
    trace_first_stop high cut.next tail cut.next.clock (Int.le_refl _)]
  funext p
  simp [configOr,cut,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]

theorem pass_zero_wait (high : Bool) (start : Seam) (tail : List Slot) :
    evolve (rule high) 71 (initial start (⟨0,true⟩::tail) true) =
      configOr (stopAt start) (initial start.next tail true) := by
  simpa [wait_zero] using pass_slot high start 0 tail

/-- With no receiver in the first slot, its forward carrier keeps the old
    lane while every remaining receiver follows the independent return trace. -/
theorem skip_slot (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot) (time : Nat) :
    evolve (rule high) time (initial start (⟨gap,false⟩::tail) true) =
      configOr (configOr (stopAt start) (orbit false start.anchor time)) (trace high (start.wait gap).next tail (start.clock+time)) := by
  have shape : initial start (⟨gap,false⟩::tail) true =
      configOr (configOr (stopAt start) (signal start.anchor)) (trace high (start.wait gap).next tail start.clock) := by
    rw [initial_trace high]
    change configOr (signal start.anchor) (configOr (stopAt start)
      (trace high (start.wait gap).next tail start.clock)) = _
    funext p
    simp [configOr,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]
  rw [shape,evolve_configOr_until (by cases high <;> decide) _ _ time (fun tick _ a b liveA liveB near => by
    rw [stop_signal_evolve] at liveA
    rw [evolve_exact] at liveB
    have ⟨lo,hi⟩ := trace_bounds high (start.wait gap).next tail (start.clock+tick) b liveB
    have advance := advance start gap
    dsimp only at advance
    rcases Bool.or_eq_true_iff.mp liveA with rest | forward
    · have h := (stopAt_bounds start a rest).2.2.2
      unfold longitudinal at lo h advance
      omega
    · have h := (orbit_geometry false start.anchor tick a forward).1
      unfold transverse at h hi advance
      omega),stop_signal_evolve,evolve_exact]

theorem skip_zero_wait (high : Bool) (start : Seam) (tail : List Slot) (time : Nat) :
    evolve (rule high) time (initial start (⟨0,false⟩::tail) true) =
      configOr (configOr (stopAt start) (orbit false start.anchor time)) (trace high start.next tail (start.clock+time)) := by
  simpa [wait_zero] using skip_slot high start 0 tail time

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

private theorem previous_stop (high : Bool) (start : Seam) (gap : Nat) (suffix : Config) (time : Nat)
    (bound : ∀ t < time, ∀ p, evolve (rule high) t suffix p = true → longitudinal (start.wait gap).next.anchor-28 ≤ longitudinal p) :
    evolve (rule high) time (configOr (stopAt start) suffix) = configOr (stopAt start) (evolve (rule high) time suffix) := by
  have still (t : Nat) : evolve (rule high) t (stopAt start) = stopAt start := by
    simp only [stopAt,evolve_shift,stable]
  rw [evolve_configOr_until (by cases high <;> decide) _ _ time (fun t early a b A B near => by
    rw [still] at A
    have nearStop := (stopAt_bounds start a A).2.2.2
    have live := bound t early b B
    have distance := (advance start gap).1
    unfold longitudinal at nearStop live distance
    omega),still]

/-- Every live cell of the stopped protocol stays ahead of a fixed
    diagonal of its first seam, for any wait and input assignment. -/
theorem lower (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool) (time : Nat) (p : Point)
    (live : evolve (rule high) time (initial start slots payload) p = true) :
    longitudinal start.anchor-28 ≤ longitudinal p := by
  induction slots generalizing start payload time p with
  | nil =>
    cases payload
    · rw [no_payload] at live
      cases live
    · rw [no_slots] at live
      exact orbit_lower start time p live
  | cons head rest ih =>
    cases payload
    · rw [no_payload] at live
      exact (trace_bounds high start _ _ p live).1
    · rcases head with ⟨gap,bit⟩
      let cut := start.wait gap
      let next := cut.next
      have progress := advance start gap
      change longitudinal next.anchor = _ ∧ _ ∧ _ at progress
      cases bit
      · rw [skip_slot] at live
        rcases Bool.or_eq_true_iff.mp live with old | more
        · rcases Bool.or_eq_true_iff.mp old with stop | forward
          · exact (stopAt_bounds start p stop).2.2.1
          · exact orbit_lower start time p forward
        · have y := (trace_bounds high next rest (start.clock+time) p more).1
          omega
      · by_cases approach : time ≤ 4*gap
        · rw [approach_evolve high start gap rest time approach] at live
          rcases Bool.or_eq_true_iff.mp live with leading | remaining
          · rcases Bool.or_eq_true_iff.mp leading with static | carrier
            · exact (stopAt_bounds start p static).2.2.1
            · exact orbit_lower start time p carrier
          · let all := (⟨gap,true⟩::rest : List Slot)
            have limit : pendingLimit start all = start.clock+8*(gap : Int) := rfl
            have inside : trace high start all (start.clock+time) p = true := by
              rw [trace_first_stop_until high start all (start.clock+time) (by rw [limit]; omega)]
              exact Bool.or_eq_true_iff.mpr (Or.inr remaining)
            exact (trace_bounds high start all _ p inside).1
        · by_cases contact : time ≤ 4*gap+71
          · let frame := time-4*gap
            have elapsed : time = 4*gap+frame := by dsimp [frame]; omega
            have inside : frame ≤ 71 := by dsimp [frame]; omega
            rw [elapsed,contact_evolve high start gap rest frame inside] at live
            rcases Bool.or_eq_true_iff.mp live with active | remains
            · exact (body_bounds high start gap rest frame inside p active).1
            · have clock := (advance_zero cut).2.2.2
              have remaining : trace high next rest (cut.clock+frame) p = true := by
                rw [trace_first_stop high next rest (cut.clock+frame) (by dsimp [next]; omega)]
                exact Bool.or_eq_true_iff.mpr (Or.inr remains)
              have lo := (trace_bounds high next rest _ p remaining).1
              omega
          · let later := time-(4*gap+71)
            have elapsed : time = (4*gap+71)+later := by dsimp [later]; omega
            rw [elapsed,evolve_add,pass_slot,previous_stop high start gap _ later (fun n _ q alive =>
              ih next true n q alive)] at live
            rcases Bool.or_eq_true_iff.mp live with stop | nextLive
            · exact (stopAt_bounds start p stop).2.2.1
            · have lo := ih next true later p nextLive
              omega

/-- Passing an enabled prefix leaves its absorbers behind, and the suffix
    starts with a clean signal at the advanced seam. -/
theorem passedPrefix_exact (high : Bool) (start : Seam) (first rest : List Slot)
    (enabled : first.all Slot.present = true) (age : Nat) :
    evolve (rule high) (duration first+age) (initial start (first++rest) true) =
      configOr (stops start first) (evolve (rule high) age (initial (finish start first) rest true)) := by
  induction first generalizing start with
  | nil =>
    funext p
    simp [duration,finish,stops,plan,overlay,emptyConfig,configOr]
  | cons head tail ih =>
    rcases head with ⟨gap,bit⟩
    have bits : bit = true ∧ tail.all Slot.present = true := by
      simpa only [List.all_cons,Slot.present,Bool.and_eq_true_iff] using enabled
    obtain ⟨rfl,on⟩ := bits
    let next := (start.wait gap).next
    simp only [duration,List.cons_append,finish]
    rw [Nat.add_assoc (4*gap+71),evolve_add,pass_slot,previous_stop high start gap _ _ (fun t _ p live =>
      lower high next (tail++rest) true t p live),ih next on]
    funext p
    simp only [stops,plan,List.map_cons,overlay,List.foldr_cons,configOr,Bool.or_assoc]
    rfl

theorem terminal_exact (high : Bool) (start : Seam) (slots : List Slot)
    (enabled : slots.all Slot.present = true) (age : Nat) :
    evolve (rule high) (duration slots+age) (initial start slots true) =
      configOr (stops start slots) (orbit false (finish start slots).anchor age) := by
  simpa only [List.append_nil,no_slots] using passedPrefix_exact high start slots [] enabled age

/-- Every absorber belonging to a prefix lies behind the next seam. -/
theorem stops_behind_finish (start : Seam) (slots : List Slot) :
    DiagonalBound (longitudinal (finish start slots).anchor-58) (stops start slots) := by
  intro p live
  induction slots generalizing start with
  | nil => cases live
  | cons head tail ih =>
    let next := (start.wait head.gap).next
    have nextLong : longitudinal next.anchor = longitudinal start.anchor+2*(head.gap : Int)+36 :=
      (advance start head.gap).1
    change configOr (stopAt start) (stops next tail) p = true at live
    change longitudinal p ≤ longitudinal (finish next tail).anchor-58
    rcases Bool.or_eq_true_iff.mp live with headLive | tailLive
    · have rear := (stopAt_bounds start p headLive).2.2.2
      have finishLong := finish_longitudinal next tail
      omega
    · exact ih next tailLive

theorem disabled_trace (high : Bool) (start : Seam) (slots : List Slot) (clock : Int)
    (disabled : slots.all (fun slot => !slot.present) = true) :
    trace high start slots clock = stops start slots := by
  induction slots generalizing start with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨gap,bit⟩
    have bits : (!bit) = true ∧ tail.all (fun slot => !slot.present) = true := by
      simpa only [List.all_cons,Slot.present,Bool.and_eq_true_iff] using disabled
    have off : bit = false := by
      cases bit
      · rfl
      · have impossible := bits.1
        cases impossible
    subst bit
    let next := (start.wait gap).next
    change configOr (stopAt start) (trace high next tail clock) = configOr (stopAt start) (stops next tail)
    rw [ih next bits.2]

theorem disabled_exact (high : Bool) (start : Seam) (slots : List Slot) (time : Nat)
    (disabled : slots.all (fun slot => !slot.present) = true) :
    evolve (rule high) time (initial start slots false) = stops start slots := by
  rw [no_payload,disabled_trace high start slots _ disabled]

theorem zeroWait_lower (high : Bool) (start : Seam) (bits : List Bool) (payload : Bool) (time : Nat) (p : Point)
    (live : evolve (rule high) time (initial start (zeroSlots bits) payload) p = true) :
    longitudinal start.anchor-28 ≤ longitudinal p :=
  lower high start (zeroSlots bits) payload time p live

private theorem output_false (high : Bool) (start : Seam) (slots : List Slot) (later : Nat) :
    agreeWithin 1 (probe (finish start slots) later)
      (evolve (rule high) (duration slots+later) (initial start slots false)) emptyConfig := by
  rw [no_payload,show start.clock+↑(duration slots+later) = (finish start slots).clock+later by rw [finish_clock]; omega]
  exact empty_port high start slots later

/-- The single-plane stopped relay computes conjunction with arbitrary
    waits and independent choices for the carrier and each receiver. -/
theorem output (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool) (later : Nat) :
    agreeWithin 1 (probe (finish start slots) later)
      (evolve (rule high) (duration slots+later) (initial start slots payload))
      (fun p => (payload && slots.all Slot.present) && orbit false (finish start slots).anchor later p) := by
  induction slots generalizing start payload with
  | nil =>
    cases payload
    · exact output_false high start [] later
    · simp only [finish,duration,Nat.zero_add]
      rw [no_slots]
      intro p _
      rfl
  | cons head rest ih =>
    cases payload
    · exact output_false high start (head::rest) later
    · rcases head with ⟨gap,bit⟩
      let next := (start.wait gap).next
      let tip := finish next rest
      let slots := (⟨gap,bit⟩::rest : List Slot)
      have elapsed : duration slots+later = (4*gap+71)+(duration rest+later) := by
        change (4*gap+71)+duration rest+later = _
        omega
      intro p near
      change within 1 (probe tip later) p at near
      have lower := (probe_geometry next rest later p near).1
      have moved := finish_longitudinal next rest
      have first := advance start gap
      change longitudinal next.anchor = _ ∧ transverse next.anchor = _ ∧ _ ∧ next.clock = _ at first
      have gone : stopAt start p = false := by
        apply Bool.eq_false_iff.mpr
        intro live
        have upper := (stopAt_bounds start p live).2.2.2
        change longitudinal tip.anchor+2*↑(later/4)-19 ≤ longitudinal p at lower
        change 2*longitudinal tip.anchor = _ at moved
        omega
      cases bit
      · change evolve (rule high) (duration slots+later) (initial start (⟨gap,false⟩::rest) true) p = _
        rw [skip_slot]
        have clock : start.clock+↑(duration slots+later) = tip.clock+later := by
          rw [elapsed,show tip.clock = next.clock+duration rest from finish_clock _ _]
          omega
        have noRest := empty_port high next rest later p near
        change trace high next rest (tip.clock+later) p = false at noRest
        have away : orbit false start.anchor (↑(duration slots+later) : Int) p = false := by
          apply Bool.eq_false_iff.mpr
          intro live
          have band := (orbit_geometry false start.anchor (duration slots+later : Nat) p live).1
          have far := (probe_geometry next rest later p near).2
          omega
        simp only [configOr,gone,away,clock,noRest,Bool.false_or,List.all_cons,id,Bool.true_and,Bool.false_and]
        exact noRest
      · change evolve (rule high) (duration slots+later) (initial start (⟨gap,true⟩::rest) true) p =
          ((true && (⟨gap,true⟩::rest : List Slot).all Slot.present) && orbit false tip.anchor later p)
        rw [elapsed,evolve_add,pass_slot,previous_stop high start gap _ _ (fun n _ q live =>
          StoppedRelayNetwork.lower high next rest true n q live)]
        have value := ih next true p near
        simpa only [configOr,gone,Bool.false_or,List.all_cons,Slot.present,Bool.true_and] using value

theorem zeroWait_output (high : Bool) (start : Seam) (bits : List Bool) (payload : Bool) (later : Nat) :
    let slots := zeroSlots bits
    agreeWithin 1 (probe (finish start slots) later)
      (evolve (rule high) (duration slots+later) (initial start slots payload))
      (fun p => (payload && bits.all id) && orbit false (finish start slots).anchor later p) := by
  have all : (zeroSlots bits).all Slot.present = bits.all id := by
    simp [zeroSlots,List.all_map,Function.comp_def] <;> rfl
  simpa only [all] using output high start (zeroSlots bits) payload later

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

/-- Point query for the remaining receivers and all but the first stop. -/
def pendingAt (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) : Config :=
  match slots with
  | [] => emptyConfig
  | head::tail => configOr ((Receiver.mk (start.wait head.gap) head.present).atClock clock)
    (traceAt high (start.wait head.gap).next tail clock)

theorem pendingAt_exact (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) :
    pendingAt high start slots clock = pending high start slots clock := by
  cases slots <;> simp [pendingAt,pending,traceAt_exact]

private def bodyAt (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot) (time : Nat) : Config :=
  if gap = 0 then shift (start.wait gap).anchor (contactProgramFrame high true (!tail.isEmpty) time)
  else configOr (stopAt start) (shift (start.wait gap).anchor (contactProgramFrame high false (!tail.isEmpty) time))

private theorem bodyAt_exact (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot) (time : Nat)
    (inside : time ≤ 71) :
    evolve (rule high) time (contactBody start gap tail) = bodyAt high start gap tail time := by
  by_cases zero : gap = 0
  · rw [bodyAt,if_pos zero,contactBody,if_pos zero,clusterAt,evolve_shift,
      contactProgramFrame_exact high true _ time inside]
  · rw [bodyAt,if_neg zero,body_positive high start gap tail zero time inside,clusterAt,evolve_shift,
      contactProgramFrame_exact high false _ time inside]

/-- Whole-plane point evaluator. Waiting is evaluated by periodic flight
    and there is at most one bounded contact or absorption to replay. -/
def querySlots (high : Bool) : Seam → List Slot → Bool → Nat → Config
  | start, [], payload, tick => if payload then orbit false start.anchor tick else emptyConfig
  | start, head::tail, false, tick => traceAt high start (head::tail) (start.clock+tick)
  | start, ⟨gap,false⟩::tail, true, tick => configOr (configOr (stopAt start) (orbit false start.anchor tick))
      (traceAt high (start.wait gap).next tail (start.clock+tick))
  | start, ⟨gap,true⟩::tail, true, tick =>
    if tick ≤ 4*gap then configOr (configOr (stopAt start) (orbit false start.anchor tick))
      (pendingAt high start (⟨gap,true⟩::tail) (start.clock+tick))
    else if tick ≤ 4*gap+71 then configOr (bodyAt high start gap tail (tick-4*gap))
      (pendingAt high (start.wait gap).next tail (start.clock+tick))
    else configOr (stopAt start) (querySlots high (start.wait gap).next tail true (tick-(4*gap+71)))

theorem querySlots_exact (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool) (time : Nat) :
    evolve (rule high) time (initial start slots payload) = querySlots high start slots payload time := by
  induction slots generalizing start payload time with
  | nil =>
    cases payload
    · exact no_payload high start [] time
    · exact no_slots high start time
  | cons head tail ih =>
    cases payload
    · rw [no_payload,querySlots,traceAt_exact]
    · rcases head with ⟨gap,bit⟩
      cases bit
      · rw [skip_slot,querySlots,traceAt_exact]
      · rw [querySlots]
        by_cases approach : time ≤ 4*gap
        · rw [if_pos approach,approach_evolve high start gap tail time approach,pendingAt_exact]
        · rw [if_neg approach]
          by_cases early : time ≤ 4*gap+71
          · rw [if_pos early,pendingAt_exact,← bodyAt_exact high start gap tail _ (by omega)]
            let frame := time-4*gap
            have elapsed : time = 4*gap+frame := by dsimp [frame]; omega
            have sameClock : start.clock+(time : Int) = (start.wait gap).clock+frame := by
              have c := (wait_geometry start gap).2.2
              omega
            have drive := contact_evolve high start gap tail frame (by dsimp [frame]; omega)
            dsimp only at drive
            rw [sameClock,← drive,← elapsed]
          · rw [if_neg early]
            have elapsed : time = (4*gap+71)+(time-(4*gap+71)) := by omega
            rw [show evolve (rule high) time (initial start (⟨gap,true⟩::tail) true) =
                evolve (rule high) ((4*gap+71)+(time-(4*gap+71))) (initial start (⟨gap,true⟩::tail) true) from
                  congrArg (fun t => evolve (rule high) t (initial start (⟨gap,true⟩::tail) true)) elapsed,
                evolve_add,pass_slot,previous_stop high start gap _ _ (fun n _ p live =>
                  lower high (start.wait gap).next tail true n p live),ih]

theorem lastContact_exact (high : Bool) (start : Seam) (first : List Slot)
    (enabled : first.all Slot.present = true) (age : Nat) (during : age ≤ 71) :
    evolve (rule high) (duration first+age) (initial start (first++[⟨0,true⟩]) true) =
      configOr (stops start first) (shift (finish start first).anchor (contactProgramFrame high true false age)) := by
  rw [passedPrefix_exact high start first [⟨0,true⟩] enabled]
  have localStep := contact_evolve high (finish start first) 0 [] age during
  simp only [Nat.mul_zero,Nat.zero_add,wait_zero,pending] at localStep
  rw [bodyAt_exact high (finish start first) 0 [] age during,
    bodyAt,if_pos rfl,wait_zero] at localStep
  rw [localStep]
  funext p
  change (_ || (_ || false)) = (_ || _)
  simp

/-- The return network never leaves the depth-dependent corridor of
    the forward protocol. The bound is independent of gaps and clocks. -/
private theorem station_minLane (start : Seam) (slots : List Slot) (station : Station)
    (live : station ∈ plan start slots) :
    transverse start.anchor-6*((slots.length : Int)-1) ≤ transverse station.seam.anchor := by
  induction slots generalizing start with
  | nil => simp [plan] at live
  | cons head tail ih =>
    simp only [plan,List.mem_cons] at live
    rcases live with rfl | later
    · simp only [List.length_cons,Int.natCast_succ]
      omega
    · have rest := ih (start.wait head.gap).next later
      have next := (advance start head.gap).2.1
      simp only [List.length_cons,Int.natCast_succ]
      omega

theorem trace_band (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (p : Point)
    (live : trace high start slots clock p = true) :
    lowerBand start slots ≤ transverse p ∧ transverse p ≤ upperBand start := by
  obtain ⟨cfg,used,here⟩ := overlay_live.mp live
  obtain ⟨station,member,rfl⟩ := List.mem_map.mp used
  have range := (station.atClock_bounds high clock p here).1
  have lo := station_minLane start slots station member
  have hi := (fromStart start slots station member).2.1
  unfold lowerBand upperBand
  omega

theorem pending_band (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (p : Point)
    (live : pending high start slots clock p = true) :
    lowerBand start slots ≤ transverse p ∧ transverse p ≤ upperBand start := by
  cases slots with
  | nil => cases live
  | cons head tail =>
    change configOr ((Receiver.mk (start.wait head.gap) head.present).atClock clock)
      (trace high (start.wait head.gap).next tail clock) p = true at live
    have waitLane := (wait_geometry start head.gap).2.1
    have nextLane := (advance start head.gap).2.1
    rcases Bool.or_eq_true_iff.mp live with first | rest
    · have range := (receiver_bounds ⟨start.wait head.gap,head.present⟩ clock p first).2.2
      change transverse (start.wait head.gap).anchor-9 ≤ transverse p ∧
        transverse p ≤ transverse (start.wait head.gap).anchor-6 at range
      simp only [lowerBand,upperBand,List.length_cons,Int.natCast_succ]
      omega
    · obtain ⟨lo,hi⟩ := trace_band high (start.wait head.gap).next tail clock p rest
      simp only [lowerBand,upperBand,List.length_cons,Int.natCast_succ] at lo hi ⊢
      omega

private theorem body_band (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot)
    (time : Nat) (early : time ≤ 71) (p : Point) (live : bodyAt high start gap tail time p = true) :
    lowerBand start (⟨gap,true⟩::tail) ≤ transverse p ∧ transverse p ≤ upperBand start := by
  have lane := (wait_geometry start gap).2.1
  have localBand (own : Bool)
      (contactLive : shift (start.wait gap).anchor (contactProgramFrame high own (!tail.isEmpty) time) p = true) :
      lowerBand start (⟨gap,true⟩::tail) ≤ transverse p ∧ transverse p ≤ upperBand start := by
    rw [← contactProgramFrame_exact high own (!tail.isEmpty) time early] at contactLive
    have bounds := contact_lanes high own (!tail.isEmpty) time early (sub p (start.wait gap).anchor) contactLive
    unfold transverse at bounds lane
    unfold sub at bounds
    simp only [Prod.fst,Prod.snd] at bounds
    cases tail <;> simp only [lowerBand,upperBand,List.length_cons,List.length_nil,Int.natCast_succ,
      List.isEmpty_nil,List.isEmpty_cons,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] at bounds ⊢ <;>
      unfold transverse <;> omega
  by_cases noWait : gap = 0
  · rw [bodyAt,if_pos noWait] at live
    exact localBand true live
  · rw [bodyAt,if_neg noWait] at live
    rcases Bool.or_eq_true_iff.mp live with stop | contact
    · have bounds := (stopAt_bounds start p stop)
      simp only [lowerBand,upperBand,List.length_cons,Int.natCast_succ]
      omega
    · exact localBand false contact

theorem evolution_band (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool) (time : Nat) (p : Point)
    (live : evolve (rule high) time (initial start slots payload) p = true) :
    lowerBand start slots ≤ transverse p ∧ transverse p ≤ upperBand start := by
  rw [querySlots_exact] at live
  induction slots generalizing start payload time with
  | nil =>
    cases payload
    · cases live
    · obtain ⟨lo,hi,_,_⟩ := orbit_geometry false start.anchor time p live
      simpa [lowerBand,upperBand] using And.intro lo hi
  | cons head tail ih =>
    rcases head with ⟨gap,bit⟩
    let next := (start.wait gap).next
    have lane := (advance start gap).2.1
    have old (initialLive : configOr (stopAt start) (orbit false start.anchor time) p = true) :
        lowerBand start (⟨gap,bit⟩::tail) ≤ transverse p ∧ transverse p ≤ upperBand start := by
      rcases Bool.or_eq_true_iff.mp initialLive with stop | carrier
      · have limits := stopAt_bounds start p stop
        simp only [lowerBand,upperBand,List.length_cons,Int.natCast_succ]
        omega
      · obtain ⟨lo,hi,_,_⟩ := orbit_geometry false start.anchor time p carrier
        simp only [lowerBand,upperBand,List.length_cons,Int.natCast_succ]
        omega
    have transfer {flag : Bool}
        (fits : lowerBand next tail ≤ transverse p ∧ transverse p ≤ upperBand next) :
        lowerBand start (⟨gap,flag⟩::tail) ≤ transverse p ∧ transverse p ≤ upperBand start := by
      change transverse next.anchor = transverse start.anchor-6 at lane
      simp only [lowerBand,upperBand,List.length_cons,Int.natCast_succ] at fits ⊢
      omega
    cases payload
    · rw [querySlots,traceAt_exact] at live
      exact trace_band high start _ _ p live
    · cases bit
      · rw [querySlots,traceAt_exact] at live
        rcases Bool.or_eq_true_iff.mp live with here | after
        · exact old here
        · exact transfer (trace_band high next tail _ p after)
      · rw [querySlots] at live
        by_cases running : time ≤ 4*gap
        · rw [if_pos running,pendingAt_exact] at live
          rcases Bool.or_eq_true_iff.mp live with here | after
          · exact old here
          · exact pending_band high start _ _ p after
        · rw [if_neg running] at live
          by_cases meeting : time ≤ 4*gap+71
          · rw [if_pos meeting,pendingAt_exact] at live
            rcases Bool.or_eq_true_iff.mp live with here | after
            · exact body_band high start gap tail _ (by omega) p here
            · exact transfer (pending_band high next tail _ p after)
          · rw [if_neg meeting] at live
            rcases Bool.or_eq_true_iff.mp live with here | after
            · exact old (Bool.or_eq_true_iff.mpr (Or.inl here))
            · exact transfer (ih next true _ after)

def query (high : Bool) (start : Seam) (bits : List Bool) (payload : Bool) (time : Nat) : Config :=
  querySlots high start (zeroSlots bits) payload time

theorem query_exact (high : Bool) (start : Seam) (bits : List Bool) (payload : Bool) (time : Nat) :
    evolve (rule high) time (initial start (zeroSlots bits) payload) = query high start bits payload time :=
  querySlots_exact high start (zeroSlots bits) payload time

/-- The initial placement can be read at any signed clock before the seam,
    and then evolved by the same exact local station evaluator. -/
theorem launch_exact (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (early : clock ≤ start.clock) (time : Nat) :
    evolve (rule high) time (configOr (stops start slots) (controls (schedule start slots) clock)) =
      traceAt high start slots (clock+time) := by
  rw [← trace_before high start slots clock early,evolve_exact,traceAt_exact]

/-- A persistently bounded rear may be adjoined at a free seam without
    changing the stopped protocol, even with arbitrary waits. -/
theorem joinBehind (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool) (rear : Config)
    (bounded : ∀ time, DiagonalBound (longitudinal start.anchor-33) (evolve (rule high) time rear))
    (time : Nat) :
    evolve (rule high) time (configOr rear (initial start slots payload)) =
      configOr (evolve (rule high) time rear) (querySlots high start slots payload time) := by
  rw [← querySlots_exact]
  apply evolve_configOr_until (by cases high <;> decide)
  intro t _ a b aliveA aliveB near
  have back := bounded t a aliveA
  have front := lower high start slots payload t b aliveB
  unfold longitudinal at back front
  omega

theorem output_joinBehind (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool) (rear : Config)
    (bounded : ∀ time, DiagonalBound (longitudinal start.anchor-33) (evolve (rule high) time rear))
    (later : Nat) :
    agreeWithin 1 (probe (finish start slots) later)
      (evolve (rule high) (duration slots+later) (configOr rear (initial start slots payload)))
      (fun p => (payload && slots.all Slot.present) && orbit false (finish start slots).anchor later p) := by
  rw [joinBehind high start slots payload rear bounded,← querySlots_exact]
  intro p near
  have absent : evolve (rule high) (duration slots+later) rear p = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have edge := bounded _ p live
    have target := (probe_geometry start slots later p near).1
    have moved := finish_longitudinal start slots
    omega
  simpa only [configOr,absent,Bool.false_or] using output high start slots payload later p near

theorem zeroWait_joinBehind (high : Bool) (start : Seam) (bits : List Bool) (payload : Bool) (rear : Config)
    (bounded : ∀ time, DiagonalBound (longitudinal start.anchor-33) (evolve (rule high) time rear))
    (time : Nat) :
    evolve (rule high) time (configOr rear (initial start (zeroSlots bits) payload)) =
      configOr (evolve (rule high) time rear) (query high start bits payload time) :=
  joinBehind high start (zeroSlots bits) payload rear bounded time

theorem zeroWait_output_joinBehind (high : Bool) (start : Seam) (bits : List Bool) (payload : Bool) (rear : Config)
    (bounded : ∀ time, DiagonalBound (longitudinal start.anchor-33) (evolve (rule high) time rear))
    (later : Nat) :
    let slots := zeroSlots bits
    agreeWithin 1 (probe (finish start slots) later)
      (evolve (rule high) (duration slots+later) (configOr rear (initial start slots payload)))
      (fun p => (payload && bits.all id) && orbit false (finish start slots).anchor later p) := by
  have all : (zeroSlots bits).all Slot.present = bits.all id := by
    simp [zeroSlots,List.all_map,Function.comp_def] <;> rfl
  simpa only [all] using output_joinBehind high start (zeroSlots bits) payload rear bounded later

end CVLab.StoppedRelayNetwork
