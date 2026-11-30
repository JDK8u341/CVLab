import CVLab.DiagonalFront
import CVLab.MovingCutCertificate

namespace CVLab.RepeatedGliderRelay

private abbrev rule := PlanarRaster.rasterRule

private theorem quiet (high : Bool) : rule high false 0 = false := by cases high <;> decide

private def phaseTable (p0 p1 p2 p3 : List Point) : Nat → List Point :=
  fun phase => [p0,p1,p2,p3][phase]?.getD []

/-- The clock phases of the forward signal and the approaching receiver. -/
def glider (backwards : Bool) : PeriodicPieceCertificate :=
  if backwards then
    ⟨⟨[(19,28),(20,27),(20,28),(21,27),(21,29)],(-1,-1)⟩,
      phaseTable [(19,28),(20,27),(20,28),(21,27),(21,29)] [(19,27),(19,28),(20,27),(20,29),(21,27)]
        [(19,27),(19,28),(20,26),(20,27),(21,28)] [(19,26),(19,27),(19,28),(20,26),(21,27)]⟩
  else
    ⟨⟨[(-11,-8),(-10,-7),(-10,-6),(-9,-8),(-9,-7)],(1,1)⟩,
      phaseTable [(-11,-8),(-10,-7),(-10,-6),(-9,-8),(-9,-7)] [(-11,-7),(-10,-6),(-9,-8),(-9,-7),(-9,-6)]
        [(-10,-8),(-10,-6),(-9,-7),(-9,-6),(-8,-7)] [(-10,-6),(-9,-8),(-9,-6),(-8,-7),(-8,-6)]⟩

private def diagonal (n : Int) : Point := (n,n)

private def velocity (backwards : Bool) : Int := if backwards then -1 else 1

/-- Signed time lets a receiver be placed before its scheduled contact. -/
def orbit (backwards : Bool) (anchor : Point) (clock : Int) : Config :=
  shift (add anchor (diagonal (velocity backwards * (clock/4))))
    (finitePattern ((glider backwards).phaseCells (clock%4).toNat))

private def box : PlanarRaster := ⟨(-14,-11),39,45⟩

private theorem phase_valid : ∀ (high backwards : Bool), (glider backwards).checked box high 4 = true := by
  decide +kernel

def signal (anchor : Point) : Config := shift anchor (finitePattern (glider false).piece.cells)

theorem orbit_zero (backwards : Bool) (anchor : Point) :
    orbit backwards anchor 0 = shift anchor (finitePattern (glider backwards).piece.cells) := by
  cases backwards <;> simp [orbit,velocity,diagonal,glider,phaseTable,add]

private theorem signal_zero (anchor : Point) : orbit false anchor 0 = signal anchor := orbit_zero false anchor

private theorem phase_step (high backwards : Bool) (phase : Nat) (inside : phase+1 < 4) :
    step (rule high) (finitePattern ((glider backwards).phaseCells phase)) =
      finitePattern ((glider backwards).phaseCells (phase+1)) := by
  have here := PeriodicPieceCertificate.checked_phase (phase_valid high backwards) (by omega : phase < 4)
  have after := PeriodicPieceCertificate.checked_phase (phase_valid high backwards) inside
  rw [← here,← after,evolve]

private theorem phase_wrap (high backwards : Bool) :
    step (rule high) (finitePattern ((glider backwards).phaseCells 3)) =
      shift (diagonal (velocity backwards)) (finitePattern ((glider backwards).phaseCells 0)) := by
  have here := PeriodicPieceCertificate.checked_phase (phase_valid high backwards) (by decide : 3 < 4)
  have eq := PeriodicPieceCertificate.checked_returns (phase_valid high backwards)
  rw [← here]
  change evolve (rule high) 4 (finitePattern (glider backwards).piece.cells) = _
  unfold PeriodicPiece.Returns at eq
  cases backwards <;> exact eq

theorem orbit_step (high backwards : Bool) (anchor : Point) (clock : Int) :
    step (rule high) (orbit backwards anchor clock) = orbit backwards anchor (clock+1) := by
  unfold orbit
  rw [step_shift]
  by_cases endPhase : clock%4 = 3
  · have wrap : (clock+1)%4 = 0 := by omega
    have newPeriod : (clock+1)/4 = clock/4+1 := by omega
    rw [endPhase,wrap,newPeriod]
    change shift _ (step (rule high) (finitePattern ((glider backwards).phaseCells 3))) = _
    rw [phase_wrap,← shift_add]
    apply congrArg (fun position => shift position (finitePattern ((glider backwards).phaseCells 0)))
    cases backwards <;> apply Prod.ext <;> simp [diagonal,velocity,add] <;> omega
  · have next : ((clock+1)%4).toNat = (clock%4).toNat+1 := by omega
    have same : (clock+1)/4 = clock/4 := by omega
    rw [next,same,phase_step high backwards _ (by omega)]

theorem orbit_evolve (high backwards : Bool) (anchor : Point) (clock : Int) (ticks : Nat) :
    evolve (rule high) ticks (orbit backwards anchor clock) = orbit backwards anchor (clock+ticks) := by
  induction ticks with
  | zero => simp [evolve]
  | succ ticks prev => rw [evolve,prev,orbit_step,Int.natCast_succ,Int.add_assoc]

theorem orbit_shift (backwards : Bool) (shiftBy anchor : Point) (clock : Int) :
    shift shiftBy (orbit backwards anchor clock) = orbit backwards (add shiftBy anchor) clock := by
  unfold orbit
  rw [← shift_add]
  apply congrArg (fun p => shift p _)
  apply Prod.ext <;> simp [add,Int.add_assoc]

private theorem orbit_cycles (anchor : Point) (cycles : Nat) :
    orbit false anchor (4*(cycles : Int)) = signal (add anchor (diagonal cycles)) := by
  have period : (4*(cycles : Int))/4 = cycles := by omega
  have phase : (4*(cycles : Int))%4 = 0 := by omega
  simp [orbit,period,phase,signal,velocity,glider,phaseTable]

private def flightCheck (backwards : Bool) (phase : Fin 4) (p : Point) : Bool :=
  if backwards then decide
    (-9 ≤ transverse p ∧ transverse p ≤ -6 ∧ 93 ≤ 2*longitudinal p+phase.val ∧ 2*longitudinal p+phase.val ≤ 100)
  else decide
    (-4 ≤ transverse p ∧ transverse p ≤ -1 ∧ -38 ≤ 2*longitudinal p-phase.val ∧ 2*longitudinal p-phase.val ≤ -31)

private theorem flights_checked : ∀ (backwards : Bool) (phase : Fin 4),
    ((glider backwards).phaseCells phase).all (flightCheck backwards phase) = true := by decide +kernel

theorem orbit_geometry (backwards : Bool) (anchor : Point) (clock : Int) (site : Point)
    (alive : orbit backwards anchor clock site = true) :
    if backwards then
      transverse anchor-9 ≤ transverse site ∧ transverse site ≤ transverse anchor-6 ∧
      2*longitudinal anchor+93 ≤ 2*longitudinal site+clock ∧ 2*longitudinal site+clock ≤ 2*longitudinal anchor+100
    else
      transverse anchor-4 ≤ transverse site ∧ transverse site ≤ transverse anchor-1 ∧
      2*longitudinal anchor-38 ≤ 2*longitudinal site-clock ∧ 2*longitudinal site-clock ≤ 2*longitudinal anchor-31 := by
  let phase : Fin 4 := ⟨(clock%4).toNat,by omega⟩
  let localSite := sub site (add anchor (diagonal (velocity backwards*(clock/4))))
  have membership : localSite ∈ (glider backwards).phaseCells phase := List.contains_iff_mem.mp alive
  have bound := List.all_eq_true.mp (flights_checked backwards phase) localSite membership
  cases backwards <;>
    simp [flightCheck,localSite,transverse,longitudinal,sub,add,diagonal,velocity,phase] at bound ⊢ <;> omega

private def contactCells : List Point := (glider false).piece.cells ++ (glider true).piece.cells

private def exitDelta : Point := (15,21)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
private theorem gate_checked : ∀ high : Bool,
    box.checksEvolution high 71 contactCells ((glider false).piece.cells.map (fun p => add p exitDelta)) = true ∧
      box.checksContained high 71 contactCells
        (fun p => decide (longitudinal p ≤ 50 ∧ (-10 ≤ transverse p ∧ transverse p ≤ -1) ∧
          -19 ≤ longitudinal p)) = true := by decide +kernel

private theorem gate_finish (high : Bool) (anchor : Point) :
    evolve (rule high) 71 (shift anchor (finitePattern contactCells)) = signal (add anchor exitDelta) := by
  rw [evolve_shift,PlanarRaster.checksEvolution_sound (gate_checked high).1,translate_finitePattern,← shift_add]
  rfl

private theorem gate_bound (high : Bool) (anchor : Point) (tick : Nat) (early : tick ≤ 71)
    (site : Point) (live : evolve (rule high) tick (shift anchor (finitePattern contactCells)) site = true) :
    longitudinal site ≤ longitudinal anchor+50 ∧
      (transverse anchor-10 ≤ transverse site ∧ transverse site ≤ transverse anchor-1) ∧
      longitudinal anchor-19 ≤ longitudinal site := by
  rw [evolve_shift] at live
  have h : longitudinal (sub site anchor) ≤ 50 ∧ (-10 ≤ transverse (sub site anchor) ∧ transverse (sub site anchor) ≤ -1) ∧
      -19 ≤ longitudinal (sub site anchor) :=
    of_decide_eq_true (PlanarRaster.checksContained_sound (gate_checked high).2 tick early _ live)
  simp only [longitudinal,transverse,sub,Prod.fst,Prod.snd] at h ⊢
  omega

private def contactFrame (high : Bool) (tick : Nat) : Config :=
  (box.replay high tick (box.encode contactCells)).elim emptyConfig box.read

private theorem contactFrame_exact (high : Bool) (tick : Nat) (inside : tick ≤ 71) :
    evolve (rule high) tick (finitePattern contactCells) = contactFrame high tick := by
  have checked := (gate_checked high).1
  unfold PlanarRaster.checksEvolution at checked
  obtain ⟨⟨fits,_⟩,accepted⟩ := Bool.and_eq_true_iff.mp checked |>.imp Bool.and_eq_true_iff.mp id
  obtain ⟨mid,h⟩ := box.replay_prefix high inside (beq_iff_eq.mp accepted)
  have walk := box.replay_exact high tick _ _ h
  rw [box.encode_exact contactCells (fun p mem => of_decide_eq_true (List.all_eq_true.mp fits p mem))] at walk
  simp only [contactFrame,h,Option.elim_some]
  exact walk

structure Seam where
  clock : Int
  anchor : Point

structure Slot where
  gap : Nat
  present : Bool

structure Receiver where
  contact : Seam
  present : Bool

def Seam.wait (start : Seam) (gap : Nat) : Seam :=
  ⟨start.clock+4*(gap : Int),add start.anchor (diagonal gap)⟩

def Seam.next (cut : Seam) : Seam :=
  ⟨cut.clock+71,add cut.anchor exitDelta⟩

def Seam.key (cut : Seam) : Int := 2*longitudinal cut.anchor+cut.clock

private theorem wait_key (start : Seam) (gap : Nat) : (start.wait gap).key = start.key+8*(gap : Int) := by
  simp [Seam.wait,Seam.key,diagonal,longitudinal,add]
  omega

private theorem next_key (cut : Seam) : cut.next.key = cut.key+143 := by
  simp [Seam.next,Seam.key,exitDelta,longitudinal,add]
  omega

private theorem wait_transverse (start : Seam) (gap : Nat) :
    transverse (start.wait gap).anchor = transverse start.anchor := by
  simp [Seam.wait,diagonal,transverse,add]
  omega

private theorem next_transverse (cut : Seam) : transverse cut.next.anchor = transverse cut.anchor-6 := by
  simp [Seam.next,exitDelta,transverse,add]
  omega

/-- The same relative slot list can be attached to any spacetime origin. -/
def schedule (start : Seam) : List Slot → List Receiver
  | [] => []
  | head::tail =>
    let cut := start.wait head.gap
    ⟨cut,head.present⟩ :: schedule cut.next tail

def finish (start : Seam) : List Slot → Seam
  | [] => start
  | head::tail => finish (start.wait head.gap).next tail

def duration : List Slot → Nat
  | [] => 0
  | head::tail => (4*head.gap+71)+duration tail

theorem schedule_append (start : Seam) (first rest : List Slot) :
    schedule start (first++rest) = schedule start first ++ schedule (finish start first) rest := by
  induction first generalizing start with
  | nil => rfl
  | cons head tail ih => simp [schedule,finish,ih]

theorem finish_append (start : Seam) (first rest : List Slot) :
    finish start (first++rest) = finish (finish start first) rest := by
  induction first generalizing start with
  | nil => rfl
  | cons head tail ih => simp [finish,ih]

theorem finish_clock (start : Seam) (slots : List Slot) : (finish start slots).clock = start.clock+duration slots := by
  induction slots generalizing start with
  | nil => simp [finish,duration]
  | cons head tail ih => simp [finish,duration,ih,Seam.next,Seam.wait]; omega

theorem finish_anchor (start : Seam) (slots : List Slot) :
    (finish start slots).anchor = add start.anchor
      ((slots.map Slot.gap).sum+15*(slots.length : Int),(slots.map Slot.gap).sum+21*(slots.length : Int)) := by
  induction slots generalizing start with
  | nil => simp [finish,add]
  | cons head tail ih =>
    rw [finish,ih]
    apply Prod.ext <;> simp [Seam.next,Seam.wait,exitDelta,diagonal,add,Int.natCast_succ] <;> omega

theorem duration_exact (slots : List Slot) :
    duration slots = 4*(slots.map Slot.gap).sum+71*slots.length := by
  induction slots with
  | nil => rfl
  | cons head tail ih => simp [duration,ih,Nat.mul_succ]; omega

private theorem key_lower (start : Seam) (slots : List Slot) (rx : Receiver) (mem : rx ∈ schedule start slots) :
    start.key ≤ rx.contact.key := by
  induction slots generalizing start with
  | nil => simp [schedule] at mem
  | cons head tail ih =>
    rw [schedule,List.mem_cons] at mem
    rcases mem with rfl | rest
    · simp only [wait_key]; omega
    · have later := ih _ rest
      rw [next_key,wait_key] at later
      omega

private theorem key_upper (start : Seam) (slots : List Slot) (rx : Receiver) (mem : rx ∈ schedule start slots) :
    rx.contact.key+143 ≤ (finish start slots).key := by
  induction slots generalizing start with
  | nil => simp [schedule] at mem
  | cons head tail ih =>
    rw [schedule,List.mem_cons] at mem
    rcases mem with rfl | rest
    · have endKey (s : Seam) (program : List Slot) : s.key ≤ (finish s program).key := by
        induction program generalizing s with
        | nil => exact Int.le_refl _
        | cons h tail descend =>
          have later := descend (s.wait h.gap).next
          rw [next_key,wait_key] at later
          simpa only [finish] using (show s.key ≤ (finish (s.wait h.gap).next tail).key by omega)
      have later := endKey (start.wait head.gap).next tail
      rw [next_key] at later
      exact later
    · exact ih _ rest

private theorem ordered (start : Seam) (slots : List Slot) :
    (schedule start slots).Pairwise (fun r s => r.contact.key+143 ≤ s.contact.key) := by
  induction slots generalizing start with
  | nil => exact .nil
  | cons head tail ih =>
    apply List.pairwise_cons.mpr
    refine ⟨fun rx inTail => ?_,ih _⟩
    simpa only [next_key] using key_lower (start.wait head.gap).next tail rx inTail

private theorem receiver_lane (start : Seam) (slots : List Slot) (rx : Receiver) (mem : rx ∈ schedule start slots) :
    transverse rx.contact.anchor ≤ transverse start.anchor := by
  induction slots generalizing start with
  | nil => simp [schedule] at mem
  | cons head tail ih =>
    rw [schedule,List.mem_cons] at mem
    rcases mem with rfl | rest
    · simp [transverse,Seam.wait,add,diagonal]; omega
    · have lane := ih _ rest
      simp only [transverse,Seam.next,Seam.wait,add,exitDelta,diagonal,Prod.fst,Prod.snd] at lane ⊢
      omega

def Receiver.atClock (rx : Receiver) (clock : Int) : Config :=
  if rx.present then orbit true rx.contact.anchor (clock-rx.contact.clock) else emptyConfig

def controls (receivers : List Receiver) (clock : Int) : Config :=
  overlay (receivers.map fun rx => rx.atClock clock)

def initial (start : Seam) (slots : List Slot) (payload : Bool) : Config :=
  configOr (if payload then signal start.anchor else emptyConfig) (controls (schedule start slots) start.clock)

theorem receiver_step (high : Bool) (rx : Receiver) (clock : Int) :
    step (rule high) (rx.atClock clock) = rx.atClock (clock+1) := by
  unfold Receiver.atClock
  split
  · rw [orbit_step,show clock-rx.contact.clock+1 = clock+1-rx.contact.clock by omega]
  · exact step_empty _ (quiet high)

theorem receiver_bounds (rx : Receiver) (clock : Int) (site : Point) (live : rx.atClock clock site = true) :
    rx.contact.key+93 ≤ 2*longitudinal site+clock ∧ 2*longitudinal site+clock ≤ rx.contact.key+100 ∧
      transverse rx.contact.anchor-9 ≤ transverse site ∧ transverse site ≤ transverse rx.contact.anchor-6 := by
  unfold Receiver.atClock at live
  split at live
  · have bounds := orbit_geometry true rx.contact.anchor (clock-rx.contact.clock) site live
    simp only [if_true] at bounds
    unfold Seam.key
    omega
  · cases live

private theorem controls_step (high : Bool) (receivers : List Receiver) (clock : Int)
    (space : receivers.Pairwise (fun r s => r.contact.key+143 ≤ s.contact.key)) :
    step (rule high) (controls receivers clock) = controls receivers (clock+1) := by
  unfold controls
  rw [step_overlay (quiet high) _ (List.pairwise_map.mpr (space.imp (fun {r s} margin p q P Q near => by
    have left := receiver_bounds r clock p P
    have right := receiver_bounds s clock q Q
    unfold longitudinal at left right
    omega))),List.map_map]
  apply congrArg overlay
  apply List.map_congr_left
  intro rx _
  exact receiver_step high rx clock

theorem controls_evolve (high : Bool) (receivers : List Receiver) (clock : Int)
    (space : receivers.Pairwise (fun r s => r.contact.key+143 ≤ s.contact.key)) (ticks : Nat) :
    evolve (rule high) ticks (controls receivers clock) = controls receivers (clock+ticks) := by
  induction ticks with
  | zero => simp [evolve]
  | succ n ih => rw [evolve,ih,controls_step high _ _ space,Int.natCast_succ,Int.add_assoc]

private theorem control_member (receivers : List Receiver) (clock : Int) (site : Point)
    (present : controls receivers clock site = true) :
    ∃ rx ∈ receivers, rx.atClock clock site = true := by
  obtain ⟨cfg,h,active⟩ := overlay_live.mp present
  obtain ⟨rx,listed,rfl⟩ := List.mem_map.mp h
  exact ⟨rx,listed,active⟩

def lowerBand (start : Seam) (slots : List Slot) : Int := transverse start.anchor-6*(slots.length : Int)-4

def upperBand (start : Seam) : Int := transverse start.anchor-1

private theorem receiver_low (start : Seam) (slots : List Slot) (rx : Receiver) (mem : rx ∈ schedule start slots) :
    transverse start.anchor-6*(slots.length : Int)+6 ≤ transverse rx.contact.anchor := by
  induction slots generalizing start with
  | nil => simp [schedule] at mem
  | cons head tail ih =>
    rw [schedule,List.mem_cons] at mem
    rcases mem with rfl | rest
    · simp only [wait_transverse,List.length_cons,Int.natCast_succ]; omega
    · have h := ih _ rest
      rw [next_transverse,wait_transverse] at h
      simp only [List.length_cons,Int.natCast_succ]
      omega

private theorem control_band (start : Seam) (slots : List Slot) (time : Int) (site : Point)
    (alive : controls (schedule start slots) time site = true) :
    lowerBand start slots ≤ transverse site ∧ transverse site ≤ upperBand start := by
  obtain ⟨rx,used,here⟩ := control_member _ _ _ alive
  have lower := receiver_low start slots rx used
  have upper := receiver_lane start slots rx used
  have range := (receiver_bounds rx time site here).2.2
  unfold lowerBand upperBand
  omega

private theorem band_tail (start : Seam) (slot : Slot) (tail : List Slot) (site : Point)
    (bound : lowerBand (start.wait slot.gap).next tail ≤ transverse site ∧
      transverse site ≤ upperBand (start.wait slot.gap).next) :
    lowerBand start (slot::tail) ≤ transverse site ∧ transverse site ≤ upperBand start := by
  unfold lowerBand upperBand at bound ⊢
  rw [next_transverse,wait_transverse] at bound
  simp only [List.length_cons,Int.natCast_succ]
  omega

private theorem signal_band (start : Seam) (slots : List Slot) (time : Int) (site : Point)
    (alive : orbit false start.anchor time site = true) :
    lowerBand start slots ≤ transverse site ∧ transverse site ≤ upperBand start := by
  have bound := orbit_geometry false start.anchor time site alive
  simp only [Bool.false_eq_true,if_false] at bound
  unfold lowerBand upperBand
  omega

private theorem or_assoc (x y z : Config) : configOr (configOr x y) z = configOr x (configOr y z) := by
  funext point
  simp [configOr,Bool.or_assoc]

private theorem control_cons (rx : Receiver) (tail : List Receiver) (clock : Int) :
    controls (rx::tail) clock = configOr (rx.atClock clock) (controls tail clock) := rfl

private theorem union_first (cut : Seam) :
    configOr (signal cut.anchor) ((Receiver.mk cut true).atClock cut.clock) =
      shift cut.anchor (finitePattern contactCells) := by
  have raw : (Receiver.mk cut true).atClock cut.clock = shift cut.anchor (finitePattern (glider true).piece.cells) := by
    simp only [Receiver.atClock,if_true,Int.sub_self]
    exact orbit_zero true cut.anchor
  rw [raw]
  funext site
  apply Bool.eq_iff_iff.mpr
  simp [signal,shift,configOr,contactCells,finitePattern,List.contains_iff_mem,List.mem_append]

private theorem approach_stage (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot)
    (ticks : Nat) (before : ticks ≤ 4*gap) :
    evolve (rule high) ticks (initial start (⟨gap,true⟩::tail) true) =
      configOr (orbit false start.anchor ticks) (controls (schedule start (⟨gap,true⟩::tail)) (start.clock+ticks)) := by
  let cut := start.wait gap
  let all := schedule start (⟨gap,true⟩::tail)
  change evolve (rule high) ticks (configOr (signal start.anchor) (controls all start.clock)) = _
  have apart (n : Nat) (early : n < ticks) :
      StencilSeparate (evolve (rule high) n (signal start.anchor)) (evolve (rule high) n (controls all start.clock)) := by
    intro p q P Q near
    rw [← signal_zero start.anchor,orbit_evolve] at P
    rw [controls_evolve high all _ (ordered start _)] at Q
    obtain ⟨rx,member,atQ⟩ := control_member _ _ _ Q
    have bounds := orbit_geometry false start.anchor (0+(n : Int)) p P
    have byTime := receiver_bounds rx (start.clock+n) q atQ
    have order : cut.key ≤ rx.contact.key := by
      change rx ∈ (Receiver.mk cut true)::schedule cut.next tail at member
      rcases List.mem_cons.mp member with rfl | later
      · exact Int.le_refl _
      · have geo := key_lower cut.next tail rx later
        rw [next_key] at geo
        omega
    simp only [Bool.false_eq_true,if_false] at bounds
    unfold cut at order
    rw [wait_key] at order
    unfold Seam.key at order byTime
    unfold longitudinal at order bounds byTime
    omega
  rw [evolve_configOr_until (quiet high) _ _ _ apart,← signal_zero start.anchor,orbit_evolve,Int.zero_add,
    controls_evolve high all _ (ordered start _)]

private theorem during_stage (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot)
    (ticks : Nat) (before : ticks ≤ 71) :
    let cut := start.wait gap
    evolve (rule high) (4*gap+ticks) (initial start (⟨gap,true⟩::tail) true) =
      configOr (evolve (rule high) ticks (shift cut.anchor (finitePattern contactCells)))
        (controls (schedule cut.next tail) (cut.clock+ticks)) := by
  dsimp only
  let cut := start.wait gap
  let rest := schedule cut.next tail
  rw [evolve_add,approach_stage high start gap tail (4*gap) (Nat.le_refl _)]
  rw [show ((4*gap : Nat) : Int) = 4*(gap : Int) by omega,orbit_cycles]
  change evolve (rule high) ticks (configOr (signal cut.anchor) (controls ((Receiver.mk cut true)::rest) cut.clock)) = _
  rw [control_cons,← or_assoc,union_first]
  have apart (n : Nat) (early : n < ticks) :
      StencilSeparate (evolve (rule high) n (shift cut.anchor (finitePattern contactCells)))
        (evolve (rule high) n (controls rest cut.clock)) := by
    intro p q liveP liveQ near
    have partialBound := (gate_bound high cut.anchor n (by omega) p liveP).1
    rw [controls_evolve high rest _ (ordered cut.next tail)] at liveQ
    obtain ⟨rx,member,atQ⟩ := control_member _ _ _ liveQ
    have byTime := receiver_bounds rx (cut.clock+n) q atQ
    have score := key_lower cut.next tail rx member
    rw [next_key] at score
    unfold Seam.key at score byTime
    unfold longitudinal at score partialBound byTime
    omega
  rw [evolve_configOr_until (quiet high) _ _ _ apart,controls_evolve high rest _ (ordered cut.next tail)]

private theorem pass_stage (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot) :
    evolve (rule high) (4*gap+71) (initial start (⟨gap,true⟩::tail) true) =
      initial (start.wait gap).next tail true := by
  rw [during_stage high start gap tail 71 (by decide),gate_finish]
  rfl

/-- A fully enabled prefix hands its carrier to the remaining program
    with all as-yet unused receivers at their scheduled positions. -/
theorem pass_prefix (high : Bool) (start : Seam) (first rest : List Slot)
    (present : first.all Slot.present = true) :
    evolve (rule high) (duration first) (initial start (first++rest) true) =
      initial (finish start first) rest true := by
  induction first generalizing start with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨gap,on⟩
    obtain ⟨rfl,tailPresent⟩ := Bool.and_eq_true_iff.mp present
    change evolve (rule high) ((4*gap+71)+duration tail) (initial start (⟨gap,true⟩::(tail++rest)) true) = _
    rw [evolve_add,pass_stage]
    exact ih (start.wait gap).next tailPresent

private theorem no_signal (start : Seam) (slots : List Slot) : initial start slots false = controls (schedule start slots) start.clock := by
  funext site
  rfl

private theorem skip_stage (high : Bool) (start : Seam) (gap : Nat) (tail : List Slot) (ticks : Nat) :
    evolve (rule high) ticks (initial start (⟨gap,false⟩::tail) true) =
      configOr (orbit false start.anchor ticks) (controls (schedule (start.wait gap).next tail) (start.clock+ticks)) := by
  let next := (start.wait gap).next
  let rest := schedule next tail
  have shape : initial start (⟨gap,false⟩::tail) true = configOr (signal start.anchor) (controls rest start.clock) := by
    funext site
    rfl
  rw [shape]
  have separated (n : Nat) (_ : n < ticks) :
      StencilSeparate (evolve (rule high) n (signal start.anchor)) (evolve (rule high) n (controls rest start.clock)) := by
    intro p q P Q near
    rw [← signal_zero start.anchor,orbit_evolve] at P
    rw [controls_evolve high rest _ (ordered next tail)] at Q
    obtain ⟨rx,listed,atQ⟩ := control_member _ _ _ Q
    have a := orbit_geometry false start.anchor (0+(n : Int)) p P
    have b := receiver_bounds rx (start.clock+n) q atQ
    have lane := receiver_lane next tail rx listed
    simp only [Bool.false_eq_true,if_false] at a
    simp only [next,Seam.next,Seam.wait,exitDelta,add,diagonal,transverse,Prod.fst,Prod.snd] at lane
    unfold transverse at a b
    omega
  rw [evolve_configOr_until (quiet high) _ _ _ separated,← signal_zero start.anchor,orbit_evolve,Int.zero_add,
    controls_evolve high rest _ (ordered next tail)]

/-- A whole program stays in a strip of width linear in its number of
    slots, regardless of the waiting distances or which inputs are present. -/
theorem evolution_band (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool)
    (ticks : Nat) (site : Point) (live : evolve (rule high) ticks (initial start slots payload) site = true) :
    lowerBand start slots ≤ transverse site ∧ transverse site ≤ upperBand start := by
  induction slots generalizing start payload ticks with
  | nil =>
    cases payload
    · rw [no_signal,controls_evolve high _ _ (ordered start [])] at live
      exact control_band start [] _ _ live
    · have single : initial start [] true = signal start.anchor := by funext p; simp [initial,controls,schedule,overlay,configOr,emptyConfig]
      rw [single,← signal_zero start.anchor,orbit_evolve,Int.zero_add] at live
      exact signal_band start [] _ _ live
  | cons head tail ih =>
    cases payload
    · rw [no_signal,controls_evolve high _ _ (ordered start _)] at live
      exact control_band start (head::tail) _ _ live
    · rcases head with ⟨gap,on⟩
      cases on
      · rw [skip_stage] at live
        rcases Bool.or_eq_true_iff.mp live with present | auxiliary
        · exact signal_band start _ _ _ present
        · exact band_tail start ⟨gap,false⟩ tail _ (control_band (start.wait gap).next tail _ _ auxiliary)
      · by_cases waits : ticks ≤ 4*gap
        · rw [approach_stage high start gap tail ticks waits] at live
          rcases Bool.or_eq_true_iff.mp live with present | auxiliary
          · exact signal_band start _ _ _ present
          · exact control_band start _ _ _ auxiliary
        · by_cases contact : ticks ≤ 4*gap+71
          · let elapsed := ticks-4*gap
            have total : ticks = 4*gap+elapsed := by dsimp [elapsed]; omega
            rw [total,during_stage high start gap tail elapsed (by dsimp [elapsed]; omega)] at live
            rcases Bool.or_eq_true_iff.mp live with acting | resting
            · have shape := (gate_bound high (start.wait gap).anchor elapsed (by dsimp [elapsed]; omega) site acting).2.1
              rw [wait_transverse] at shape
              unfold lowerBand upperBand
              simp only [List.length_cons,Int.natCast_succ]
              omega
            · exact band_tail start ⟨gap,true⟩ tail _ (control_band (start.wait gap).next tail _ _ resting)
          · let elapsed := ticks-(4*gap+71)
            have total : ticks = (4*gap+71)+elapsed := by dsimp [elapsed]; omega
            rw [total,evolve_add,pass_stage] at live
            exact band_tail start ⟨gap,true⟩ tail _ (ih (start.wait gap).next true elapsed live)

/-- Evaluate the entire configuration on demand. Traversing the slot list
    skips traveling intervals using signed phase clocks. A query enters
    at most one bounded collision. -/
@[nospecialize] def traceAt (high : Bool) (start : Seam) (payload : Bool) (ticks : Nat) : List Slot → Config
  | [] => if payload then orbit false start.anchor ticks else emptyConfig
  | head::tail =>
    let cut := start.wait head.gap
    if !payload then controls (schedule start (head::tail)) (start.clock+ticks)
    else if !head.present then
      configOr (orbit false start.anchor ticks) (controls (schedule cut.next tail) (start.clock+ticks))
    else if ticks ≤ 4*head.gap then
      configOr (orbit false start.anchor ticks) (controls (schedule start (head::tail)) (start.clock+ticks))
    else if ticks < 4*head.gap+71 then
      let localTime := ticks-4*head.gap
      configOr (shift cut.anchor (contactFrame high localTime))
        (controls (schedule cut.next tail) (cut.clock+localTime))
    else traceAt high cut.next true (ticks-(4*head.gap+71)) tail

theorem traceAt_exact (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool) (ticks : Nat) :
    evolve (rule high) ticks (initial start slots payload) = traceAt high start payload ticks slots := by
  induction slots generalizing start payload ticks with
  | nil =>
    cases payload
    · rw [no_signal,controls_evolve high _ _ (ordered start [])]
      rfl
    · have single : initial start [] true = signal start.anchor := by
        funext p
        simp [initial,controls,schedule,overlay,configOr,emptyConfig]
      rw [single,← signal_zero start.anchor,orbit_evolve,Int.zero_add]
      rfl
  | cons head tail ih =>
    cases payload
    · rw [no_signal,controls_evolve high _ _ (ordered start _)]
      rfl
    · rcases head with ⟨gap,enabled⟩
      cases enabled
      · exact skip_stage high start gap tail ticks
      · by_cases before : ticks ≤ 4*gap
        · simpa only [traceAt,Bool.not_true,Bool.false_eq_true,if_false,if_pos before] using
            approach_stage high start gap tail ticks before
        · by_cases inside : ticks < 4*gap+71
          · let localTime := ticks-4*gap
            have duration : ticks = 4*gap+localTime := by dsimp [localTime]; omega
            have exactHere := during_stage high start gap tail localTime (by dsimp [localTime]; omega)
            rw [← duration] at exactHere
            dsimp only at exactHere
            rw [evolve_shift,contactFrame_exact high localTime (by dsimp [localTime]; omega)] at exactHere
            simpa only [traceAt,Bool.not_true,Bool.false_eq_true,if_false,if_neg before,if_pos inside] using exactHere
          · let later := ticks-(4*gap+71)
            have total : ticks = (4*gap+71)+later := by dsimp [later]; omega
            calc
              evolve (rule high) ticks (initial start (⟨gap,true⟩::tail) true) =
                  evolve (rule high) later (initial (start.wait gap).next tail true) := by
                    rw [total,evolve_add,pass_stage]
              _ = _ := by
                simpa only [traceAt,Bool.not_true,Bool.false_eq_true,if_false,if_neg before,if_neg inside] using
                  ih (start.wait gap).next true later

/-- The terminal port follows the four phases of the signal. -/
def probe (tip : Seam) (later : Nat) : Point :=
  add (add tip.anchor (diagonal (later/4 : Nat))) (if later%4 < 2 then (-10,-7) else (-9,-7))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
/-- The true carrier has its reusable phase at tick 67, but a lone
    receiver still occupies that window on the false branch. -/
theorem prematurePort (high : Bool) :
    evolve (rule high) 67 (finitePattern contactCells) = signal (14,20) ∧
      within 1 (probe ⟨67,(14,20)⟩ 0) (3,12) ∧
      evolve (rule high) 67 (finitePattern (glider true).piece.cells) (3,12) = true := by
  have certificate : ∀ high : Bool,
      box.checksEvolution high 67 contactCells ((glider false).piece.cells.map (fun p => add p (14,20))) = true ∧
        box.checksReading high 67 (glider true).piece.cells (3,12) true = true := by decide +kernel
  have full := PlanarRaster.checksEvolution_sound (certificate high).1
  rw [translate_finitePattern] at full
  have marker := PlanarRaster.checksReading_sound (certificate high).2
  exact ⟨full,by decide +kernel,marker⟩

private theorem port_limits (tip : Seam) (later : Nat) (p : Point) (near : within 1 (probe tip later) p) :
    longitudinal tip.anchor-19 ≤ longitudinal p ∧ transverse p ≤ transverse tip.anchor := by
  unfold probe at near
  split at near <;> simp only [diagonal,add,Prod.fst,Prod.snd] at near <;> unfold longitudinal transverse <;> omega

theorem probe_band (start : Seam) (slots : List Slot) (later : Nat) (p : Point)
    (near : within 1 (probe (finish start slots) later) p) :
    lowerBand start slots-1 ≤ transverse p ∧ transverse p ≤ upperBand start+1 := by
  have cross : transverse (finish start slots).anchor = transverse start.anchor-6*(slots.length : Int) := by
    rw [finish_anchor]
    simp [transverse,add]
    omega
  have below : transverse p ≤ transverse (finish start slots).anchor := (port_limits _ _ _ near).2
  have above : transverse (finish start slots).anchor-5 ≤ transverse p := by
    unfold probe at near
    split at near <;> simp only [diagonal,add,Prod.fst,Prod.snd] at near <;> unfold transverse <;> omega
  unfold lowerBand upperBand
  omega

private theorem controls_dead (start : Seam) (slots : List Slot) (later : Nat) (p : Point)
    (near : within 1 (probe (finish start slots) later) p) :
    controls (schedule start slots) ((finish start slots).clock+later) p = false := by
  apply Bool.eq_false_iff.mpr
  intro active
  obtain ⟨rx,member,live⟩ := control_member _ _ _ active
  have score := key_upper start slots rx member
  have range := receiver_bounds rx ((finish start slots).clock+later) p live
  have port := (port_limits _ _ _ near).1
  unfold Seam.key at score range
  omega

/-- The physical repeated chain computes the conjunction of the input
    glider and all the receiver slots. Its port is exact at every later tick. -/
theorem output (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool) (later : Nat) :
    agreeWithin 1 (probe (finish start slots) later)
      (evolve (rule high) (duration slots+later) (initial start slots payload))
      (fun p => (payload && slots.all Slot.present) && orbit false (finish start slots).anchor later p) := by
  induction slots generalizing start payload with
  | nil =>
    cases payload
    · have empty (t : Nat) : evolve (rule high) t emptyConfig = emptyConfig := by
        induction t with
        | zero => rfl
        | succ n ih => rw [evolve,ih,step_empty _ (quiet high)]
      intro p _
      simpa [duration,initial,controls,schedule,overlay,emptyConfig] using congrFun (empty later) p
    · intro p _
      rw [show duration []+later = later by simp [duration]]
      change evolve (rule high) later (configOr (signal start.anchor) emptyConfig) p = _
      have single : configOr (signal start.anchor) emptyConfig = signal start.anchor := by funext p; simp [configOr,emptyConfig]
      rw [single,← signal_zero start.anchor,orbit_evolve,Int.zero_add]
      rfl
  | cons head tail ih =>
    cases payload
    · intro p near
      have whole := controls_evolve high (schedule start (head::tail)) start.clock (ordered start _) (duration (head::tail)+later)
      have shut := controls_dead start (head::tail) later p near
      rw [finish_clock] at shut
      have same : start.clock+↑(duration (head::tail)+later) = start.clock+duration (head::tail)+later := by omega
      rw [no_signal,whole,same,shut]
      rfl
    · rcases head with ⟨gap,enabled⟩
      cases enabled
      · intro p near
        let next := (start.wait gap).next
        let ticks := duration (⟨gap,false⟩::tail)+later
        rw [skip_stage high start gap tail ticks]
        have window := port_limits _ _ _ near
        have crossed : transverse (finish start (⟨gap,false⟩::tail)).anchor ≤ transverse start.anchor-6 := by
          rw [finish_anchor]
          simp only [transverse,add,Prod.fst,Prod.snd,List.length_cons,Int.natCast_succ]
          omega
        have noSignal : orbit false start.anchor ticks p = false := by
          apply Bool.eq_false_iff.mpr
          intro live
          have moved := orbit_geometry false start.anchor ticks p live
          simp only [Bool.false_eq_true,if_false] at moved
          omega
        have noControlsAtEnd := controls_dead start (⟨gap,false⟩::tail) later p near
        have same : (finish start (⟨gap,false⟩::tail)).clock+later = start.clock+ticks := by
          rw [finish_clock]; unfold ticks; omega
        rw [same] at noControlsAtEnd
        change configOr emptyConfig (controls (schedule next tail) (start.clock+ticks)) p = false at noControlsAtEnd
        change controls (schedule next tail) (start.clock+ticks) p = false at noControlsAtEnd
        simpa only [configOr,noSignal,noControlsAtEnd,Bool.false_or,List.all_cons,Bool.false_and,Bool.true_and]
      · rw [duration,Nat.add_assoc,evolve_add,pass_stage]
        exact ih (start.wait gap).next true

/-- The strip reserve is attained by the all-present chain at its first
    and terminal cuts. -/
theorem band_sharp (high : Bool) (start : Seam) (slots : List Slot) (present : slots.all Slot.present = true) :
    (∃ upper, initial start slots true upper = true ∧ transverse upper = upperBand start) ∧
    ∃ lower, evolve (rule high) (duration slots) (initial start slots true) lower = true ∧
      transverse lower = lowerBand start slots := by
  have translated (a p : Point) : sub (add a p) a = p := by
    apply Prod.ext <;> simp [add,sub] <;> omega
  constructor
  · let site := add start.anchor (-9,-8)
    refine ⟨site,?_,?_⟩
    · apply Bool.or_eq_true_iff.mpr
      left
      change finitePattern (glider false).piece.cells (sub site start.anchor) = true
      rw [show sub site start.anchor = (-9,-8) from translated _ _]
      decide +kernel
    · simp [site,upperBand,transverse,add]
      omega
  · let cut := finish start slots
    let site := add cut.anchor (-10,-6)
    refine ⟨site,?_,?_⟩
    · have near : within 1 (probe cut 0) site := by
        simp [probe,site,add,diagonal]
        omega
      have seen := output high start slots true 0 site near
      have value : signal cut.anchor site = true := by
        unfold signal shift
        rw [show sub site cut.anchor = (-10,-6) from translated _ _]
        decide +kernel
      change evolve (rule high) (duration slots+0) (initial start slots true) site =
        ((true && slots.all Slot.present) && orbit false cut.anchor 0 site) at seen
      simpa only [Nat.add_zero,present,Bool.true_and,signal_zero,value] using seen
    · have drift := finish_anchor start slots
      simp only [site,cut,drift,transverse,add,Prod.fst,Prod.snd,lowerBand]
      omega

def marker (tip : Seam) (cycles : Nat) : Point :=
  add (add tip.anchor (diagonal cycles)) (-9,-7)

theorem marker_and (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool) (cycles : Nat) :
    evolve (rule high) (duration slots+4*cycles) (initial start slots payload) (marker (finish start slots) cycles) =
      (payload && slots.all Slot.present) := by
  let tip := finish start slots
  have nearby : within 1 (probe tip (4*cycles)) (marker tip cycles) := by
    have div : 4*cycles/4 = cycles := by omega
    have mod : 4*cycles%4 = 0 := by omega
    simp [probe,marker,diagonal,div,mod,add]
    omega
  have result := output high start slots payload (4*cycles) _ nearby
  have clock : ((4*cycles : Nat) : Int) = 4*(cycles : Int) := by omega
  rw [clock,orbit_cycles] at result
  have point : sub (marker tip cycles) (add tip.anchor (diagonal cycles)) = (-9,-7) := by
    apply Prod.ext <;> simp [marker,sub,add] <;> omega
  have cell : finitePattern (glider false).piece.cells (-9,-7) = true := by decide +kernel
  simpa only [tip,signal,shift,point,cell,Bool.and_true] using result

/-- All receiver bits are independently selected, including for the
    layout with no waiting between consecutive gates. -/
def adjacentSlots (n : Nat) (bits : Fin (n+1) → Bool) : List Slot :=
  (List.finRange n).map (fun i => ⟨0,bits i.succ⟩)

def readAdjacent (high : Bool) (n : Nat) (bits : Fin (n+1) → Bool) : Bool :=
  let slots := adjacentSlots n bits
  let start : Seam := ⟨0,(0,0)⟩
  evolve (rule high) (71*n) (initial start slots (bits 0)) (15*(n : Int)-9,21*(n : Int)-7)

theorem readAdjacent_exact (high : Bool) (n : Nat) (bits : Fin (n+1) → Bool) :
    readAdjacent high n bits = (List.finRange (n+1)).all bits := by
  let slots := adjacentSlots n bits
  let start : Seam := ⟨0,(0,0)⟩
  have gaps : (slots.map Slot.gap).sum = 0 := by
    have zeros (l : List (Fin n)) : (l.map (fun _ => (0 : Nat))).sum = 0 := by
      induction l with
      | nil => rfl
      | cons head tail ih => simp [ih]
    simpa [slots,adjacentSlots,List.map_map,Function.comp_def] using zeros (List.finRange n)
  have size : slots.length = n := by simp [slots,adjacentSlots]
  have elapsed : duration slots = 71*n := by rw [duration_exact,gaps,size]; omega
  have anchor : (finish start slots).anchor = (15*(n : Int),21*(n : Int)) := by
    rw [finish_anchor,gaps,size]
    simp [start,add]
  have site : marker (finish start slots) 0 = (15*(n : Int)-9,21*(n : Int)-7) := by
    simp [marker,anchor,diagonal,add,Int.sub_eq_add_neg]
  have outcome := marker_and high start slots (bits 0) 0
  rw [elapsed,site,Nat.mul_zero,Nat.add_zero] at outcome
  unfold readAdjacent
  rw [outcome,List.finRange_succ,List.all_cons]
  simp [slots,adjacentSlots,List.all_map,Function.comp_def]

/-- Every arity is attained physically. No fixed number of input slots
    suffices to express all of these observations as sums of local terms. -/
theorem readAdjacent_degree (high : Bool) (n : Nat) : ¬ SlotDegree n (readAdjacent high n) := by
  have exactRead : readAdjacent high n = (fun bits => (List.finRange (n+1)).all bits) :=
    funext (readAdjacent_exact high n)
  have unique : (List.finRange (n+1)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj order same
    have values := congrArg Fin.val same
    rw [List.getElem_finRange,List.getElem_finRange] at values
    change i = j at values
    omega
  rw [exactRead]
  exact slotDegree_all_lower _ unique _ (by simp)

private def candidate {n : Nat} (allowed : Fin (n+1) → Bool → Bool) (target : Bool) : Fin (n+1) → Bool :=
  fun i => target || !allowed i false

/-- Independent restrictions on the optional physical inputs admit a
    linear scan. For a false target choose false wherever it is permitted. -/
def synthesize {n : Nat} (allowed : Fin (n+1) → Bool → Bool) (target : Bool) : Option (Fin (n+1) → Bool) :=
  let inputs := List.finRange (n+1)
  let bits := candidate allowed target
  if inputs.all (fun i => allowed i (bits i)) && ((inputs.all bits) == target) then some bits else none

private theorem fin_present {n : Nat} (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩

theorem synthesize_sound (high : Bool) {n : Nat} (allowed : Fin (n+1) → Bool → Bool) (target : Bool)
    {bits : Fin (n+1) → Bool} (returned : synthesize allowed target = some bits) :
    (∀ i, allowed i (bits i) = true) ∧ readAdjacent high n bits = target := by
  unfold synthesize at returned
  dsimp only at returned
  split at returned
  · rename_i pass
    cases returned
    have ⟨legal,answer⟩ := Bool.and_eq_true_iff.mp pass
    exact ⟨fun i => List.all_eq_true.mp legal i (fin_present i),
      (readAdjacent_exact high _ _).trans (beq_iff_eq.mp answer)⟩
  · cases returned

theorem synthesize_complete (high : Bool) {n : Nat} (allowed : Fin (n+1) → Bool → Bool) (target : Bool)
    {bits : Fin (n+1) → Bool} (legal : ∀ i, allowed i (bits i) = true)
    (answer : readAdjacent high n bits = target) : (synthesize allowed target).isSome = true := by
  rw [readAdjacent_exact] at answer
  have use : ∀ i, allowed i (candidate allowed target i) = true := by
    intro i
    cases target
    · cases availability : allowed i false
      · have asserted : bits i = true := by
          cases value : bits i
          · have impossible := legal i
            rw [value,availability] at impossible
            contradiction
          · rfl
        have chosen : candidate allowed false i = bits i := by simp [candidate,availability,asserted]
        rw [chosen]
        exact legal i
      · simp [candidate,availability]
    · have asserted := List.all_eq_true.mp answer i (fin_present i)
      have chosen : candidate allowed true i = bits i := asserted.symm
      rw [chosen]
      exact legal i
  have result : (List.finRange (n+1)).all (candidate allowed target) = target := by
    cases target
    · apply Bool.eq_false_iff.mpr
      intro all
      have noFalse (i : Fin (n+1)) : allowed i false = false := by
        have value := List.all_eq_true.mp all i (fin_present i)
        simpa [candidate] using value
      have actual : (List.finRange (n+1)).all bits = true := by
        apply List.all_eq_true.mpr
        intro i _
        cases value : bits i
        · have impossible := legal i
          rw [value,noFalse] at impossible
          contradiction
        · rfl
      rw [actual] at answer
      contradiction
    · apply List.all_eq_true.mpr
      intro i _
      simp [candidate]
  unfold synthesize
  simp [List.all_eq_true.mpr (fun i _ => use i),result]

theorem schedule_flight (high : Bool) (start : Seam) (slots : List Slot) (clock : Int) (ticks : Nat) :
    evolve (rule high) ticks (controls (schedule start slots) clock) =
      controls (schedule start slots) (clock+ticks) :=
  controls_evolve high _ _ (ordered start slots) ticks

theorem control_approach (start : Seam) (slots : List Slot) (clock : Int) (p : Point)
    (live : controls (schedule start slots) clock p = true) :
    2*longitudinal start.anchor+93 ≤ 2*longitudinal p+clock-start.clock ∧
      transverse p ≤ transverse start.anchor-6 := by
  obtain ⟨rx,used,here⟩ := control_member _ _ _ live
  have key := key_lower start slots rx used
  have lane := receiver_lane start slots rx used
  have bounds := receiver_bounds rx clock p here
  unfold Seam.key at key bounds
  omega

private theorem schedule_future (start : Seam) (slots : List Slot) (rx : Receiver) (mem : rx ∈ schedule start slots) :
    start.anchor.1 ≤ rx.contact.anchor.1 ∧ start.clock ≤ rx.contact.clock := by
  induction slots generalizing start with
  | nil => simp [schedule] at mem
  | cons head tail ih =>
    rw [schedule,List.mem_cons] at mem
    rcases mem with rfl | later
    · simp [Seam.wait,add,diagonal] <;> omega
    · have position := ih (start.wait head.gap).next later
      simp only [Seam.next,Seam.wait,exitDelta,add,diagonal,Prod.fst,Prod.snd] at position
      omega

theorem launchers_east (start : Seam) (slots : List Slot) (clock : Int) (site : Point)
    (alive : controls (schedule start slots) clock site = true) :
    start.anchor.1+19+(start.clock-clock)/4 ≤ site.1 := by
  have phases : ∀ phase : Fin 4, ((glider true).phaseCells phase).all (fun p => decide (19 ≤ p.1)) = true := by
    decide +kernel
  obtain ⟨rx,kept,here⟩ := control_member _ _ _ alive
  have future := schedule_future start slots rx kept
  unfold Receiver.atClock at here
  split at here
  · let time := clock-rx.contact.clock
    let phase : Fin 4 := ⟨(time%4).toNat,by omega⟩
    have member : sub site (add rx.contact.anchor (diagonal (velocity true*(time/4)))) ∈
        (glider true).phaseCells (phase : Nat) := List.contains_iff_mem.mp here
    have shifted := of_decide_eq_true (List.all_eq_true.mp (phases phase) _ member)
    simp only [sub,add,diagonal,Prod.fst,velocity,if_pos (rfl : true = true),Int.neg_mul,Int.one_mul] at shifted
    dsimp [time] at shifted
    omega
  · cases here

private theorem lead_lower (start : Seam) (time : Nat) (p : Point)
    (live : orbit false start.anchor time p = true) : 2*longitudinal start.anchor-38 ≤ 2*longitudinal p-time :=
  (orbit_geometry false start.anchor time p live).2.2.1

private theorem anchor_growth (start : Seam) (gap : Nat) :
    longitudinal start.anchor ≤ longitudinal (start.wait gap).next.anchor := by
  simp [Seam.wait,Seam.next,exitDelta,diagonal,longitudinal,add]
  omega

private theorem next_flight (start : Seam) (gap : Nat) :
    2*longitudinal (start.wait gap).next.anchor =
      2*longitudinal start.anchor+(4*(gap : Int)+71)+1 := by
  simp [Seam.wait,Seam.next,exitDelta,diagonal,longitudinal,add]
  omega

private theorem waiting_controls (start : Seam) (gap : Nat) (tail : List Slot) (clock : Int) (p : Point)
    (live : controls (schedule start (⟨gap,true⟩::tail)) clock p = true) :
    2*longitudinal start.anchor+8*(gap : Int)+93 ≤ 2*longitudinal p+clock-start.clock := by
  obtain ⟨rx,used,here⟩ := control_member _ _ _ live
  have bounds := receiver_bounds rx clock p here
  let cut := start.wait gap
  have key : cut.key ≤ rx.contact.key := by
    change rx ∈ (Receiver.mk cut true)::schedule cut.next tail at used
    rcases List.mem_cons.mp used with rfl | later
    · exact Int.le_refl _
    · have future := key_lower cut.next tail rx later
      rw [next_key] at future
      omega
  rw [show cut.key = start.key+8*(gap : Int) from wait_key start gap] at key
  unfold Seam.key at bounds key
  omega

/-- Every enabled prefix stays above a moving envelope while it runs,
    for any choice of the receivers scheduled later. -/
theorem presentPrefix_lower (high : Bool) (start : Seam) (first rest : List Slot)
    (present : first.all Slot.present = true) (tick : Nat) (beforeEnd : tick ≤ duration first) (p : Point)
    (live : evolve (rule high) tick (initial start (first++rest) true) p = true) :
    2*longitudinal start.anchor-109 ≤ 2*longitudinal p-tick := by
  induction first generalizing start tick with
  | nil =>
    have atStart : tick = 0 := by simpa [duration] using beforeEnd
    subst tick
    change (signal start.anchor p || controls (schedule start rest) start.clock p) = true at live
    rcases Bool.or_eq_true_iff.mp live with lead | pending
    · rw [← signal_zero] at lead
      have bound := lead_lower start 0 p lead
      omega
    · have bound := (control_approach start rest start.clock p pending).1
      omega
  | cons head tail ih =>
    rcases head with ⟨gap,on⟩
    obtain ⟨rfl,tailPresent⟩ := Bool.and_eq_true_iff.mp present
    change evolve (rule high) tick (initial start (⟨gap,true⟩::(tail++rest)) true) p = true at live
    by_cases before : tick ≤ 4*gap
    · rw [approach_stage high start gap (tail++rest) tick before] at live
      rcases Bool.or_eq_true_iff.mp live with lead | pending
      · have bound := lead_lower start tick p lead
        omega
      · have bound := waiting_controls start gap (tail++rest) (start.clock+tick) p pending
        omega
    · by_cases during : tick ≤ 4*gap+71
      · let t := tick-4*gap
        have elapsed : tick = 4*gap+t := by dsimp [t]; omega
        have range : t ≤ 71 := by dsimp [t]; omega
        rw [elapsed,during_stage high start gap (tail++rest) t range] at live
        rcases Bool.or_eq_true_iff.mp live with colliding | pending
        · have bound := (gate_bound high (start.wait gap).anchor t range p colliding).2.2
          have anchor : longitudinal (start.wait gap).anchor = longitudinal start.anchor+2*(gap : Int) := by
            simp [Seam.wait,diagonal,longitudinal,add]; omega
          rw [anchor] at bound
          omega
        · have bound := (control_approach (start.wait gap).next (tail++rest) ((start.wait gap).clock+t) p pending).1
          have shift := next_flight start gap
          rw [show (start.wait gap).next.clock = (start.wait gap).clock+71 from rfl] at bound
          omega
      · let t := tick-(4*gap+71)
        have elapsed : tick = (4*gap+71)+t := by dsimp [t]; omega
        rw [elapsed,evolve_add,pass_stage] at live
        have still : t ≤ duration tail := by simp only [duration] at beforeEnd; omega
        have bound := ih (start.wait gap).next tailPresent t still live
        have shift := next_flight start gap
        omega

theorem finish_longitudinal (start : Seam) (slots : List Slot) :
    2*longitudinal (finish start slots).anchor = 2*longitudinal start.anchor+(duration slots : Int)+(slots.length : Int) := by
  rw [finish_anchor,duration_exact]
  simp only [longitudinal,add,Prod.fst,Prod.snd,Int.natCast_add,Int.natCast_mul]
  omega

/-- Every fully enabled chain stays above a moving envelope for all time. -/
theorem allPresent_lower (high : Bool) (start : Seam) (slots : List Slot)
    (present : slots.all Slot.present = true) (tick : Nat) (p : Point)
    (live : evolve (rule high) tick (initial start slots true) p = true) :
    2*longitudinal start.anchor-109 ≤ 2*longitudinal p-tick := by
  by_cases early : tick ≤ duration slots
  · exact presentPrefix_lower high start slots [] present tick early p (by simpa using live)
  · let later := tick-duration slots
    have time : tick = duration slots+later := by dsimp [later]; omega
    have ready := pass_prefix high start slots [] present
    rw [List.append_nil] at ready
    have clean : initial (finish start slots) [] true = orbit false (finish start slots).anchor 0 := by
      rw [signal_zero]
      funext site
      simp [initial,controls,overlay,schedule,configOr,emptyConfig]
    rw [time,evolve_add,ready,clean,orbit_evolve,Int.zero_add] at live
    have lower := lead_lower (finish start slots) later p live
    have anchor := finish_longitudinal start slots
    omega

/-- A successful prefix can be replaced by its outgoing carrier while
    arbitrary trailing data is evolved independently up to the cut. -/
theorem presentPrefix_joinBehind (high : Bool) (start : Seam) (first rest : List Slot)
    (present : first.all Slot.present = true) (rear : Config) (level : Int)
    (bound : DiagonalBound level rear) (gap : level+59 ≤ longitudinal start.anchor) :
    evolve (rule high) (duration first) (configOr rear (initial start (first++rest) true)) =
      configOr (evolve (rule high) (duration first) rear) (initial (finish start first) rest true) := by
  have supported : rule high = life ∨ rule high = highLife := by
    cases high
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [evolve_configOr_diagonalFront (rule high) supported bound _ (fun tick early site live => by
    have front := presentPrefix_lower high start first rest present tick (by omega) site live
    omega),pass_prefix high start first rest present]

/-- A successful chain can run in front of arbitrary trailing activity
    at a fixed distance from its starting seam. -/
theorem allPresent_joinBehind (high : Bool) (start : Seam) (slots : List Slot)
    (present : slots.all Slot.present = true) (rear : Config) (level : Int)
    (bound : DiagonalBound level rear) (gap : level+59 ≤ longitudinal start.anchor) (time : Nat) :
    evolve (rule high) time (configOr rear (initial start slots true)) =
      configOr (evolve (rule high) time rear) (evolve (rule high) time (initial start slots true)) := by
  have supported : rule high = life ∨ rule high = highLife := by
    cases high
    · exact Or.inl rfl
    · exact Or.inr rfl
  apply evolve_configOr_diagonalFront (rule high) supported bound time
  intro tick _ site live
  have front := allPresent_lower high start slots present tick site live
  omega

/-- Neither pending receivers nor an in-progress contact can fall below
    this retreating envelope relative to the input cut. -/
theorem flightLower (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool) (tick : Nat)
    (p : Point) (alive : evolve (rule high) tick (initial start slots payload) p = true) :
    2*longitudinal start.anchor-38 ≤ 2*longitudinal p+tick := by
  induction slots generalizing start payload tick with
  | nil =>
    cases payload
    · rw [no_signal,schedule_flight] at alive
      cases alive
    · have seed : initial start [] true = signal start.anchor := by
        funext site
        simp [initial,schedule,controls,overlay,configOr,emptyConfig]
      rw [seed,← signal_zero start.anchor,orbit_evolve,Int.zero_add] at alive
      have bound := lead_lower start tick p alive
      omega
  | cons head tail ih =>
    cases payload
    · rw [no_signal,schedule_flight] at alive
      have bound := (control_approach start (head::tail) (start.clock+tick) p alive).1
      omega
    · rcases head with ⟨gap,enabled⟩
      cases enabled
      · rw [skip_stage] at alive
        rcases Bool.or_eq_true_iff.mp alive with lead | rest
        · have bound := lead_lower start tick p lead
          omega
        · have bound := (control_approach (start.wait gap).next tail (start.clock+tick) p rest).1
          have grew := anchor_growth start gap
          rw [show (start.wait gap).next.clock = start.clock+4*(gap : Int)+71 from rfl] at bound
          omega
      · by_cases before : tick ≤ 4*gap
        · rw [approach_stage high start gap tail tick before] at alive
          rcases Bool.or_eq_true_iff.mp alive with lead | rest
          · have bound := lead_lower start tick p lead
            omega
          · have bound := (control_approach start (⟨gap,true⟩::tail) (start.clock+tick) p rest).1
            omega
        · by_cases during : tick ≤ 4*gap+71
          · let t := tick-4*gap
            have chunks : tick = 4*gap+t := by dsimp [t]; omega
            have range : t ≤ 71 := by dsimp [t]; omega
            rw [chunks,during_stage high start gap tail t range] at alive
            rcases Bool.or_eq_true_iff.mp alive with colliding | rest
            · have bound := (gate_bound high (start.wait gap).anchor t range p colliding).2.2
              simp only [Seam.wait,diagonal,longitudinal,add,Prod.fst,Prod.snd] at bound ⊢
              omega
            · have bound := (control_approach (start.wait gap).next tail ((start.wait gap).clock+t) p rest).1
              have grew := anchor_growth start gap
              rw [show (start.wait gap).next.clock = (start.wait gap).clock+71 from rfl] at bound
              omega
          · let t := tick-(4*gap+71)
            have chunks : tick = (4*gap+71)+t := by dsimp [t]; omega
            rw [chunks,evolve_add,pass_stage] at alive
            have bound := ih (start.wait gap).next true t alive
            have grew := anchor_growth start gap
            omega

private theorem terminal_controls (start : Seam) (slots : List Slot) (clock : Int) (p : Point)
    (live : controls (schedule start slots) clock p = true) :
    2*longitudinal p+clock ≤ (finish start slots).key-43 := by
  obtain ⟨rx,used,here⟩ := control_member _ _ _ live
  have key := key_upper start slots rx used
  have bound := (receiver_bounds rx clock p here).2.1
  omega

private theorem empty_evolves (high : Bool) (time : Nat) : evolve (rule high) time emptyConfig = emptyConfig := by
  induction time with
  | zero => rfl
  | succ n prior => rw [evolve,prior,step_empty _ (quiet high)]

/-- The terminal cut separates the surviving forward carrier, if any,
    from all unused receivers. Their velocities give bounds at every phase. -/
structure Terminal (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool) where
  lead : Config
  unused : Config
  split : ∀ t, evolve (rule high) (duration slots+t) (initial start slots payload) =
    configOr (evolve (rule high) t lead) (evolve (rule high) t unused)
  noLead : payload = false → lead = emptyConfig
  leadFlight : ∀ (t : Nat) p, evolve (rule high) t lead p = true →
    2*longitudinal start.anchor+(duration slots : Int)-38 ≤ 2*longitudinal p-t
  unusedBound : ∀ (t : Nat) p, evolve (rule high) t unused p = true →
    2*longitudinal p+t ≤ 2*longitudinal (finish start slots).anchor-43

theorem Terminal.leadBound {high : Bool} {start : Seam} {slots : List Slot} {payload : Bool}
    (term : Terminal high start slots payload) (t : Nat) (p : Point) (live : evolve (rule high) t term.lead p = true) :
    2*longitudinal start.anchor-38 ≤ 2*longitudinal p-t := by
  have bound := term.leadFlight t p live
  omega

theorem terminalCut (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool) :
    Nonempty (Terminal high start slots payload) := by
  induction slots generalizing start payload with
  | nil =>
    cases payload
    · refine ⟨⟨emptyConfig,emptyConfig,?_,fun _ => rfl,?_,?_⟩⟩
      · intro t
        have seed : initial start [] false = emptyConfig := rfl
        rw [seed,show duration []+t = t by simp [duration],empty_evolves]
        rfl
      · intro t p live
        rw [empty_evolves] at live
        cases live
      · intro t p live
        rw [empty_evolves] at live
        cases live
    · refine ⟨⟨signal start.anchor,emptyConfig,?_,(fun h => by cases h),?_,?_⟩⟩
      · intro t
        have seed : initial start [] true = signal start.anchor := by
          funext p
          simp [initial,controls,overlay,schedule,configOr,emptyConfig]
        rw [seed,show duration []+t = t by simp [duration],empty_evolves]
        funext p
        simp [configOr,emptyConfig]
      · intro t p live
        rw [← signal_zero start.anchor,orbit_evolve,Int.zero_add] at live
        simpa [duration] using lead_lower start t p live
      · intro t p live
        rw [empty_evolves] at live
        cases live
  | cons head tail ih =>
    cases payload
    · let slots := head::tail
      let tip := finish start slots
      let remaining := controls (schedule start slots) tip.clock
      refine ⟨⟨emptyConfig,remaining,?_,fun _ => rfl,?_,?_⟩⟩
      · intro t
        rw [no_signal,schedule_flight,empty_evolves]
        change controls (schedule start slots) _ = configOr emptyConfig
          (evolve (rule high) t (controls (schedule start slots) tip.clock))
        rw [schedule_flight,show tip.clock = start.clock+duration slots from finish_clock start slots]
        have time : start.clock+↑(duration slots+t) = start.clock+duration slots+t := by omega
        rw [time]
        rfl
      · intro t p live
        rw [empty_evolves] at live
        cases live
      · intro t p live
        change evolve (rule high) t (controls (schedule start slots) tip.clock) p = true at live
        rw [schedule_flight] at live
        have cap := terminal_controls start slots (tip.clock+t) p live
        change 2*longitudinal p+(tip.clock+t) ≤ tip.key-43 at cap
        change 2*longitudinal p+t ≤ 2*longitudinal tip.anchor-43
        unfold Seam.key at cap
        omega
    · rcases head with ⟨gap,on⟩
      cases on
      · let slots : List Slot := ⟨gap,false⟩::tail
        let tip := finish start slots
        let next := (start.wait gap).next
        let active := orbit false start.anchor (duration slots)
        let remaining := controls (schedule next tail) tip.clock
        refine ⟨⟨active,remaining,?_,(fun h => by cases h),?_,?_⟩⟩
        · intro t
          change evolve (rule high) (duration slots+t) _ =
            configOr (evolve (rule high) t (orbit false start.anchor (duration slots)))
              (evolve (rule high) t (controls (schedule next tail) tip.clock))
          rw [skip_stage high start gap tail (duration slots+t),orbit_evolve,schedule_flight,
            show tip.clock = start.clock+duration slots from finish_clock start slots]
          have cast : ((duration slots+t : Nat) : Int) = (duration slots : Int)+t := by omega
          rw [cast,Int.add_assoc]
        · intro t p live
          change evolve (rule high) t (orbit false start.anchor (duration slots)) p = true at live
          rw [orbit_evolve] at live
          have bound := (orbit_geometry false start.anchor ((duration slots : Int)+t) p live).2.2.1
          change 2*longitudinal start.anchor+↑(duration slots)-38 ≤ 2*longitudinal p-↑t
          omega
        · intro t p live
          change evolve (rule high) t (controls (schedule next tail) tip.clock) p = true at live
          rw [schedule_flight] at live
          have extension : controls (schedule start slots) (tip.clock+t) p = true := live
          have cap := terminal_controls start slots (tip.clock+t) p extension
          change 2*longitudinal p+(tip.clock+t) ≤ tip.key-43 at cap
          change 2*longitudinal p+t ≤ 2*longitudinal tip.anchor-43
          unfold Seam.key at cap
          omega
      · let next := (start.wait gap).next
        obtain ⟨sub⟩ := ih next true
        refine ⟨⟨sub.lead,sub.unused,?_,(fun h => by cases h),?_,sub.unusedBound⟩⟩
        · intro t
          rw [duration,Nat.add_assoc,evolve_add,pass_stage]
          exact sub.split t
        · intro t p live
          have advance := next_flight start gap
          have bound := sub.leadFlight t p live
          change 2*longitudinal ((start.wait gap).next).anchor+↑(duration tail)-38 ≤ _ at bound
          simp only [duration,Int.natCast_add,Int.natCast_mul]
          omega

theorem probe_geometry (start : Seam) (slots : List Slot) (later : Nat) (p : Point)
    (near : within 1 (probe (finish start slots) later) p) :
    longitudinal (finish start slots).anchor+2*(later/4 : Nat)-19 ≤ longitudinal p ∧
      transverse p ≤ transverse start.anchor-6*(slots.length : Int) := by
  constructor
  · unfold probe at near
    split at near <;> simp only [add,diagonal,Prod.fst,Prod.snd] at near <;> unfold longitudinal <;> omega
  · have shape := (probe_band start slots later p near).2
    have upper := (port_limits (finish start slots) later p near).2
    rw [finish_anchor] at upper
    simp only [transverse,add,Prod.fst,Prod.snd] at upper ⊢
    omega

theorem Terminal.read {high : Bool} {start : Seam} {slots : List Slot} {payload : Bool}
    (term : Terminal high start slots payload) (later : Nat) (p : Point)
    (near : within 1 (probe (finish start slots) later) p) :
    evolve (rule high) later term.lead p =
      ((payload && slots.all Slot.present) && orbit false (finish start slots).anchor later p) := by
  have exactRead := output high start slots payload later p near
  rw [term.split] at exactRead
  have off : evolve (rule high) later term.unused p = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    have b := term.unusedBound later p live
    have lower := (probe_geometry start slots later p near).1
    omega
  simpa only [configOr,off,Bool.or_false] using exactRead

/-- A clean input carrier can run a suffix in front of a persistently
    bounded rear. The return flight may later interact with that rear. -/
theorem output_joinBehind (high : Bool) (start : Seam) (slots : List Slot) (payload : Bool)
    (rear : Config) (level : Int) (bounded : ∀ t, DiagonalBound level (evolve (rule high) t rear))
    (room : (duration slots : Int)+↑((slots.length+6)/2 : Nat)+47 ≤ 2*longitudinal start.anchor-2*level)
    (later : Nat) :
    agreeWithin 1 (probe (finish start slots) later)
      (evolve (rule high) (duration slots+later) (configOr rear (initial start slots payload)))
      (fun p => (payload && slots.all Slot.present) && orbit false (finish start slots).anchor later p) := by
  have supported : rule high = life ∨ rule high = highLife := by
    cases high
    · exact Or.inl rfl
    · exact Or.inr rfl
  let coast := (slots.length+6)/2
  let cutTime := duration slots+coast
  let tip := finish start slots
  have terminal : 2*longitudinal tip.anchor = 2*longitudinal start.anchor+↑(duration slots)+↑slots.length :=
    finish_longitudinal start slots
  change (duration slots : Int)+↑coast+47 ≤ 2*longitudinal start.anchor-2*level at room
  have isolated (time : Nat) (early : time ≤ cutTime) :
      evolve (rule high) time (configOr rear (initial start slots payload)) =
        configOr (evolve (rule high) time rear) (evolve (rule high) time (initial start slots payload)) := by
    apply evolve_configOr_until (quiet high)
    intro tick tickEarly p q liveP liveQ near
    have low := bounded tick p liveP
    have highEdge := flightLower high start slots payload tick q liveQ
    dsimp [cutTime] at early
    unfold longitudinal at low highEdge room
    omega
  intro p near
  have front := (probe_geometry start slots later p near).1
  change longitudinal tip.anchor+2*↑(later/4)-19 ≤ longitudinal p at front
  by_cases early : later ≤ coast
  · rw [isolated _ (by dsimp [cutTime]; omega)]
    have noRear : evolve (rule high) (duration slots+later) rear p = false := by
      apply Bool.eq_false_iff.mpr
      intro live
      have bound := bounded (duration slots+later) p live
      omega
    simpa only [configOr,noRear,Bool.false_or] using output high start slots payload later p near
  · let age := later-coast
    have elapsed : later = coast+age := by dsimp [age]; omega
    have ticks : duration slots+later = cutTime+age := by dsimp [cutTime]; omega
    obtain ⟨term⟩ := terminalCut high start slots payload
    let tail := configOr (evolve (rule high) cutTime rear) (evolve (rule high) coast term.unused)
    let lead := evolve (rule high) coast term.lead
    let cap := longitudinal tip.anchor-22-↑(coast/2)
    have tailBound : DiagonalBound cap tail := by
      intro q live
      dsimp only [cap]
      rcases Bool.or_eq_true_iff.mp live with old | returner
      · have limit := bounded cutTime q old
        omega
      · have limit := term.unusedBound coast q returner
        change 2*longitudinal q+↑coast ≤ 2*longitudinal tip.anchor-43 at limit
        omega
    have atCut : evolve (rule high) cutTime (configOr rear (initial start slots payload)) = configOr tail lead := by
      rw [isolated cutTime (Nat.le_refl _),term.split]
      funext q
      simp [tail,lead,configOr,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]
    have coastRoom : (slots.length : Int)+3 ≤ ↑coast+2*↑(coast/2) := by dsimp [coast]; omega
    have leading (tick : Nat) (q : Point) (live : evolve (rule high) tick lead q = true) :
        cap+↑((tick+1)/2)+4 ≤ longitudinal q := by
      unfold lead at live
      rw [← evolve_add] at live
      have loc := term.leadFlight (coast+tick) q live
      dsimp only [cap]
      omega
    rw [ticks,evolve_add,atCut,evolve_configOr_diagonalFront (rule high) supported tailBound age
      (fun tick _ => leading tick)]
    have noTail : evolve (rule high) age tail p = false := by
      apply Bool.eq_false_iff.mpr
      intro live
      have bound := tailBound.evolve supported age p live
      dsimp only [cap] at bound
      omega
    rw [show evolve (rule high) age lead = evolve (rule high) later term.lead by
      unfold lead; rw [← evolve_add,← elapsed]]
    simpa only [configOr,noTail,Bool.false_or] using term.read later p near

end CVLab.RepeatedGliderRelay
