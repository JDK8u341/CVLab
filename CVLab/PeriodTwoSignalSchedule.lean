import CVLab.PeriodTwoPhaseSeam

namespace CVLab.PeriodicColumns.HighLifeStripeOscillator

/-- A right-going signal and the finite range of initial rows needed
for its chosen observation. Labels are relative to the launch row. -/
structure RightSignal where
  origin : Int
  time : Nat
  payload : Bool
  labels : Int → Bool

def RightSignal.last (packet : RightSignal) : Int := packet.origin+2*(packet.time : Int)

theorem RightSignal.origin_le_last (packet : RightSignal) : packet.origin ≤ packet.last := by
  unfold last
  omega

def RightSignal.Before (a b : RightSignal) : Prop := a.last < b.origin

instance (a b : RightSignal) : Decidable (a.Before b) :=
  inferInstanceAs (Decidable (_ < _))

theorem RightSignal.Before.trans {a b c : RightSignal} (ab : a.Before b) (bc : b.Before c) :
    a.Before c :=
  Int.lt_trans ab (Int.lt_of_le_of_lt b.origin_le_last bc)

def RightSignal.emit (packet : RightSignal) : Config :=
  shift (0,packet.origin) (signal packet.payload packet.labels)

def RightSignal.site (packet : RightSignal) : Point :=
  let lane := receiveLane (packet.time%4) (packet.labels ((packet.time : Int)/4))
  (lane.val,packet.origin+(packet.time : Int))

/-- The observation uses one cell of the supplied future configuration. -/
def RightSignal.observe (packet : RightSignal) (future : Config) : Bool :=
  Bool.xor (future packet.site) (packet.time%4 == 1 || packet.time%4 == 2)

def RightSignal.predictCell (packet : RightSignal) : Bool :=
  readReceiverCell packet.payload packet.labels packet.time

theorem RightSignal.predictCell_local (packet : RightSignal) (seed : Config)
    (agrees : ∀ p : Point, packet.origin ≤ p.2 → p.2 ≤ packet.last → seed p = packet.emit p) :
    evolve highLife packet.time seed packet.site = packet.predictCell := by
  have sees : agreeWithin packet.time packet.site seed packet.emit := by
    intro p ⟨_,_,lower,upper⟩
    change packet.origin+(packet.time : Int)-(packet.time : Int) ≤ p.2 at lower
    change p.2 ≤ packet.origin+(packet.time : Int)+(packet.time : Int) at upper
    exact agrees p (by omega) (by unfold last; omega)
  rw [evolve_local highLife packet.time sees,emit,evolve_shift]
  have address : sub packet.site (0,packet.origin) =
      (((receiveLane (packet.time%4) (packet.labels ((packet.time : Int)/4))).val : Int),(packet.time : Int)) := by
    unfold sub site
    simp only [Int.sub_zero]
    congr 1
    omega
  unfold shift
  rw [address]
  rw [readSignalRight_exact,readReceiverCell_exact]
  rfl

theorem RightSignal.observe_local (packet : RightSignal) (seed : Config)
    (agrees : ∀ p : Point, packet.origin ≤ p.2 → p.2 ≤ packet.last → seed p = packet.emit p) :
    packet.observe (evolve highLife packet.time seed) = packet.payload := by
  rw [observe,packet.predictCell_local seed agrees]
  exact receiveRight_exact packet.payload packet.labels packet.time

private def adjacentOrdered (head : RightSignal) : List RightSignal → Bool
  | [] => true
  | next::rest => decide (head.Before next) && adjacentOrdered next rest

private theorem adjacentOrdered_exact (head : RightSignal) (tail : List RightSignal) :
    adjacentOrdered head tail = true ↔ (head::tail).Pairwise RightSignal.Before := by
  induction tail generalizing head with
  | nil => simp [adjacentOrdered]
  | cons next rest ih =>
    rw [adjacentOrdered,Bool.and_eq_true,decide_eq_true_eq,ih,List.pairwise_cons (a := head)]
    constructor
    · rintro ⟨ordered,tailOrdered⟩
      refine ⟨fun later member => ?_,tailOrdered⟩
      rcases List.mem_cons.mp member with rfl|inRest
      · exact ordered
      · exact ordered.trans (List.rel_of_pairwise_cons tailOrdered inRest)
    · rintro ⟨first,tailOrdered⟩
      exact ⟨first next List.mem_cons_self,tailOrdered⟩

private def ordered : List RightSignal → Bool
  | [] => true
  | head::tail => adjacentOrdered head tail

private theorem ordered_exact (packets : List RightSignal) :
    ordered packets = true ↔ packets.Pairwise RightSignal.Before := by
  cases packets with
  | nil => simp [ordered]
  | cons head tail => exact adjacentOrdered_exact head tail

/-- A closed initial configuration assembled from certified disjoint
observation ranges. The certificate is erased after construction. -/
structure SignalSchedule where
  packets : List RightSignal
  separated : packets.Pairwise RightSignal.Before

def SignalSchedule.compile (packets : List RightSignal) : Option SignalSchedule :=
  if valid : ordered packets = true then some ⟨packets,(ordered_exact packets).mp valid⟩ else none

theorem SignalSchedule.compile_exact (packets : List RightSignal) :
    (∃ schedule, compile packets = some schedule ∧ schedule.packets = packets) ↔
      packets.Pairwise RightSignal.Before := by
  unfold compile
  split
  · rename_i valid
    exact ⟨fun _ => (ordered_exact packets).mp valid, fun _ => ⟨_,rfl,rfl⟩⟩
  · rename_i invalid
    exact ⟨fun ⟨_,failure,_⟩ => by contradiction,
      fun ok => False.elim (invalid ((ordered_exact packets).mpr ok))⟩

private def assemble : List RightSignal → Config
  | [],_ => false
  | packet::rest,p =>
    if p.2 < packet.origin then false
    else if p.2 ≤ packet.last then packet.emit p
    else assemble rest p

def SignalSchedule.decode (schedule : SignalSchedule) : Config := assemble schedule.packets

theorem SignalSchedule.decode_inside (schedule : SignalSchedule) (packet : RightSignal)
    (member : packet ∈ schedule.packets) (p : Point) (lower : packet.origin ≤ p.2) (upper : p.2 ≤ packet.last) :
    schedule.decode p = packet.emit p := by
  obtain ⟨packets,separated⟩ := schedule
  change assemble packets p = _
  change packet ∈ packets at member
  induction packets with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with same|later
    · subst first
      simp [assemble,Int.not_lt.mpr lower,upper]
    · have order : first.last < packet.origin := List.rel_of_pairwise_cons separated later
      have firstBound := first.origin_le_last
      rw [assemble,if_neg (by omega),if_neg (by omega)]
      exact ih separated.of_cons later

/-- Every admitted packet can be recovered at its own time, regardless
of the payloads, clocks, and labels of the other packets. -/
theorem SignalSchedule.observe_exact (schedule : SignalSchedule) (packet : RightSignal)
    (member : packet ∈ schedule.packets) :
    packet.observe (evolve highLife packet.time schedule.decode) = packet.payload :=
  packet.observe_local schedule.decode (schedule.decode_inside packet member)

theorem SignalSchedule.predictCell_exact (schedule : SignalSchedule) (packet : RightSignal)
    (member : packet ∈ schedule.packets) :
    evolve highLife packet.time schedule.decode packet.site = packet.predictCell :=
  packet.predictCell_local schedule.decode (schedule.decode_inside packet member)

end CVLab.PeriodicColumns.HighLifeStripeOscillator
