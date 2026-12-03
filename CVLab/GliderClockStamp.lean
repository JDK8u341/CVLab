import CVLab.RectangleGliderSlots

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider

/-- A signature invariant under moving between zero-aligned slots. -/
def pointStamp (p : Point) : Point := (transverse p - 7 * laneAt p,p.2 % 4)

def localStamp (drift : Fin 4) (q : Point) : Point :=
  (transverse q,(q.2 + drift.val) % 4)

/-- Five possible signatures at a given phase and diagonal drift modulo four. -/
def clockStamp (phase drift : Fin 4) : List Point :=
  (pulsePhase phase).map (localStamp drift)

/-- Start of the pair of consecutive diagonal cells specific to each phase. -/
def pairStart : Fin 4 → Point
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (0,2)
  | _ => (1,1)

private theorem pair_in_phase (phase : Fin 4) :
    pairStart phase ∈ pulsePhase phase ∧ add (pairStart phase) (1,1) ∈ pulsePhase phase := by
  exact (by decide +kernel : ∀ k : Fin 4,
    pairStart k ∈ pulsePhase k ∧ add (pairStart k) (1,1) ∈ pulsePhase k) phase

/-- Two positive cells in one prescribed diagonal pair determine the phase and
    the drift residue, even if they were attributed to different occupied slots. -/
theorem clockStamp_pair (a b c d : Fin 4)
    (first : localStamp b (pairStart a) ∈ clockStamp c d)
    (second : localStamp b (add (pairStart a) (1,1)) ∈ clockStamp c d) : a = c ∧ b = d := by
  exact (by decide +kernel : ∀ i j k m : Fin 4,
    localStamp j (pairStart i) ∈ clockStamp k m →
    localStamp j (add (pairStart i) (1,1)) ∈ clockStamp k m → i = k ∧ j = m) a b c d first second

/-- The support signatures give sixteen distinct sets, independently of their
    list order. The separating pair suffices for the forward implication. -/
theorem clockStamp_subset_iff (a b c d : Fin 4) :
    (∀ p ∈ clockStamp a b, p ∈ clockStamp c d) ↔ a = c ∧ b = d := by
  constructor
  · intro subset
    obtain ⟨lo,hi⟩ := pair_in_phase a
    exact clockStamp_pair a b c d
      (subset _ (List.mem_map.mpr ⟨_,lo,rfl⟩)) (subset _ (List.mem_map.mpr ⟨_,hi,rfl⟩))
  · rintro ⟨rfl,rfl⟩ p hp
    exact hp

/-- For a single positive signature, every template phase remains possible
    with a suitable drift residue. This statement concerns the signature
    before imposing any further bounds on the slot coordinates or clock. -/
theorem clockStamp_one_point (a b c : Fin 4) (q : Point) (mem : q ∈ pulsePhase a) :
    ∃ d : Fin 4, localStamp b q ∈ clockStamp c d := by
  have checked : ∀ i j k : Fin 4, (pulsePhase i).all (fun p =>
      (List.finRange 4).any fun d => (clockStamp k d).contains (localStamp j p)) = true := by
    decide +kernel
  obtain ⟨d,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp (checked a b c) q mem)
  exact ⟨d,List.contains_iff_mem.mp h⟩

def clockPhase (t : Nat) : Fin 4 := ⟨t%4,Nat.mod_lt _ (by decide)⟩

def clockDriftMod (t : Nat) : Fin 4 := ⟨(t/4)%4,Nat.mod_lt _ (by decide)⟩

private theorem local_transverse (phase : Fin 4) (q : Point) (mem : q ∈ pulsePhase phase) :
    -2 ≤ transverse q ∧ transverse q ≤ 1 := by
  have bounded : ∀ k : Fin 4, (pulsePhase k).all (fun p => decide (-2 ≤ transverse p ∧ transverse p ≤ 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (bounded phase) q mem)

private theorem offset_stamp (time : Nat) (lane row : Int) (q : Point)
    (mem : q ∈ pulsePhase (clockPhase time)) :
    pointStamp (7*lane+4*row+↑(time/4)+q.1,4*row+↑(time/4)+q.2) =
      localStamp (clockDriftMod time) q := by
  obtain ⟨lo,hi⟩ := local_transverse _ _ mem
  dsimp only [transverse] at lo hi
  apply Prod.ext
  · dsimp [pointStamp,localStamp,transverse,laneAt]
    omega
  · dsimp [pointStamp,localStamp,clockDriftMod]
    omega

/-- Every positive point has one of the five allowed physical signatures. -/
theorem live_stamp (c : Cover l r) (time : Nat) (p : Point)
    (live : (prepare c time).read p = true) :
    pointStamp p ∈ clockStamp (clockPhase time) (clockDriftMod time) := by
  obtain ⟨lane,row,q,_,shape,rfl⟩ := (read_iff_slotPoint c time p).mp live
  rw [show pointStamp (slotPoint time lane row q) = localStamp (clockDriftMod time) q from
    offset_stamp time lane row q shape]
  exact List.mem_map.mpr ⟨q,shape,rfl⟩

/-- Any one occupied slot realizes the entire signature set of the scene. -/
theorem stamp_occurs_iff (c : Cover l r) (time : Nat) (nonempty : ∃ lane row : Int, slot c lane row = true)
    (value : Point) :
    (∃ p, (prepare c time).read p = true ∧ pointStamp p = value) ↔
      value ∈ clockStamp (clockPhase time) (clockDriftMod time) := by
  constructor
  · rintro ⟨p,on,rfl⟩
    exact live_stamp c time p on
  · intro present
    obtain ⟨lane,row,occupied⟩ := nonempty
    obtain ⟨q,shape,rfl⟩ := List.mem_map.mp present
    exact ⟨slotPoint time lane row q,
      (read_iff_slotPoint c time _).mpr ⟨lane,row,q,occupied,shape,rfl⟩,offset_stamp time lane row q shape⟩

/-- Two specified positive readings determine an unknown clock modulo sixteen.
    The queried scene may have different dimensions and an arbitrary payload. -/
theorem clock_mod16_of_pair (b : Cover l r) (s t : Nat) (lane row : Int)
    (first : (prepare b t).read (slotPoint s lane row (pairStart (clockPhase s))) = true)
    (second : (prepare b t).read (slotPoint s lane row (add (pairStart (clockPhase s)) (1,1))) = true) :
    s%16 = t%16 := by
  obtain ⟨firstMem,secondMem⟩ := pair_in_phase (clockPhase s)
  have physical (q : Point) (mem : q ∈ pulsePhase (clockPhase s))
      (on : (prepare b t).read (slotPoint s lane row q) = true) :
      localStamp (clockDriftMod s) q ∈ clockStamp (clockPhase t) (clockDriftMod t) := by
    have fromSite := live_stamp b t _ on
    rwa [show pointStamp (slotPoint s lane row q) = localStamp (clockDriftMod s) q from
      offset_stamp s lane row q mem] at fromSite
  obtain ⟨phase,drift⟩ := clockStamp_pair _ _ _ _ (physical _ firstMem first) (physical _ secondMem second)
  have samePhase := congrArg Fin.val phase
  have sameDrift := congrArg Fin.val drift
  dsimp only [clockPhase,clockDriftMod] at samePhase sameDrift
  omega

/-- Whole-plane equality of two zero-aligned scenes with any occupied slot
    forces their clocks to agree modulo sixteen. -/
theorem clock_mod16_of_plane_eq (a : Cover l r) (b : Cover l' r') (s t : Nat)
    (nonempty : ∃ lane row : Int, slot a lane row = true)
    (same : (prepare a s).read = (prepare b t).read) : s%16 = t%16 := by
  obtain ⟨lane,row,occupied⟩ := nonempty
  have lit (q : Point) (shape : q ∈ pulsePhase (clockPhase s)) :
      (prepare b t).read (slotPoint s lane row q) = true := by
    rw [← same]
    exact (read_iff_slotPoint a s _).mpr ⟨lane,row,q,occupied,shape,rfl⟩
  obtain ⟨first,second⟩ := pair_in_phase (clockPhase s)
  exact clock_mod16_of_pair b s t lane row (lit _ first) (lit _ second)

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider
