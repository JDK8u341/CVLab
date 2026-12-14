import CVLab.PlanarScheduler

namespace CVLab.PlanarSchedule

open PlanarSupport PlanarRaster PlanarIndex PlanarResidual

/-! ### $D_4$ dihedral symmetry, temporal phase lifting, and natural-ash carrier library

Proves once and for all that any certified `Carrier` on Life or HighLife
closes under:
- all 8 planar symmetries (`Frame.place` / `Carrier.transform`),
- all temporal phase shifts `s < period` (`Carrier.shiftPhase` via `evolveMask`),
- period doubling (`Carrier.doublePeriod`, lifting period-2 oscillators like
  the blinker into the unified period-4 scheduler).

Also kernel-certifies the standard Life/HighLife natural-ash library
(`blinker`, `beehive`, `loaf`, `boat`, `tub`, `pond`, plus the Life-only
6-cell `ship`, whose dead center has 6 neighbors and therefore births under
HighLife's B6 rule) alongside the Round 2 carriers (`gliderSE`, `data`,
`clock`, `block`, `latch`, `settled`), and exposes an O(1)-projection
`SymKind` catalog with exact canonical-shape lookup (`ShapeTable`).
-/

/-! ### Helper lemmas for `Frame` and `evolveMask` -/

theorem frameRead_add (f : Frame) (c d : Point) :
    f.read (add c d) = add (f.read c) (f.read d) := by
  rcases f with ⟨s,a,b⟩
  cases s <;> cases a <;> cases b <;> simp [Frame.read,add,Int.neg_add]

theorem frameRead_sub (f : Frame) (c d : Point) :
    f.read (sub c d) = sub (f.read c) (f.read d) := by
  rcases f with ⟨s,a,b⟩
  cases s <;> cases a <;> cases b <;> simp [Frame.read,sub] <;> omega

theorem frameRead_moore (f : Frame) : (CVLab.moore.map f.read).Perm CVLab.moore := by
  rcases f with ⟨s,a,b⟩
  cases s <;> cases a <;> cases b <;> decide +kernel

def frameBoxMin (f : Frame) (lo hi : Point) : Point :=
  let a := f.place (lo.1, lo.2)
  let b := f.place (lo.1, hi.2)
  let c := f.place (hi.1, lo.2)
  let d := f.place (hi.1, hi.2)
  (min (min a.1 b.1) (min c.1 d.1), min (min a.2 b.2) (min c.2 d.2))

def frameBoxMax (f : Frame) (lo hi : Point) : Point :=
  let a := f.place (lo.1, lo.2)
  let b := f.place (lo.1, hi.2)
  let c := f.place (hi.1, lo.2)
  let d := f.place (hi.1, hi.2)
  (max (max a.1 b.1) (max c.1 d.1), max (max a.2 b.2) (max c.2 d.2))

theorem frameBox_bound (f : Frame) (lo hi p : Point)
    (h1 : lo.1 ≤ (f.read p).1) (h2 : (f.read p).1 ≤ hi.1)
    (h3 : lo.2 ≤ (f.read p).2) (h4 : (f.read p).2 ≤ hi.2) :
    (frameBoxMin f lo hi).1 ≤ p.1 ∧ p.1 ≤ (frameBoxMax f lo hi).1 ∧
    (frameBoxMin f lo hi).2 ≤ p.2 ∧ p.2 ≤ (frameBoxMax f lo hi).2 := by
  rcases f with ⟨s,a,b⟩
  rcases lo with ⟨x0,y0⟩
  rcases hi with ⟨x1,y1⟩
  rcases p with ⟨px,py⟩
  cases s <;> cases a <;> cases b <;>
    simp only [Frame.read,Frame.place,frameBoxMin,frameBoxMax,Bool.false_eq_true,ite_false,ite_true,
      Prod.fst,Prod.snd] at h1 h2 h3 h4 ⊢ <;> omega

theorem finitePattern_map_place (f : Frame) (cells : List Point) :
    finitePattern (cells.map f.place) = finitePattern cells ∘ f.read := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern,Function.comp_apply,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [Frame.read_place]
    exact hq
  · intro hp
    exact ⟨f.read p,hp,Frame.place_read f p⟩

/-- Lift any certified `Carrier` by an arbitrary $D_4$ planar symmetry `f : Frame`. -/
def Carrier.transform {r : Rule} (f : Frame) (C : Carrier r) : Carrier r where
  seed := C.seed.map f.place
  period := C.period
  pos := C.pos
  vel := f.place C.vel
  cycle := by
    rw [finitePattern_map_place,evolve_reindex r f.read (frameRead_add f) (frameRead_moore f),C.cycle]
    funext p
    simp only [shift,Function.comp_apply,frameRead_sub,Frame.read_place]
  boxMin := frameBoxMin f C.boxMin C.boxMax
  boxMax := frameBoxMax f C.boxMin C.boxMax
  sweep := by
    intro s lt p hit
    rw [finitePattern_map_place,evolve_reindex r f.read (frameRead_add f) (frameRead_moore f)] at hit
    have hb := C.sweep s lt (f.read p) hit
    exact frameBox_bound f C.boxMin C.boxMax p hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

/-- Exact sparse multi-step evolution of a finite `Mask`. -/
def evolveMask (r : Rule) : Nat → Mask → Mask
  | 0, m => m
  | k + 1, m => evolveMask r k (stepSparse r m)

theorem evolveMask_exact (r : Rule) (q : r false 0 = false) (k : Nat) (m : Mask) :
    maskConfig (evolveMask r k m) = evolve r k (maskConfig m) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [evolveMask,ih,stepSparse_exact r q]
    have h := evolve_add r 1 k (maskConfig m)
    simpa only [show 1 + k = k + 1 by omega] using h.symm

def evolveSeed (r : Rule) (k : Nat) (seed : List Point) : List Point :=
  (evolveMask r k (Std.TreeSet.ofList seed)).toList

theorem finitePattern_evolveSeed (r : Rule) (q : r false 0 = false) (k : Nat) (seed : List Point) :
    finitePattern (evolveSeed r k seed) = evolve r k (finitePattern seed) := by
  have hinit : maskConfig (Std.TreeSet.ofList seed) = finitePattern seed := by
    funext p
    apply Bool.eq_iff_iff.mpr
    change p ∈ Std.TreeSet.ofList seed ↔ seed.contains p = true
    rw [Std.TreeSet.mem_ofList,List.contains_iff_mem]
  have hfin : finitePattern (evolveMask r k (Std.TreeSet.ofList seed)).toList =
      maskConfig (evolveMask r k (Std.TreeSet.ofList seed)) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    change (evolveMask r k (Std.TreeSet.ofList seed)).toList.contains p = true ↔
      p ∈ evolveMask r k (Std.TreeSet.ofList seed)
    rw [List.contains_iff_mem,Std.TreeSet.mem_toList]
  rw [evolveSeed,hfin,evolveMask_exact r q,hinit]

/-- Shift any certified `Carrier` to phase `s < C.period` without re-verifying
    any concrete kernel evolution. -/
def Carrier.shiftPhase {r : Rule} (q : r false 0 = false) (C : Carrier r)
    (s : Nat) (lt : s < C.period) : Carrier r where
  seed := evolveSeed r s C.seed
  period := C.period
  pos := C.pos
  vel := C.vel
  cycle := by
    rw [finitePattern_evolveSeed r q s C.seed,← evolve_add,
      show s + C.period = C.period + s by omega,evolve_add,C.cycle,evolve_shift]
  boxMin := (min C.boxMin.1 (C.boxMin.1 + C.vel.1), min C.boxMin.2 (C.boxMin.2 + C.vel.2))
  boxMax := (max C.boxMax.1 (C.boxMax.1 + C.vel.1), max C.boxMax.2 (C.boxMax.2 + C.vel.2))
  sweep := by
    intro k hk p hit
    rw [finitePattern_evolveSeed r q s C.seed,← evolve_add] at hit
    have h0 : C.place (0,0) = finitePattern C.seed := by
      funext z; simp [Carrier.place,shift,sub]
    rw [← h0] at hit
    have hb := C.box_bound (0,0) (s + k) p hit
    have hpos := C.pos
    have hlt2 : (s + k) / C.period < 2 := by
      apply Nat.lt_of_not_ge
      intro hge
      have hmul : C.period * 2 ≤ C.period * ((s + k) / C.period) := Nat.mul_le_mul_left C.period hge
      have hdm := Nat.div_add_mod (s + k) C.period
      omega
    have hq : (s + k) / C.period = 0 ∨ (s + k) / C.period = 1 :=
      (fun x (hx : x < 2) => by omega : ∀ x : Nat, x < 2 → x = 0 ∨ x = 1) _ hlt2
    rcases hq with h0' | h1'
    · rw [h0'] at hb
      simp only [Int.natCast_zero,Int.zero_mul,Int.zero_add,Int.add_zero] at hb
      omega
    · rw [h1'] at hb
      simp only [Int.natCast_one,Int.one_mul,Int.zero_add] at hb
      omega

/-- Lift a period-`P` carrier to period-`2*P` (e.g. lifting period-2 oscillators
    like the blinker into the unified period-4 scheduler). -/
def Carrier.doublePeriod {r : Rule} (C : Carrier r) : Carrier r where
  seed := C.seed
  period := 2 * C.period
  pos := by have := C.pos; omega
  vel := (2 * C.vel.1, 2 * C.vel.2)
  cycle := by
    rw [show 2 * C.period = C.period + C.period by omega,evolve_add,C.cycle,evolve_shift,C.cycle,← shift_add]
    have hvel : add C.vel C.vel = (2 * C.vel.1, 2 * C.vel.2) := by
      apply Prod.ext <;> simp [add] <;> omega
    rw [hvel]
  boxMin := (min C.boxMin.1 (C.boxMin.1 + C.vel.1), min C.boxMin.2 (C.boxMin.2 + C.vel.2))
  boxMax := (max C.boxMax.1 (C.boxMax.1 + C.vel.1), max C.boxMax.2 (C.boxMax.2 + C.vel.2))
  sweep := by
    intro k hk p hit
    have h0 : C.place (0,0) = finitePattern C.seed := by
      funext z; simp [Carrier.place,shift,sub]
    rw [← h0] at hit
    have hb := C.box_bound (0,0) k p hit
    have hpos := C.pos
    have hlt2 : k / C.period < 2 := by
      apply Nat.lt_of_not_ge
      intro hge
      have hmul : C.period * 2 ≤ C.period * (k / C.period) := Nat.mul_le_mul_left C.period hge
      have hdm := Nat.div_add_mod k C.period
      omega
    have hq : k / C.period = 0 ∨ k / C.period = 1 :=
      (fun x (hx : x < 2) => by omega : ∀ x : Nat, x < 2 → x = 0 ∨ x = 1) _ hlt2
    rcases hq with h0' | h1'
    · rw [h0'] at hb
      simp only [Int.natCast_zero,Int.zero_mul,Int.zero_add,Int.add_zero] at hb
      omega
    · rw [h1'] at hb
      simp only [Int.natCast_one,Int.one_mul,Int.zero_add] at hb
      omega

/-! ### Kernel-certified natural ash library -/

def blinkerSeed : List Point := [(0,0),(0,1),(0,2)]
def beehiveSeed : List Point := [(0,1),(0,2),(1,0),(1,3),(2,1),(2,2)]
def loafSeed    : List Point := [(0,1),(0,2),(1,0),(1,3),(2,0),(2,2),(3,1)]
def boatSeed    : List Point := [(0,0),(0,1),(1,0),(1,2),(2,1)]
def tubSeed     : List Point := [(0,1),(1,0),(1,2),(2,1)]
def pondSeed    : List Point := [(0,1),(0,2),(1,0),(1,3),(2,0),(2,3),(3,1),(3,2)]

/-- The 6-cell ship is a still life in Life (`B3/S23`), whereas its dead center
    `(1,1)` has 6 neighbors and births under HighLife (`B36/S23`); for HighLife
    we fall back to the 2×2 block so the slot remains valid for both rules. -/
def shipSeed (high : Bool) : List Point :=
  if high then blockSeed else [(0,0),(0,1),(1,0),(1,2),(2,1),(2,2)]

def blinkerBox : PlanarRaster := ⟨(-3,-2),7,7⟩
def ashBox     : PlanarRaster := ⟨(-2,-2),8,8⟩

theorem blinker_cycle (high : Bool) :
    evolve (rasterRule high) 2 (finitePattern blinkerSeed) = shift (0,0) (finitePattern blinkerSeed) := by
  rw [← translate_finitePattern]
  apply checksEvolution_sound (box := blinkerBox)
  cases high <;> decide +kernel

theorem blinker_sweep (high : Bool) (s : Nat) (lt : s < 2) (p : Point)
    (hit : evolve (rasterRule high) s (finitePattern blinkerSeed) p = true) :
    -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 := by
  have h : blinkerBox.checksContained high 1 blinkerSeed (inBox (-1) 1 0 2) = true := by
    cases high <;> decide +kernel
  exact of_decide_eq_true (checksContained_sound h s (by omega) p hit)

private def stillCarrier (high : Bool) (seed : List Point) (lo hi : Point)
    (fixed : step (rasterRule high) (finitePattern seed) = finitePattern seed)
    (bounds : ∀ p ∈ seed, lo.1 ≤ p.1 ∧ p.1 ≤ hi.1 ∧ lo.2 ≤ p.2 ∧ p.2 ≤ hi.2) :
    Carrier (rasterRule high) where
  seed := seed
  period := 4
  pos := by decide
  vel := (0,0)
  cycle := by
    rw [steady _ _ fixed]
    funext p; simp [shift,sub]
  boxMin := lo
  boxMax := hi
  sweep := by
    intro s _ p hit
    rw [steady _ _ fixed] at hit
    exact bounds p (List.contains_iff_mem.mp hit)

theorem beehive_fixed (high : Bool) :
    step (rasterRule high) (finitePattern beehiveSeed) = finitePattern beehiveSeed := by
  apply checksEvolution_sound (box := ashBox) (time := 1)
  cases high <;> decide +kernel

theorem loaf_fixed (high : Bool) :
    step (rasterRule high) (finitePattern loafSeed) = finitePattern loafSeed := by
  apply checksEvolution_sound (box := ashBox) (time := 1)
  cases high <;> decide +kernel

theorem boat_fixed (high : Bool) :
    step (rasterRule high) (finitePattern boatSeed) = finitePattern boatSeed := by
  apply checksEvolution_sound (box := ashBox) (time := 1)
  cases high <;> decide +kernel

theorem ship_fixed (high : Bool) :
    step (rasterRule high) (finitePattern (shipSeed high)) = finitePattern (shipSeed high) := by
  apply checksEvolution_sound (box := ashBox) (time := 1)
  cases high <;> decide +kernel

theorem tub_fixed (high : Bool) :
    step (rasterRule high) (finitePattern tubSeed) = finitePattern tubSeed := by
  apply checksEvolution_sound (box := ashBox) (time := 1)
  cases high <;> decide +kernel

theorem pond_fixed (high : Bool) :
    step (rasterRule high) (finitePattern pondSeed) = finitePattern pondSeed := by
  apply checksEvolution_sound (box := ashBox) (time := 1)
  cases high <;> decide +kernel

def blinkerBaseCarrier (high : Bool) : Carrier (rasterRule high) where
  seed := blinkerSeed
  period := 2
  pos := by decide
  vel := (0,0)
  cycle := blinker_cycle high
  boxMin := (-1,0)
  boxMax := (1,2)
  sweep := blinker_sweep high

def blinkerCarrier (high : Bool) : Carrier (rasterRule high) :=
  (blinkerBaseCarrier high).doublePeriod

def beehiveCarrier (high : Bool) : Carrier (rasterRule high) :=
  stillCarrier high beehiveSeed (0,0) (2,3) (beehive_fixed high) (by decide)

def loafCarrier (high : Bool) : Carrier (rasterRule high) :=
  stillCarrier high loafSeed (0,0) (3,3) (loaf_fixed high) (by decide)

def boatCarrier (high : Bool) : Carrier (rasterRule high) :=
  stillCarrier high boatSeed (0,0) (2,2) (boat_fixed high) (by decide)

def shipCarrier (high : Bool) : Carrier (rasterRule high) :=
  stillCarrier high (shipSeed high) (0,0) (2,2) (ship_fixed high) (by cases high <;> decide)

def tubCarrier (high : Bool) : Carrier (rasterRule high) :=
  stillCarrier high tubSeed (0,0) (2,2) (tub_fixed high) (by decide)

def pondCarrier (high : Bool) : Carrier (rasterRule high) :=
  stillCarrier high pondSeed (0,0) (3,3) (pond_fixed high) (by decide)

/-! ### Unified $D_4$-closed, phase-closed period-4 carrier catalog (`SymKind`) -/

inductive SymKind where
  | glider (f : Frame) (ph : Fin 4)
  | data (f : Frame) (ph : Fin 4)
  | clock (f : Frame) (ph : Fin 4)
  | blinker (swap : Bool)
  | block
  | beehive (swap : Bool)
  | loaf (f : Frame)
  | boat (f : Frame)
  | ship (f : Frame)
  | tub
  | pond
  | latch (f : Frame)
  | settledOff (f : Frame)
  | settledOn (f : Frame)
  deriving DecidableEq

def SymKind.carrier (high : Bool) : SymKind → Carrier (rasterRule high)
  | .glider f ph  => ((gliderSECarrier high).shiftPhase (quiet high) ph.val ph.isLt).transform f
  | .data f ph    => ((dataCarrier high).shiftPhase (quiet high) ph.val ph.isLt).transform f
  | .clock f ph   => ((clockCarrier high).shiftPhase (quiet high) ph.val ph.isLt).transform f
  | .blinker s    => (blinkerCarrier high).transform ⟨s,false,false⟩
  | .block        => blockCarrier high
  | .beehive s    => (beehiveCarrier high).transform ⟨s,false,false⟩
  | .loaf f       => (loafCarrier high).transform f
  | .boat f       => (boatCarrier high).transform f
  | .ship f       => (shipCarrier high).transform f
  | .tub          => tubCarrier high
  | .pond         => pondCarrier high
  | .latch f      => (latchCarrier high).transform f
  | .settledOff f => (settledCarrier high false).transform f
  | .settledOn f  => (settledCarrier high true).transform f

theorem SymKind.period_eq_four (high : Bool) (k : SymKind) :
    (k.carrier high).period = 4 := by
  cases k <;> rfl

/-- O(1) pure-integer velocity projection (never evaluates `evolveSeed` at runtime). -/
def SymKind.vel : SymKind → Point
  | .glider f _ => f.place (1,1)
  | .data f _   => f.place (2,0)
  | .clock f _  => f.place (-2,0)
  | _           => (0,0)

theorem SymKind.vel_eq (high : Bool) (k : SymKind) :
    (k.carrier high).vel = k.vel := by
  cases k with
  | glider f ph => rfl
  | data f ph => rfl
  | clock f ph => rfl
  | blinker s => cases s <;> rfl
  | block => rfl
  | beehive s => cases s <;> rfl
  | loaf f => rcases f with ⟨s,a,b⟩; cases s <;> cases a <;> cases b <;> rfl
  | boat f => rcases f with ⟨s,a,b⟩; cases s <;> cases a <;> cases b <;> rfl
  | ship f => rcases f with ⟨s,a,b⟩; cases s <;> cases a <;> cases b <;> rfl
  | tub => rfl
  | pond => rfl
  | latch f => rcases f with ⟨s,a,b⟩; cases s <;> cases a <;> cases b <;> rfl
  | settledOff f => rcases f with ⟨s,a,b⟩; cases s <;> cases a <;> cases b <;> rfl
  | settledOn f => rcases f with ⟨s,a,b⟩; cases s <;> cases a <;> cases b <;> rfl

/-- O(1) pure-integer bounding-box projections (never evaluate `evolveSeed` at runtime). -/
def SymKind.boxMin : SymKind → Point
  | .glider f _   => frameBoxMin f (0,0) (4,4)
  | .data f _     => frameBoxMin f (-8,1) (3,5)
  | .clock f _    => frameBoxMin f (4,8) (12,12)
  | .blinker s    => frameBoxMin ⟨s,false,false⟩ (-1,0) (1,2)
  | .block        => (0,0)
  | .beehive s    => frameBoxMin ⟨s,false,false⟩ (0,0) (2,3)
  | .loaf f       => frameBoxMin f (0,0) (3,3)
  | .boat f       => frameBoxMin f (0,0) (2,2)
  | .ship f       => frameBoxMin f (0,0) (2,2)
  | .tub          => (0,0)
  | .pond         => (0,0)
  | .latch f      => frameBoxMin f (0,8) (3,11)
  | .settledOff f => frameBoxMin f (0,9) (7,11)
  | .settledOn f  => frameBoxMin f (0,9) (7,11)

def SymKind.boxMax : SymKind → Point
  | .glider f _   => frameBoxMax f (0,0) (4,4)
  | .data f _     => frameBoxMax f (-8,1) (3,5)
  | .clock f _    => frameBoxMax f (4,8) (12,12)
  | .blinker s    => frameBoxMax ⟨s,false,false⟩ (-1,0) (1,2)
  | .block        => (1,1)
  | .beehive s    => frameBoxMax ⟨s,false,false⟩ (0,0) (2,3)
  | .loaf f       => frameBoxMax f (0,0) (3,3)
  | .boat f       => frameBoxMax f (0,0) (2,2)
  | .ship f       => frameBoxMax f (0,0) (2,2)
  | .tub          => (2,2)
  | .pond         => (3,3)
  | .latch f      => frameBoxMax f (0,8) (3,11)
  | .settledOff f => frameBoxMax f (0,9) (7,11)
  | .settledOn f  => frameBoxMax f (0,9) (7,11)

theorem SymKind.boxMin_eq (high : Bool) (k : SymKind) :
    (k.carrier high).boxMin = k.boxMin := by
  cases k <;> rfl

theorem SymKind.boxMax_eq (high : Bool) (k : SymKind) :
    (k.carrier high).boxMax = k.boxMax := by
  cases k <;> rfl

/-- Embed Round 2 `Kind` directly into `SymKind`. -/
def Kind.toSym : Kind → SymKind
  | .gliderSE   => .glider ⟨false,false,false⟩ ⟨0, by decide⟩
  | .data       => .data ⟨false,false,false⟩ ⟨0, by decide⟩
  | .clock      => .clock ⟨false,false,false⟩ ⟨0, by decide⟩
  | .block      => .block
  | .latch      => .latch ⟨false,false,false⟩
  | .settledOff => .settledOff ⟨false,false,false⟩
  | .settledOn  => .settledOn ⟨false,false,false⟩

private theorem frame_id_read (p : Point) :
    ({ swap := false, negX := false, negY := false } : Frame).read p = p := by
  cases p; rfl

theorem Carrier.transform_id {r : Rule} (C : Carrier r) (origin : Point) :
    (C.transform ⟨false,false,false⟩).place origin = C.place origin := by
  funext p
  simp only [Carrier.transform,Carrier.place,shift,finitePattern_map_place,
    Function.comp_apply,frame_id_read]

theorem Carrier.shiftPhase_zero {r : Rule} (q : r false 0 = false) (C : Carrier r)
    (lt : 0 < C.period) (origin : Point) :
    (C.shiftPhase q 0 lt).place origin = C.place origin := by
  funext p
  simp only [Carrier.shiftPhase,Carrier.place,shift,finitePattern_evolveSeed r q,evolve]

theorem Kind.toSym_eval (high : Bool) (k : Kind) (origin : Point) :
    ((k.toSym.carrier high).place origin) = (k.carrier high).place origin := by
  cases k <;>
    simp only [Kind.toSym,SymKind.carrier,Kind.carrier,Carrier.transform_id,Carrier.shiftPhase_zero]

/-! ### Placed symmetric carrier and canonical shape lookup table -/

structure SymPlaced where
  kind : SymKind
  origin : Point
  deriving DecidableEq

def SymPlaced.eval (high : Bool) (c : SymPlaced) : Config :=
  (c.kind.carrier high).place c.origin

def SymPlaced.jumpCycles (c : SymPlaced) (q : Nat) : SymPlaced :=
  let v := c.kind.vel
  ⟨c.kind, add c.origin ((q : Int) * v.1, (q : Int) * v.2)⟩

def SymPlaced.cells (high : Bool) (c : SymPlaced) : Mask :=
  Std.TreeSet.ofList ((c.kind.carrier high).seed.map fun p => add p c.origin)

theorem SymPlaced.mem_cells (high : Bool) (c : SymPlaced) (p : Point) :
    p ∈ c.cells high ↔ c.eval high p = true := by
  simp only [SymPlaced.cells,SymPlaced.eval,Carrier.place,shift,finitePattern,
    Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    have eq : sub (add q c.origin) c.origin = q := by apply Prod.ext <;> simp [add,sub] <;> omega
    rw [eq]
    exact hq
  · intro hp
    refine ⟨sub p c.origin,hp,?_⟩
    apply Prod.ext <;> simp [add,sub] <;> omega

theorem SymPlaced.eval_jumpCycles (high : Bool) (c : SymPlaced) (q : Nat) :
    evolve (rasterRule high) (4 * q) (c.eval high) = (c.jumpCycles q).eval high := by
  rw [SymPlaced.eval,(c.kind.carrier high).flight c.origin (4 * q),SymKind.period_eq_four,
    SymKind.vel_eq]
  have hd : 4 * q / 4 = q := by omega
  have hm : 4 * q % 4 = 0 := by omega
  rw [hd,hm]
  rfl

/-- Canonical bounding-box corner and normalized point list of a finite mask. -/
def maskMinCorner (m : Mask) : Option Point :=
  m.toList.foldl (fun acc p =>
    match acc with
    | none => some p
    | some q => some (min q.1 p.1, min q.2 p.2)) none

def normalizeMask (m : Mask) : Option (Point × List Point) :=
  match maskMinCorner m with
  | none => none
  | some base => some (base, m.toList.map fun p => sub p base)

def comparePointList : List Point → List Point → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys =>
    match compare a b with
    | .eq => comparePointList xs ys
    | ord => ord

/-- Complete list of all `SymKind` entries indexed into the shape lookup table.
    Ordered so still lifes/oscillators take precedence when shapes coincide. -/
def allSymKinds : List SymKind :=
  let phs : List (Fin 4) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  [.block, .tub, .pond, .blinker false, .blinker true, .beehive false, .beehive true] ++
  (frames.map .boat) ++ (frames.map .ship) ++ (frames.map .loaf) ++
  (frames.flatMap fun f => phs.map fun ph => SymKind.glider f ph) ++
  (frames.flatMap fun f => phs.map fun ph => SymKind.data f ph) ++
  (frames.flatMap fun f => phs.map fun ph => SymKind.clock f ph) ++
  (frames.map .latch) ++ (frames.map .settledOn) ++ (frames.map .settledOff)

abbrev ShapeTable := Std.TreeMap (List Point) (SymKind × Point) comparePointList

/-- Build the canonical normalized shape table once per rule (`high`).
    Maps normalized `List Point` → `(kind, baseOffset)`, where `origin = sub compMin baseOffset`. -/
def buildShapeTable (high : Bool) : ShapeTable :=
  allSymKinds.foldl (fun tbl k =>
    let seedMask : Mask := Std.TreeSet.ofList (k.carrier high).seed
    match normalizeMask seedMask with
    | none => tbl
    | some (base, norm) =>
      if tbl.contains norm then tbl else tbl.insert norm (k, base))
    (Std.TreeMap.empty : ShapeTable)

/-- Exact equality check between two finite `Mask`s. -/
def maskEq (a b : Mask) : Bool :=
  a.toList.all (fun p => b.contains p) && b.toList.all (fun p => a.contains p)

theorem maskEq_sound (a b : Mask) (ok : maskEq a b = true) :
    maskConfig a = maskConfig b := by
  simp only [maskEq,Bool.and_eq_true,List.all_eq_true] at ok
  funext p
  apply Bool.eq_iff_iff.mpr
  change p ∈ a ↔ p ∈ b
  exact ⟨fun ha => ok.1 p (Std.TreeSet.mem_toList.mpr ha),
         fun hb => ok.2 p (Std.TreeSet.mem_toList.mpr hb)⟩

/-- Match a finite component `comp` against the precomputed `ShapeTable` and
    verify exact cell-for-cell equality (`maskEq`). -/
def matchComponent (high : Bool) (tbl : ShapeTable) (comp : Mask) : Option SymPlaced :=
  if comp.size > 12 then none
  else
    match normalizeMask comp with
    | none => none
    | some (compMin, norm) =>
      match tbl.get? norm with
      | none => none
      | some (k, baseOffset) =>
        let c : SymPlaced := ⟨k, sub compMin baseOffset⟩
        if maskEq (c.cells high) comp then some c else none

theorem matchComponent_sound (high : Bool) (tbl : ShapeTable) (comp : Mask) (c : SymPlaced)
    (hit : matchComponent high tbl comp = some c) :
    c.eval high = maskConfig comp := by
  unfold matchComponent at hit
  split at hit
  · contradiction
  · cases hnorm : normalizeMask comp with
    | none => rw [hnorm] at hit; contradiction
    | some pair =>
      rcases pair with ⟨compMin, norm⟩
      rw [hnorm] at hit
      dsimp only at hit
      cases hget : tbl.get? norm with
      | none => rw [hget] at hit; contradiction
      | some entry =>
        rcases entry with ⟨k, baseOffset⟩
        rw [hget] at hit
        dsimp only at hit
        split at hit
        · rename_i heq
          injection hit with hc
          subst hc
          have hm := maskEq_sound _ _ heq
          funext p
          rw [← congrFun hm p]
          apply Bool.eq_iff_iff.mpr
          exact (SymPlaced.mem_cells high _ p).symm
        · contradiction

end CVLab.PlanarSchedule
