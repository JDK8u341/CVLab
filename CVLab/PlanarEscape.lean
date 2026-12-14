import CVLab.PlanarSupportHorizon
import CVLab.PlanarIndexReader
import CVLab.PlanarResidualSparse

namespace CVLab.PlanarSchedule

open PlanarSupport PlanarRaster PlanarIndex PlanarResidual

/-! ### Translating periodic carriers and infinite-horizon decoupling

If a periodic carrier's directional speed along a signed normal `(u, v)`
matches or exceeds the universal `PlanarSupport` speed limit in that
direction, then once it leads any arbitrary (even infinite or chaotic)
configuration `X` by a small constant margin, it decouples from `X` for
all time `t ∈ ℕ` in both Life and HighLife.
-/

/-- A kernel-certified translating periodic pattern (including still lifes
    with `vel = (0, 0)`). -/
structure Carrier (r : Rule) where
  seed : List Point
  period : Nat
  pos : 0 < period
  vel : Point
  cycle : evolve r period (finitePattern seed) = shift vel (finitePattern seed)
  boxMin : Point
  boxMax : Point
  sweep : ∀ s < period, ∀ p, evolve r s (finitePattern seed) p = true →
    boxMin.1 ≤ p.1 ∧ p.1 ≤ boxMax.1 ∧ boxMin.2 ≤ p.2 ∧ p.2 ≤ boxMax.2

namespace Carrier

def place {r : Rule} (C : Carrier r) (origin : Point) : Config :=
  shift origin (finitePattern C.seed)

theorem flight {r : Rule} (C : Carrier r) (origin : Point) (t : Nat) :
    evolve r t (C.place origin) =
      shift (add origin (((t / C.period : Nat) : Int) * C.vel.1,
                         ((t / C.period : Nat) : Int) * C.vel.2))
        (evolve r (t % C.period) (finitePattern C.seed)) := by
  have loop (q : Nat) :
      evolve r (C.period * q) (finitePattern C.seed) =
        shift ((q : Int) * C.vel.1, (q : Int) * C.vel.2) (finitePattern C.seed) := by
    induction q with
    | zero =>
      funext p
      simp [evolve,shift,sub]
    | succ q ih =>
      rw [Nat.mul_succ,evolve_add,ih,evolve_shift,C.cycle,← shift_add]
      have hd : add ((q : Int) * C.vel.1, (q : Int) * C.vel.2) C.vel =
          (((q + 1 : Nat) : Int) * C.vel.1, ((q + 1 : Nat) : Int) * C.vel.2) := by
        apply Prod.ext <;> simp [add,Int.natCast_succ,Int.add_mul,Int.one_mul] <;> omega
      rw [hd]
  have splitT : C.period * (t / C.period) + t % C.period = t := Nat.div_add_mod t C.period
  have h := evolve_add r (C.period * (t / C.period)) (t % C.period) (finitePattern C.seed)
  rw [splitT,loop,evolve_shift] at h
  rw [place,evolve_shift,h,← shift_add]

theorem box_bound {r : Rule} (C : Carrier r) (origin : Point) (t : Nat) (p : Point)
    (hit : evolve r t (C.place origin) p = true) :
    origin.1 + ((t / C.period : Nat) : Int) * C.vel.1 + C.boxMin.1 ≤ p.1 ∧
    p.1 ≤ origin.1 + ((t / C.period : Nat) : Int) * C.vel.1 + C.boxMax.1 ∧
    origin.2 + ((t / C.period : Nat) : Int) * C.vel.2 + C.boxMin.2 ≤ p.2 ∧
    p.2 ≤ origin.2 + ((t / C.period : Nat) : Int) * C.vel.2 + C.boxMax.2 := by
  rw [C.flight origin t,shift] at hit
  have h := C.sweep (t % C.period) (Nat.mod_lt t C.pos) _ hit
  simp only [sub,add,Prod.fst,Prod.snd] at h
  omega

/-- Minimum value of `u * x + v * y` over the axis-aligned box `[lo, hi]`. -/
def minCorner (u v : Int) (lo hi : Point) : Int :=
  (if 0 ≤ u then u * lo.1 else u * hi.1) + (if 0 ≤ v then v * lo.2 else v * hi.2)

theorem minCorner_le (u v : Int) (lo hi p : Point)
    (hx : lo.1 ≤ p.1 ∧ p.1 ≤ hi.1) (hy : lo.2 ≤ p.2 ∧ p.2 ≤ hi.2) :
    minCorner u v lo hi ≤ u * p.1 + v * p.2 := by
  unfold minCorner
  have h1 : (if 0 ≤ u then u * lo.1 else u * hi.1) ≤ u * p.1 := by
    split
    · exact Int.mul_le_mul_of_nonneg_left hx.1 (by assumption)
    · have h := Int.mul_le_mul_of_nonneg_left hx.2 (by omega : 0 ≤ -u)
      rw [Int.neg_mul,Int.neg_mul] at h
      omega
  have h2 : (if 0 ≤ v then v * lo.2 else v * hi.2) ≤ v * p.2 := by
    split
    · exact Int.mul_le_mul_of_nonneg_left hy.1 (by assumption)
    · have h := Int.mul_le_mul_of_nonneg_left hy.2 (by omega : 0 ≤ -v)
      rw [Int.neg_mul,Int.neg_mul] at h
      omega
  omega

theorem signed_above {r : Rule} (C : Carrier r) (origin : Point) (u v : Int) (t : Nat) :
    SignedAbove u v
      (u * origin.1 + v * origin.2 + ((t / C.period : Nat) : Int) * (u * C.vel.1 + v * C.vel.2) +
        minCorner u v C.boxMin C.boxMax)
      (evolve r t (C.place origin)) := by
  intro p hit
  have hb := C.box_bound origin t p hit
  let dx : Int := origin.1 + ((t / C.period : Nat) : Int) * C.vel.1
  let dy : Int := origin.2 + ((t / C.period : Nat) : Int) * C.vel.2
  have hc := minCorner_le u v C.boxMin C.boxMax (p.1 - dx, p.2 - dy)
    ⟨by dsimp [dx]; omega,by dsimp [dx]; omega⟩ ⟨by dsimp [dy]; omega,by dsimp [dy]; omega⟩
  simp only [Prod.fst,Prod.snd] at hc
  have expand : u * p.1 + v * p.2 =
      u * (p.1 - dx) + v * (p.2 - dy) + u * dx + v * dy := by
    rw [Int.mul_sub,Int.mul_sub]; omega
  have drift : u * dx + v * dy =
      u * origin.1 + v * origin.2 + ((t / C.period : Nat) : Int) * (u * C.vel.1 + v * C.vel.2) := by
    dsimp [dx,dy]
    rw [Int.mul_add,Int.mul_add,Int.mul_add]
    have m1 : u * (((t / C.period : Nat) : Int) * C.vel.1) = ((t / C.period : Nat) : Int) * (u * C.vel.1) := by
      rw [← Int.mul_assoc,Int.mul_comm u _,Int.mul_assoc]
    have m2 : v * (((t / C.period : Nat) : Int) * C.vel.2) = ((t / C.period : Nat) : Int) * (v * C.vel.2) := by
      rw [← Int.mul_assoc,Int.mul_comm v _,Int.mul_assoc]
    omega
  omega

end Carrier

private theorem budget_even_add (p q : Int) (m s : Nat) :
    budget p q (2 * m + s) = (m : Int) * two p q + budget p q s := by
  unfold budget
  have hd : (2 * m + s) / 2 = m + s / 2 := by omega
  have hm : (2 * m + s) % 2 = s % 2 := by omega
  rw [hd,hm,Int.natCast_add,Int.add_mul]
  omega

/-- Infinite-horizon decoupling theorem: any even-period carrier whose
    directional drift along `(u, v)` matches or exceeds the universal
    `PlanarSupport` speed limit permanently decouples from any arbitrary
    (even infinite or chaotic) configuration `X` behind the line `u x + v y ≤ a`. -/
theorem escape_forever {r : Rule} (supported : r = life ∨ r = highLife)
    (C : Carrier r) (evenP : C.period % 2 = 0)
    (u v a : Int) (X : Config) (hX : SignedBelow u v a X) (origin : Point)
    (fast : ((C.period / 2 : Nat) : Int) * two (dirP u v) (dirQ u v) ≤ u * C.vel.1 + v * C.vel.2)
    (gap : a + dirBudget u v (C.period - 1) + 2 * (dirP u v + dirQ u v) <
      u * origin.1 + v * origin.2 + Carrier.minCorner u v C.boxMin C.boxMax) :
    (∀ t : Nat, Apart (evolve r t X) (evolve r t (C.place origin))) ∧
      (∀ t : Nat, evolve r t (merge X (C.place origin)) =
        merge (evolve r t X) (evolve r t (C.place origin))) := by
  have quiet : r false 0 = false := by rcases supported with rfl | rfl <;> rfl
  have apartAll (t : Nat) : Apart (evolve r t X) (evolve r t (C.place origin)) := by
    let q : Nat := t / C.period
    let s : Nat := t % C.period
    have hs : s < C.period := Nat.mod_lt t C.pos
    have hsplit : t = 2 * ((C.period / 2) * q) + s := by
      have hdm : C.period * q + s = t := Nat.div_add_mod t C.period
      have hev : C.period = 2 * (C.period / 2) := by omega
      have hmul : C.period * q = 2 * ((C.period / 2) * q) :=
        (congrArg (· * q) hev).trans (Nat.mul_assoc 2 (C.period / 2) q)
      omega
    have hbud : dirBudget u v t =
        (q : Int) * (((C.period / 2 : Nat) : Int) * two (dirP u v) (dirQ u v)) +
          dirBudget u v s := by
      rw [hsplit,dirBudget,budget_even_add]
      simp only [Int.natCast_mul,dirBudget]
      have assoc : (((C.period / 2 : Nat) : Int) * (q : Int)) * two (dirP u v) (dirQ u v) =
          (q : Int) * (((C.period / 2 : Nat) : Int) * two (dirP u v) (dirQ u v)) := by
        rw [Int.mul_comm ((C.period / 2 : Nat) : Int) (q : Int),Int.mul_assoc]
      rw [assoc]
    have hmono : dirBudget u v s ≤ dirBudget u v (C.period - 1) :=
      dirBudget_mono u v (by omega)
    have hdrift : (q : Int) * (((C.period / 2 : Nat) : Int) * two (dirP u v) (dirQ u v)) ≤
        (q : Int) * (u * C.vel.1 + v * C.vel.2) :=
      Int.mul_le_mul_of_nonneg_left fast (Int.ofNat_nonneg q)
    have hwide : 2 * (dirP u v + dirQ u v) <
        (u * origin.1 + v * origin.2 + ((t / C.period : Nat) : Int) * (u * C.vel.1 + v * C.vel.2) +
          Carrier.minCorner u v C.boxMin C.boxMax) - (a + dirBudget u v t) := by
      change 2 * (dirP u v + dirQ u v) <
        (u * origin.1 + v * origin.2 + (q : Int) * (u * C.vel.1 + v * C.vel.2) +
          Carrier.minCorner u v C.boxMin C.boxMax) - (a + dirBudget u v t)
      omega
    exact directional_apart
      (signed_below_bound r supported u v a X hX t)
      (C.signed_above origin u v t)
      hwide
  exact ⟨apartAll,fun t => merge_evolve r quiet X (C.place origin) t fun s _ => apartAll s⟩

/-! ### Concrete kernel-certified Life & HighLife carriers -/

def gliderSE : List Point := [(1,0),(2,1),(0,2),(1,2),(2,2)]
def blockSeed : List Point := [(0,0),(0,1),(1,0),(1,1)]

def gliderBox : PlanarRaster := ⟨(-2,-2),8,8⟩
def blockBox : PlanarRaster := ⟨(-2,-2),6,6⟩

set_option maxHeartbeats 2000000 in
theorem gliderSE_cycle (high : Bool) :
    evolve (rasterRule high) 4 (finitePattern gliderSE) = shift (1,1) (finitePattern gliderSE) := by
  rw [← translate_finitePattern]
  apply checksEvolution_sound (box := gliderBox)
  cases high <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem gliderSE_sweep (high : Bool) (s : Nat) (lt : s < 4) (p : Point)
    (hit : evolve (rasterRule high) s (finitePattern gliderSE) p = true) :
    0 ≤ p.1 ∧ p.1 ≤ 3 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 := by
  have h : gliderBox.checksContained high 3 gliderSE (inBox 0 3 0 3) = true := by
    cases high <;> decide +kernel
  exact of_decide_eq_true (checksContained_sound h s (by omega) p hit)

theorem block_fixed (high : Bool) :
    step (rasterRule high) (finitePattern blockSeed) = finitePattern blockSeed := by
  apply checksEvolution_sound (box := blockBox) (time := 1)
  cases high <;> decide +kernel

theorem rasterRule_supported (high : Bool) : rasterRule high = life ∨ rasterRule high = highLife := by
  cases high
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Standard SE-moving glider, period 4, velocity (1, 1), for both Life and HighLife. -/
def gliderSECarrier (high : Bool) : Carrier (rasterRule high) where
  seed := gliderSE
  period := 4
  pos := by decide
  vel := (1,1)
  cycle := gliderSE_cycle high
  boxMin := (0,0)
  boxMax := (3,3)
  sweep := gliderSE_sweep high

/-- Rightward c/2 LWSS (`PlanarIndex.data`), period 4, velocity (2, 0). -/
def dataCarrier (high : Bool) : Carrier (rasterRule high) where
  seed := data high
  period := 4
  pos := by decide
  vel := (2,0)
  cycle := data_cycle high
  boxMin := (-8,1)
  boxMax := (1,5)
  sweep := fun s lt p h => data_sweep high s (by omega) p h

/-- Leftward c/2 ship (`PlanarIndex.clock`), period 4, velocity (-2, 0). -/
def clockCarrier (high : Bool) : Carrier (rasterRule high) where
  seed := clock high
  period := 4
  pos := by decide
  vel := (-2,0)
  cycle := clock_cycle high
  boxMin := (6,8)
  boxMax := (12,12)
  sweep := fun s lt p h => clock_sweep high s (by omega) p h

/-- Still-life 2×2 block represented as a period-4 velocity-(0,0) carrier. -/
def blockCarrier (high : Bool) : Carrier (rasterRule high) where
  seed := blockSeed
  period := 4
  pos := by decide
  vel := (0,0)
  cycle := by
    rw [steady _ _ (block_fixed high)]
    funext p; simp [shift,sub]
  boxMin := (0,0)
  boxMax := (1,1)
  sweep := by
    intro s _ p hit
    rw [steady _ _ (block_fixed high)] at hit
    rcases p with ⟨x,y⟩
    simp [blockSeed,finitePattern] at hit
    simp only [Prod.fst,Prod.snd]
    omega

/-- Still-life latch from `PlanarIndex` as a period-4 velocity-(0,0) carrier. -/
def latchCarrier (high : Bool) : Carrier (rasterRule high) where
  seed := latch high
  period := 4
  pos := by decide
  vel := (0,0)
  cycle := by
    rw [steady _ _ (latch_fixed high)]
    funext p; simp [shift,sub]
  boxMin := (0,8)
  boxMax := (3,11)
  sweep := by
    intro s _ p hit
    rw [steady _ _ (latch_fixed high)] at hit
    exact latch_bounds high p hit

/-- Still-life settled output from `PlanarIndex` as a period-4 carrier. -/
def settledCarrier (high on : Bool) : Carrier (rasterRule high) where
  seed := settled high on
  period := 4
  pos := by decide
  vel := (0,0)
  cycle := by
    rw [steady _ _ (settled_fixed high on)]
    funext p; simp [shift,sub]
  boxMin := (0,9)
  boxMax := (7,11)
  sweep := by
    intro s _ p hit
    rw [steady _ _ (settled_fixed high on)] at hit
    exact settled_bounds high on p hit

/-- Any SE glider placed with diagonal margin `a + 6 < origin.1 + origin.2`
    permanently escapes any arbitrary configuration `X` in `x + y ≤ a`. -/
theorem gliderSE_escapes_forever (high : Bool) (a : Int) (X : Config)
    (hX : SignedBelow 1 1 a X) (origin : Point) (far : a + 6 < origin.1 + origin.2) :
    (∀ t : Nat, Apart (evolve (rasterRule high) t X)
      (evolve (rasterRule high) t ((gliderSECarrier high).place origin))) ∧
    (∀ t : Nat, evolve (rasterRule high) t (merge X ((gliderSECarrier high).place origin)) =
      merge (evolve (rasterRule high) t X)
        (evolve (rasterRule high) t ((gliderSECarrier high).place origin))) := by
  apply escape_forever (rasterRule_supported high) (gliderSECarrier high) (by decide : 4 % 2 = 0) 1 1 a X hX origin
  · change ((4 / 2 : Nat) : Int) * two (dirP 1 1) (dirQ 1 1) ≤ 1 * 1 + 1 * 1; decide
  · have h1 : dirBudget 1 1 3 = 2 := by decide
    have h2 : dirP 1 1 + dirQ 1 1 = 2 := by decide
    have h3 : Carrier.minCorner 1 1 (0,0) (3,3) = 0 := by decide
    change a + dirBudget 1 1 3 + 2 * (dirP 1 1 + dirQ 1 1) <
      1 * origin.1 + 1 * origin.2 + Carrier.minCorner 1 1 (0,0) (3,3)
    rw [h1,h2,h3]
    omega

/-- Any rightward c/2 LWSS (`data`) permanently escapes any arbitrary
    configuration `X` behind the diagonal `x + y ≤ a` once `a + 13 < origin.1 + origin.2`. -/
theorem data_escapes_diag_pos (high : Bool) (a : Int) (X : Config)
    (hX : SignedBelow 1 1 a X) (origin : Point) (far : a + 13 < origin.1 + origin.2) :
    (∀ t : Nat, Apart (evolve (rasterRule high) t X)
      (evolve (rasterRule high) t ((dataCarrier high).place origin))) ∧
    (∀ t : Nat, evolve (rasterRule high) t (merge X ((dataCarrier high).place origin)) =
      merge (evolve (rasterRule high) t X)
        (evolve (rasterRule high) t ((dataCarrier high).place origin))) := by
  apply escape_forever (rasterRule_supported high) (dataCarrier high) (by decide : 4 % 2 = 0) 1 1 a X hX origin
  · change ((4 / 2 : Nat) : Int) * two (dirP 1 1) (dirQ 1 1) ≤ 1 * 2 + 1 * 0; decide
  · have h1 : dirBudget 1 1 3 = 2 := by decide
    have h2 : dirP 1 1 + dirQ 1 1 = 2 := by decide
    have h3 : Carrier.minCorner 1 1 (-8,1) (1,5) = -7 := by decide
    change a + dirBudget 1 1 3 + 2 * (dirP 1 1 + dirQ 1 1) <
      1 * origin.1 + 1 * origin.2 + Carrier.minCorner 1 1 (-8,1) (1,5)
    rw [h1,h2,h3]
    omega

/-- Symmetrically, `data` permanently escapes any arbitrary configuration `X`
    behind the anti-diagonal `x - y ≤ a` once `a + 19 < origin.1 - origin.2`. -/
theorem data_escapes_diag_neg (high : Bool) (a : Int) (X : Config)
    (hX : SignedBelow 1 (-1) a X) (origin : Point) (far : a + 19 < origin.1 - origin.2) :
    (∀ t : Nat, Apart (evolve (rasterRule high) t X)
      (evolve (rasterRule high) t ((dataCarrier high).place origin))) ∧
    (∀ t : Nat, evolve (rasterRule high) t (merge X ((dataCarrier high).place origin)) =
      merge (evolve (rasterRule high) t X)
        (evolve (rasterRule high) t ((dataCarrier high).place origin))) := by
  apply escape_forever (rasterRule_supported high) (dataCarrier high) (by decide : 4 % 2 = 0) 1 (-1) a X hX origin
  · change ((4 / 2 : Nat) : Int) * two (dirP 1 (-1)) (dirQ 1 (-1)) ≤ 1 * 2 + (-1) * 0; decide
  · have h1 : dirBudget 1 (-1) 3 = 2 := by decide
    have h2 : dirP 1 (-1) + dirQ 1 (-1) = 2 := by decide
    have h3 : Carrier.minCorner 1 (-1) (-8,1) (1,5) = -13 := by decide
    change a + dirBudget 1 (-1) 3 + 2 * (dirP 1 (-1) + dirQ 1 (-1)) <
      1 * origin.1 + (-1) * origin.2 + Carrier.minCorner 1 (-1) (-8,1) (1,5)
    rw [h1,h2,h3]
    omega

/-- Leftward c/2 ship (`clock`) permanently escapes any arbitrary configuration `X`
    behind `-x + y ≤ a` once `a + 10 < -origin.1 + origin.2`. -/
theorem clock_escapes_diag_pos (high : Bool) (a : Int) (X : Config)
    (hX : SignedBelow (-1) 1 a X) (origin : Point) (far : a + 10 < -origin.1 + origin.2) :
    (∀ t : Nat, Apart (evolve (rasterRule high) t X)
      (evolve (rasterRule high) t ((clockCarrier high).place origin))) ∧
    (∀ t : Nat, evolve (rasterRule high) t (merge X ((clockCarrier high).place origin)) =
      merge (evolve (rasterRule high) t X)
        (evolve (rasterRule high) t ((clockCarrier high).place origin))) := by
  apply escape_forever (rasterRule_supported high) (clockCarrier high) (by decide : 4 % 2 = 0) (-1) 1 a X hX origin
  · change ((4 / 2 : Nat) : Int) * two (dirP (-1) 1) (dirQ (-1) 1) ≤ (-1) * (-2) + 1 * 0; decide
  · have h1 : dirBudget (-1) 1 3 = 2 := by decide
    have h2 : dirP (-1) 1 + dirQ (-1) 1 = 2 := by decide
    have h3 : Carrier.minCorner (-1) 1 (6,8) (12,12) = -4 := by decide
    change a + dirBudget (-1) 1 3 + 2 * (dirP (-1) 1 + dirQ (-1) 1) <
      (-1) * origin.1 + 1 * origin.2 + Carrier.minCorner (-1) 1 (6,8) (12,12)
    rw [h1,h2,h3]
    omega

/-- Bridge to `PlanarResidual`: a decoupled escaping carrier and an arbitrary
    remnant tile form a zero-defect `CertifiedTile` on EVERY adaptive `Mesh` `m`,
    so running `PlanarResidual.residual` over arbitrarily huge jumps costs 0 probes. -/
def escapedCertifiedTile {r : Rule} (supported : r = life ∨ r = highLife)
    (C : Carrier r) (evenP : C.period % 2 = 0)
    (u v a : Int) (X : Config) (hX : SignedBelow u v a X) (origin : Point)
    (fast : ((C.period / 2 : Nat) : Int) * two (dirP u v) (dirQ u v) ≤ u * C.vel.1 + v * C.vel.2)
    (gap : a + dirBudget u v (C.period - 1) + 2 * (dirP u v + dirQ u v) <
      u * origin.1 + v * origin.2 + Carrier.minCorner u v C.boxMin C.boxMax)
    (duration : Nat → Nat) : CertifiedTile ⟨r, duration⟩ where
  trace := fun z =>
    merge (evolve r ((Mesh.mk r duration).time z.1) X)
      (evolve r ((Mesh.mk r duration).time z.1) (C.place origin)) z.2
  defects := fun _ => maskEmpty
  exact := by
    have hdec := (escape_forever supported C evenP u v a X hX origin fast gap).2
    intro n p
    have eqTrace : ∀ k, CVLab.layer (fun z =>
        merge (evolve r ((Mesh.mk r duration).time z.1) X)
          (evolve r ((Mesh.mk r duration).time z.1) (C.place origin)) z.2) k =
        evolve r ((Mesh.mk r duration).time k) (merge X (C.place origin)) := by
      intro k
      exact (hdec ((Mesh.mk r duration).time k)).symm
    have hfire : (Mesh.mk r duration).fire n
        (CVLab.layer (fun z =>
          merge (evolve r ((Mesh.mk r duration).time z.1) X)
            (evolve r ((Mesh.mk r duration).time z.1) (C.place origin)) z.2) n) p =
        merge (evolve r ((Mesh.mk r duration).time (n+1)) X)
          (evolve r ((Mesh.mk r duration).time (n+1)) (C.place origin)) p := by
      rw [eqTrace n,Mesh.fire,← evolve_add,hdec]
      rfl
    simp [mem_maskEmpty,defect,hfire]

end CVLab.PlanarSchedule
