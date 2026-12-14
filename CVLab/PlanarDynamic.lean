import CVLab.PlanarCluster

namespace CVLab.PlanarSchedule

open PlanarSupport PlanarRaster PlanarIndex PlanarResidual

/-! ### Zero-template online dynamic carrier discovery & arbitrary-period tick kinematics

Replaces the fixed period-4 `SymKind` template catalog of Round 3 with:
- `DynCarrier (r : Rule)`: any translating or oscillating finite pattern of
  arbitrary positive period `P ≥ 1` and velocity `vel : Point`, backed by a
  sparse `Mask` seed and tight sweep bounding box `[boxMin, boxMax]`.
- `detectCarrier` / `detectPlaced`: a zero-template online certifier that steps
  any candidate component up to `maxP` ticks via `stepSparse`, checks exact
  translational periodicity (`maskEq next (maskShift vel seed)`), and produces
  a kernel-verified `DynCarrier` / `DynPlaced` on the fly — automatically
  certifying oscillators of arbitrary mixed period (period-2 toad/beacon/half-
  traffic-light, period-3 pulsar, period-15 pentadecathlon), composite still
  lifes (24-cell honeyfarm), and spaceships (glider, LWSS, MWSS, HWSS) with
  zero hard-coded shape tables.
- Exact cross-multiplied arbitrary-period tick kinematics:
  - `DynPlaced.jumpTicks (dt : Nat)`: exact O(1) arbitrary-tick fast-forward
    (eliminating the modulo-4 cycle restriction),
  - `dynPairSafeTicks`: cross-multiplied by `P_A * P_B` with zero slack for
    stationary/oscillating pairs of arbitrary mixed periods,
  - `dynEnvSafeTicks`: 16-normal `PlanarSupport` directional tick horizon
    cross-multiplied by `2 * P`, returning `none` (forever escaped) for any
    even- or odd-period spaceship meeting or exceeding the directional speed
    limit.
-/

/-! ### Finite mask translation and tight bounding boxes -/

/-- Translate every point of a finite `Mask` by `d : Point`. -/
def maskShift (d : Point) (m : Mask) : Mask :=
  Std.TreeSet.ofList (m.toList.map fun p => add p d)

theorem maskShift_eval (d : Point) (m : Mask) :
    maskConfig (maskShift d m) = shift d (maskConfig m) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  change p ∈ Std.TreeSet.ofList (m.toList.map fun q => add q d) ↔ sub p d ∈ m
  rw [Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    have heq : sub (add q d) d = q := by apply Prod.ext <;> simp [add,sub] <;> omega
    rw [heq]
    exact Std.TreeSet.mem_toList.mp hq
  · intro hp
    refine ⟨sub p d,Std.TreeSet.mem_toList.mpr hp,?_⟩
    apply Prod.ext <;> simp [add,sub] <;> omega

/-- Axis-aligned union of two bounding boxes `(lo, hi)`. -/
def boxUnion (a b : Point × Point) : Point × Point :=
  ((min a.1.1 b.1.1, min a.1.2 b.1.2), (max a.2.1 b.2.1, max a.2.2 b.2.2))

/-- Tight axis-aligned bounding box `(minPt, maxPt)` of a finite `Mask`,
    or `none` if the mask is empty. -/
def maskBounds (m : Mask) : Option (Point × Point) :=
  m.toList.foldl (fun acc p =>
    match acc with
    | none => some (p, p)
    | some (lo, hi) => some ((min lo.1 p.1, min lo.2 p.2), (max hi.1 p.1, max hi.2 p.2))) none

private theorem foldl_bounds_spec (ps : List Point) (acc : Option (Point × Point)) (lo hi : Point)
    (h : ps.foldl (fun a p =>
      match a with
      | none => some (p, p)
      | some (l, u) => some ((min l.1 p.1, min l.2 p.2), (max u.1 p.1, max u.2 p.2))) acc =
        some (lo, hi)) :
    (∀ l0 u0, acc = some (l0, u0) →
      lo.1 ≤ l0.1 ∧ u0.1 ≤ hi.1 ∧ lo.2 ≤ l0.2 ∧ u0.2 ≤ hi.2) ∧
    (∀ p ∈ ps, lo.1 ≤ p.1 ∧ p.1 ≤ hi.1 ∧ lo.2 ≤ p.2 ∧ p.2 ≤ hi.2) := by
  induction ps generalizing acc with
  | nil =>
    simp only [List.foldl_nil] at h
    refine ⟨?_,fun _ hp => by simp at hp⟩
    intro l0 u0 heq
    rw [heq] at h
    injection h with hpair
    cases hpair
    exact ⟨Int.le_refl _,Int.le_refl _,Int.le_refl _,Int.le_refl _⟩
  | cons q rest ih =>
    simp only [List.foldl_cons] at h
    cases acc with
    | none =>
      dsimp only at h
      obtain ⟨hcov,hrest⟩ := ih (some (q, q)) h
      refine ⟨fun _ _ hsome => by contradiction,?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hcov p p rfl
      · exact hrest p hmem
    | some lu =>
      rcases lu with ⟨l0,u0⟩
      dsimp only at h
      obtain ⟨hcov,hrest⟩ := ih (some ((min l0.1 q.1, min l0.2 q.2), (max u0.1 q.1, max u0.2 q.2))) h
      have hlu := hcov (min l0.1 q.1, min l0.2 q.2) (max u0.1 q.1, max u0.2 q.2) rfl
      simp only [Prod.fst,Prod.snd] at hlu
      refine ⟨?_,?_⟩
      · intro l' u' heq
        injection heq with hpair
        cases hpair
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · omega
        · exact hrest p hmem

theorem maskBounds_sound (m : Mask) (lo hi : Point) (h : maskBounds m = some (lo, hi))
    (p : Point) (hp : maskConfig m p = true) :
    lo.1 ≤ p.1 ∧ p.1 ≤ hi.1 ∧ lo.2 ≤ p.2 ∧ p.2 ≤ hi.2 := by
  have hspec := foldl_bounds_spec m.toList none lo hi h
  exact hspec.2 p (Std.TreeSet.mem_toList.mpr hp)

/-! ### Arbitrary-period dynamic carriers (`DynCarrier`) & online certification -/

/-- A certified translating or oscillating finite `Mask` of arbitrary period
    `period ≥ 1` and cycle displacement `vel : Point`. -/
structure DynCarrier (r : Rule) where
  seed : Mask
  period : Nat
  pos : 0 < period
  vel : Point
  cycle : evolve r period (maskConfig seed) = shift vel (maskConfig seed)
  boxMin : Point
  boxMax : Point
  sweep : ∀ s < period, ∀ p, evolve r s (maskConfig seed) p = true →
    boxMin.1 ≤ p.1 ∧ p.1 ≤ boxMax.1 ∧ boxMin.2 ≤ p.2 ∧ p.2 ≤ boxMax.2

namespace DynCarrier

def place {r : Rule} (C : DynCarrier r) (origin : Point) : Config :=
  shift origin (maskConfig C.seed)

theorem flight {r : Rule} (C : DynCarrier r) (origin : Point) (t : Nat) :
    evolve r t (C.place origin) =
      shift (add origin (((t / C.period : Nat) : Int) * C.vel.1,
                         ((t / C.period : Nat) : Int) * C.vel.2))
        (evolve r (t % C.period) (maskConfig C.seed)) := by
  have loop (q : Nat) :
      evolve r (C.period * q) (maskConfig C.seed) =
        shift ((q : Int) * C.vel.1, (q : Int) * C.vel.2) (maskConfig C.seed) := by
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
  have h := evolve_add r (C.period * (t / C.period)) (t % C.period) (maskConfig C.seed)
  rw [splitT,loop,evolve_shift] at h
  rw [place,evolve_shift,h,← shift_add]

theorem box_bound {r : Rule} (C : DynCarrier r) (origin : Point) (t : Nat) (p : Point)
    (hit : evolve r t (C.place origin) p = true) :
    origin.1 + ((t / C.period : Nat) : Int) * C.vel.1 + C.boxMin.1 ≤ p.1 ∧
    p.1 ≤ origin.1 + ((t / C.period : Nat) : Int) * C.vel.1 + C.boxMax.1 ∧
    origin.2 + ((t / C.period : Nat) : Int) * C.vel.2 + C.boxMin.2 ≤ p.2 ∧
    p.2 ≤ origin.2 + ((t / C.period : Nat) : Int) * C.vel.2 + C.boxMax.2 := by
  rw [C.flight origin t,shift] at hit
  have h := C.sweep (t % C.period) (Nat.mod_lt t C.pos) _ hit
  simp only [sub,add,Prod.fst,Prod.snd] at h
  omega

theorem signed_above {r : Rule} (C : DynCarrier r) (origin : Point) (u v : Int) (t : Nat) :
    SignedAbove u v
      (u * origin.1 + v * origin.2 + ((t / C.period : Nat) : Int) * (u * C.vel.1 + v * C.vel.2) +
        Carrier.minCorner u v C.boxMin C.boxMax)
      (evolve r t (C.place origin)) := by
  intro p hit
  have hb := C.box_bound origin t p hit
  let dx : Int := origin.1 + ((t / C.period : Nat) : Int) * C.vel.1
  let dy : Int := origin.2 + ((t / C.period : Nat) : Int) * C.vel.2
  have hc := Carrier.minCorner_le u v C.boxMin C.boxMax (p.1 - dx, p.2 - dy)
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

end DynCarrier

/-- Embed any static Round 2/3 `Carrier` directly into `DynCarrier`. -/
def Carrier.toDyn {r : Rule} (C : Carrier r) : DynCarrier r where
  seed := Std.TreeSet.ofList C.seed
  period := C.period
  pos := C.pos
  vel := C.vel
  cycle := by
    have hinit : maskConfig (Std.TreeSet.ofList C.seed) = finitePattern C.seed := by
      funext p
      apply Bool.eq_iff_iff.mpr
      change p ∈ Std.TreeSet.ofList C.seed ↔ C.seed.contains p = true
      rw [Std.TreeSet.mem_ofList,List.contains_iff_mem]
    rw [hinit]
    exact C.cycle
  boxMin := C.boxMin
  boxMax := C.boxMax
  sweep := by
    have hinit : maskConfig (Std.TreeSet.ofList C.seed) = finitePattern C.seed := by
      funext p
      apply Bool.eq_iff_iff.mpr
      change p ∈ Std.TreeSet.ofList C.seed ↔ C.seed.contains p = true
      rw [Std.TreeSet.mem_ofList,List.contains_iff_mem]
    rw [hinit]
    exact C.sweep

/-- A dynamically certified carrier placed at `origin` with current phase
    `phase` (interpreted modulo `carrier.period`). -/
structure DynPlaced (r : Rule) where
  carrier : DynCarrier r
  origin : Point
  phase : Nat

namespace DynPlaced

def eval {r : Rule} (c : DynPlaced r) : Config :=
  evolve r (c.phase % c.carrier.period) (c.carrier.place c.origin)

/-- O(1) exact arbitrary-tick fast-forward (no modulo-4 cycle restriction!). -/
def jumpTicks {r : Rule} (c : DynPlaced r) (dt : Nat) : DynPlaced r :=
  let P := c.carrier.period
  let tot := c.phase % P + dt
  let q : Int := ((tot / P : Nat) : Int)
  ⟨c.carrier, add c.origin (q * c.carrier.vel.1, q * c.carrier.vel.2), tot % P⟩

theorem eval_jumpTicks {r : Rule} (c : DynPlaced r) (dt : Nat) :
    evolve r dt c.eval = (c.jumpTicks dt).eval := by
  unfold eval jumpTicks
  dsimp only
  rw [← evolve_add,c.carrier.flight c.origin (c.phase % c.carrier.period + dt),
      Nat.mod_mod,DynCarrier.place,evolve_shift]

/-- Exact live cell mask of `c` at its current phase. -/
def cells {r : Rule} (c : DynPlaced r) : Mask :=
  maskShift c.origin (evolveMask r (c.phase % c.carrier.period) c.carrier.seed)

theorem mem_cells {r : Rule} (q : r false 0 = false) (c : DynPlaced r) (p : Point) :
    p ∈ c.cells ↔ c.eval p = true := by
  have heq : maskConfig c.cells = c.eval := by
    rw [cells,maskShift_eval,evolveMask_exact r q,eval,DynCarrier.place,evolve_shift]
  change maskConfig c.cells p = true ↔ c.eval p = true
  rw [heq]

end DynPlaced

/-- Embed a Round 3 `SymPlaced` into `DynPlaced`. -/
def SymPlaced.toDyn (high : Bool) (c : SymPlaced) : DynPlaced (rasterRule high) :=
  ⟨(c.kind.carrier high).toDyn, c.origin, 0⟩

theorem SymPlaced.toDyn_eval (high : Bool) (c : SymPlaced) :
    (c.toDyn high).eval = c.eval high := by
  unfold SymPlaced.toDyn DynPlaced.eval DynCarrier.place Carrier.toDyn SymPlaced.eval Carrier.place
  simp only [Nat.zero_mod,evolve]
  funext p
  apply Bool.eq_iff_iff.mpr
  change sub p c.origin ∈ Std.TreeSet.ofList (c.kind.carrier high).seed ↔
    (c.kind.carrier high).seed.contains (sub p c.origin) = true
  rw [Std.TreeSet.mem_ofList,List.contains_iff_mem]

/-! ### Zero-template online carrier discovery (`detectCarrier` / `detectPlaced`) -/

private def detectLoop (high : Bool) (seed : Mask) (lo0 : Point) (maxCells : Nat) :
    (fuel s probes : Nat) → (cur : Mask) → (lo hi : Point) →
    (hcur : maskConfig cur = evolve (rasterRule high) s (maskConfig seed)) →
    (hsweep : ∀ k ≤ s, ∀ p, evolve (rasterRule high) k (maskConfig seed) p = true →
      lo.1 ≤ p.1 ∧ p.1 ≤ hi.1 ∧ lo.2 ≤ p.2 ∧ p.2 ≤ hi.2) →
    Option { C : DynCarrier (rasterRule high) // C.seed = seed } × Nat
  | 0, _, probes, _, _, _, _, _ => (none, probes)
  | fuel + 1, s, probes, cur, lo, hi, hcur, hsweep =>
    let next := stepSparse (rasterRule high) cur
    let probes' := probes + (expand 1 cur).size
    have hnext : maskConfig next = evolve (rasterRule high) (s + 1) (maskConfig seed) := by
      have h1 := stepSparse_exact (rasterRule high) (quiet high) cur
      rw [h1,hcur]
      exact (evolve_add (rasterRule high) s 1 (maskConfig seed)).symm
    match hnb : maskBounds next with
    | none => (none, probes')
    | some (nlo, nhi) =>
      if next.size == seed.size then
        let vel := sub nlo lo0
        match heq : maskEq next (maskShift vel seed) with
        | true =>
          let C : DynCarrier (rasterRule high) := {
            seed := seed
            period := s + 1
            pos := Nat.succ_pos s
            vel := vel
            cycle := by
              rw [← hnext,maskEq_sound next (maskShift vel seed) heq,maskShift_eval]
            boxMin := lo
            boxMax := hi
            sweep := fun k hk => hsweep k (by omega)
          }
          (some ⟨C, rfl⟩, probes')
        | false =>
          if next.size > maxCells then (none, probes')
          else
            let b' := boxUnion (lo, hi) (nlo, nhi)
            have hsweep' : ∀ k ≤ s + 1, ∀ p, evolve (rasterRule high) k (maskConfig seed) p = true →
                b'.1.1 ≤ p.1 ∧ p.1 ≤ b'.2.1 ∧ b'.1.2 ≤ p.2 ∧ p.2 ≤ b'.2.2 := by
              intro k hk p hp
              by_cases hle : k ≤ s
              · have h0 := hsweep k hle p hp
                simp only [b',boxUnion,Prod.fst,Prod.snd]; omega
              · have hkeq : k = s + 1 := by omega
                rw [hkeq,← hnext] at hp
                have h0 := maskBounds_sound next nlo nhi hnb p hp
                simp only [b',boxUnion,Prod.fst,Prod.snd]; omega
            detectLoop high seed lo0 maxCells fuel (s + 1) probes' next b'.1 b'.2 hnext hsweep'
      else
        if next.size > maxCells then (none, probes')
        else
          let b' := boxUnion (lo, hi) (nlo, nhi)
          have hsweep' : ∀ k ≤ s + 1, ∀ p, evolve (rasterRule high) k (maskConfig seed) p = true →
              b'.1.1 ≤ p.1 ∧ p.1 ≤ b'.2.1 ∧ b'.1.2 ≤ p.2 ∧ p.2 ≤ b'.2.2 := by
            intro k hk p hp
            by_cases hle : k ≤ s
            · have h0 := hsweep k hle p hp
              simp only [b',boxUnion,Prod.fst,Prod.snd]; omega
            · have hkeq : k = s + 1 := by omega
              rw [hkeq,← hnext] at hp
              have h0 := maskBounds_sound next nlo nhi hnb p hp
              simp only [b',boxUnion,Prod.fst,Prod.snd]; omega
          detectLoop high seed lo0 maxCells fuel (s + 1) probes' next b'.1 b'.2 hnext hsweep'

/-- Zero-template online carrier certifier: evolves `seed` for up to `maxP` ticks
    via `stepSparse` (honestly counting every unit rule probe `(expand 1 cur).size`
    performed), checks exact translational periodicity, and returns a certified
    `DynCarrier (rasterRule high)` alongside the probe count spent. -/
def detectCarrier (high : Bool) (maxP : Nat) (seed : Mask) :
    Option (DynCarrier (rasterRule high)) × Nat :=
  match hb : maskBounds seed with
  | none => (none, 0)
  | some (lo0, hi0) =>
    let maxCells := if maxP ≤ 4 then 2 * seed.size + 4 else min 112 (2 * seed.size + 28)
    let (res, probes) := detectLoop high seed lo0 maxCells maxP 0 0 seed lo0 hi0 rfl
      (fun k hk p hp => by
        have hk0 : k = 0 := by omega
        subst hk0
        exact maskBounds_sound seed lo0 hi0 hb p hp)
    (res.map Subtype.val, probes)

theorem detectCarrier_seed (high : Bool) (maxP : Nat) (seed : Mask)
    (C : DynCarrier (rasterRule high)) (h : (detectCarrier high maxP seed).1 = some C) :
    C.seed = seed := by
  unfold detectCarrier at h
  split at h
  · simp at h
  · rename_i lo0 hi0 hb
    dsimp only at h
    cases hres : (detectLoop high seed lo0 (if maxP ≤ 4 then 2 * seed.size + 4 else min 112 (2 * seed.size + 28)) maxP 0 0 seed lo0 hi0 rfl _).1 with
    | none => rw [hres] at h; simp at h
    | some pair =>
      rw [hres] at h
      simp only [Option.map,Option.some.injEq] at h
      subst h
      exact pair.2

/-- Normalize a component `comp` to local origin `(0, 0)` (keeping probe work in
    tiny integer coordinates even when `comp` sits at `10^50`), run `detectCarrier`,
    and wrap any certified result as a `DynPlaced` whose `eval` equals `maskConfig comp`. -/
def detectPlaced (high : Bool) (maxP : Nat) (comp : Mask) :
    Option (DynPlaced (rasterRule high)) × Nat :=
  match maskBounds comp with
  | none => (none, 0)
  | some (base, _) =>
    let normSeed := maskShift (-base.1, -base.2) comp
    let (res, probes) := detectCarrier high maxP normSeed
    (res.map fun C => ⟨C, base, 0⟩, probes)

theorem detectPlaced_eval (high : Bool) (maxP : Nat) (comp : Mask)
    (c : DynPlaced (rasterRule high)) (h : (detectPlaced high maxP comp).1 = some c) :
    c.eval = maskConfig comp := by
  unfold detectPlaced at h
  cases hb : maskBounds comp with
  | none => rw [hb] at h; simp at h
  | some p0 =>
    rcases p0 with ⟨base,hi⟩
    rw [hb] at h
    dsimp only at h
    cases hdet : (detectCarrier high maxP (maskShift (-base.1, -base.2) comp)).1 with
    | none => rw [hdet] at h; simp at h
    | some C =>
      rw [hdet] at h
      simp only [Option.map,Option.some.injEq] at h
      subst h
      have hseed := detectCarrier_seed high maxP (maskShift (-base.1, -base.2) comp) C hdet
      unfold DynPlaced.eval DynCarrier.place
      simp only [Nat.zero_mod,evolve]
      rw [hseed,maskShift_eval,← shift_add]
      have hzero : add base (-base.1, -base.2) = (0, 0) := by
        apply Prod.ext <;> simp [add] <;> omega
      rw [hzero]
      funext p
      simp [shift,sub]

/-! ### Exact cross-multiplied arbitrary-period tick kinematics -/

/-- Exact lower-bound slack for `P * (((phase + t) / P) * v) ≥ t * v + divMulLo P phase v`.
    Vanishes identically whenever `v = 0`. -/
def divMulLo (P phase : Nat) (v : Int) : Int :=
  (phase : Int) * v - (if 0 ≤ v then ((P - 1 : Nat) : Int) * v else 0)

/-- Exact upper-bound slack for `P * (((phase + t) / P) * v) ≤ t * v + divMulHi P phase v`.
    Vanishes identically whenever `v = 0`. -/
def divMulHi (P phase : Nat) (v : Int) : Int :=
  (phase : Int) * v + (if v < 0 then ((P - 1 : Nat) : Int) * (-v) else 0)

theorem mul_div_mul_ge (P phase t : Nat) (pos : 0 < P) (v : Int) :
    (t : Int) * v + divMulLo P phase v ≤ (P : Int) * ((((phase + t) / P : Nat) : Int) * v) := by
  have hdm : P * ((phase + t) / P) + (phase + t) % P = phase + t := Nat.div_add_mod (phase + t) P
  have hlt : (phase + t) % P < P := Nat.mod_lt (phase + t) pos
  have hlo : (phase : Int) + (t : Int) - ((P - 1 : Nat) : Int) ≤
      (P : Int) * (((phase + t) / P : Nat) : Int) := by omega
  have hhi : (P : Int) * (((phase + t) / P : Nat) : Int) ≤ (phase : Int) + (t : Int) := by omega
  rw [← Int.mul_assoc]
  unfold divMulLo
  by_cases hv : 0 ≤ v
  · rw [if_pos hv]
    have hmul := Int.mul_le_mul_of_nonneg_right hlo hv
    rw [Int.sub_mul,Int.add_mul] at hmul
    omega
  · rw [if_neg hv]
    have hmul := Int.mul_le_mul_of_nonneg_right hhi (by omega : 0 ≤ -v)
    rw [Int.mul_neg,Int.mul_neg,Int.add_mul] at hmul
    omega

theorem mul_div_mul_le (P phase t : Nat) (pos : 0 < P) (v : Int) :
    (P : Int) * ((((phase + t) / P : Nat) : Int) * v) ≤ (t : Int) * v + divMulHi P phase v := by
  have hdm : P * ((phase + t) / P) + (phase + t) % P = phase + t := Nat.div_add_mod (phase + t) P
  have hlt : (phase + t) % P < P := Nat.mod_lt (phase + t) pos
  have hlo : (phase : Int) + (t : Int) - ((P - 1 : Nat) : Int) ≤
      (P : Int) * (((phase + t) / P : Nat) : Int) := by omega
  have hhi : (P : Int) * (((phase + t) / P : Nat) : Int) ≤ (phase : Int) + (t : Int) := by omega
  rw [← Int.mul_assoc]
  unfold divMulHi
  by_cases hv : v < 0
  · rw [if_pos hv]
    have hmul := Int.mul_le_mul_of_nonneg_right hlo (by omega : 0 ≤ -v)
    rw [Int.mul_neg,Int.mul_neg,Int.sub_mul,Int.add_mul] at hmul
    rw [Int.mul_neg ((P - 1 : Nat) : Int) v]
    omega
  · rw [if_neg hv]
    have hmul := Int.mul_le_mul_of_nonneg_right hhi (by omega : 0 ≤ v)
    rw [Int.add_mul] at hmul
    omega

/-- Exact 1D cross-multiplied tick horizon certifying `b` stays strictly more
    than 2 cells above `a` along one axis. Zero slack when `av = bv = 0`. -/
def axisMarginSafe (Pa pa Pb pb : Nat) (ahi av blo bv : Int) : Option Nat :=
  let L : Int := (Pa : Int) * (Pb : Int)
  let g0 : Int := L * (blo - ahi - 2) + (Pa : Int) * divMulLo Pb pb bv - (Pb : Int) * divMulHi Pa pa av
  let dv : Int := (Pa : Int) * bv - (Pb : Int) * av
  marginSafeCycles g0 dv

private theorem axisMarginSafe_sound (Pa pa Pb pb t : Nat)
    (hPa : 0 < Pa) (hPb : 0 < Pb) (ahi av blo bv px qx : Int)
    (hlt : ltOpt t (axisMarginSafe Pa pa Pb pb ahi av blo bv))
    (hpx : px ≤ ahi + (((pa + t) / Pa : Nat) : Int) * av)
    (hqx : blo + (((pb + t) / Pb : Nat) : Int) * bv ≤ qx) :
    2 < qx - px := by
  unfold axisMarginSafe at hlt
  have hm := marginSafeCycles_sound _ _ t hlt
  have hPa0 : (0 : Int) < (Pa : Int) := by omega
  have hPb0 : (0 : Int) < (Pb : Int) := by omega
  have hLpos : (0 : Int) < (Pa : Int) * (Pb : Int) := Int.mul_pos hPa0 hPb0
  have hlo := Int.mul_le_mul_of_nonneg_left (mul_div_mul_ge Pb pb t hPb bv) (by omega : (0 : Int) ≤ (Pa : Int))
  have hhi := Int.mul_le_mul_of_nonneg_left (mul_div_mul_le Pa pa t hPa av) (by omega : (0 : Int) ≤ (Pb : Int))
  have hdiff : (blo - ahi - 2) + (((pb + t) / Pb : Nat) : Int) * bv -
      (((pa + t) / Pa : Nat) : Int) * av ≤ qx - px - 2 := by omega
  have hLdiff := Int.mul_le_mul_of_nonneg_left hdiff (by omega : (0 : Int) ≤ (Pa : Int) * (Pb : Int))
  have hexp : ((Pa : Int) * (Pb : Int)) *
      ((blo - ahi - 2) + (((pb + t) / Pb : Nat) : Int) * bv -
        (((pa + t) / Pa : Nat) : Int) * av) =
      ((Pa : Int) * (Pb : Int)) * (blo - ahi - 2) +
      (Pa : Int) * ((Pb : Int) * ((((pb + t) / Pb : Nat) : Int) * bv)) -
      (Pb : Int) * ((Pa : Int) * ((((pa + t) / Pa : Nat) : Int) * av)) := by
    rw [Int.mul_sub,Int.mul_add]
    have e1 : ((Pa : Int) * (Pb : Int)) * ((((pb + t) / Pb : Nat) : Int) * bv) =
        (Pa : Int) * ((Pb : Int) * ((((pb + t) / Pb : Nat) : Int) * bv)) := by
      rw [Int.mul_assoc]
    have e2 : ((Pa : Int) * (Pb : Int)) * ((((pa + t) / Pa : Nat) : Int) * av) =
        (Pb : Int) * ((Pa : Int) * ((((pa + t) / Pa : Nat) : Int) * av)) := by
      rw [Int.mul_comm (Pa : Int) (Pb : Int),Int.mul_assoc]
    rw [e1,e2]
  have hlo' : (t : Int) * ((Pa : Int) * bv) + (Pa : Int) * divMulLo Pb pb bv ≤
      (Pa : Int) * ((Pb : Int) * ((((pb + t) / Pb : Nat) : Int) * bv)) := by
    rw [Int.mul_add] at hlo
    have e : (Pa : Int) * ((t : Int) * bv) = (t : Int) * ((Pa : Int) * bv) := by
      rw [← Int.mul_assoc,Int.mul_comm (Pa : Int) (t : Int),Int.mul_assoc]
    omega
  have hhi' : (Pb : Int) * ((Pa : Int) * ((((pa + t) / Pa : Nat) : Int) * av)) ≤
      (t : Int) * ((Pb : Int) * av) + (Pb : Int) * divMulHi Pa pa av := by
    rw [Int.mul_add] at hhi
    have e : (Pb : Int) * ((t : Int) * av) = (t : Int) * ((Pb : Int) * av) := by
      rw [← Int.mul_assoc,Int.mul_comm (Pb : Int) (t : Int),Int.mul_assoc]
    omega
  rw [Int.mul_sub (t : Int)] at hm
  have hpos : (0 : Int) < ((Pa : Int) * (Pb : Int)) * (qx - px - 2) := by
    rw [hexp] at hLdiff
    omega
  by_cases hgt : 2 < qx - px
  · exact hgt
  · have hle' : qx - px - 2 ≤ 0 := by omega
    have hnp : ((Pa : Int) * (Pb : Int)) * (qx - px - 2) ≤ 0 := by
      have := Int.mul_le_mul_of_nonneg_left hle' (by omega : (0 : Int) ≤ (Pa : Int) * (Pb : Int))
      simpa [Int.mul_zero] using this
    omega

/-- Exact pairwise safe tick horizon between ANY two arbitrary-period `DynPlaced`
    carriers (returning `none` when safe forever). -/
def dynPairSafeTicks {r : Rule} (a b : DynPlaced r) : Option Nat :=
  let Pa := a.carrier.period
  let Pb := b.carrier.period
  let pa := a.phase % Pa
  let pb := b.phase % Pb
  let amin := a.carrier.boxMin
  let amax := a.carrier.boxMax
  let av := a.carrier.vel
  let bmin := b.carrier.boxMin
  let bmax := b.carrier.boxMax
  let bv := b.carrier.vel
  let xr := axisMarginSafe Pa pa Pb pb (a.origin.1 + amax.1) av.1 (b.origin.1 + bmin.1) bv.1
  let xl := axisMarginSafe Pb pb Pa pa (b.origin.1 + bmax.1) bv.1 (a.origin.1 + amin.1) av.1
  let ya := axisMarginSafe Pa pa Pb pb (a.origin.2 + amax.2) av.2 (b.origin.2 + bmin.2) bv.2
  let yb := axisMarginSafe Pb pb Pa pa (b.origin.2 + bmax.2) bv.2 (a.origin.2 + amin.2) av.2
  maxOpt (maxOpt xr xl) (maxOpt ya yb)

theorem dynPairSafeTicks_sound {r : Rule} (a b : DynPlaced r) (T : Nat)
    (safe : leOpt T (dynPairSafeTicks a b)) (t : Nat) (lt : t < T) :
    Apart (evolve r t a.eval) (evolve r t b.eval) := by
  have hlt : ltOpt t (dynPairSafeTicks a b) := ltOpt_of_lt_leOpt lt safe
  unfold dynPairSafeTicks at hlt
  simp only [ltOpt_maxOpt_iff] at hlt
  intro p q hp hq near
  rw [DynPlaced.eval,← evolve_add] at hp hq
  have ha := a.carrier.box_bound a.origin (a.phase % a.carrier.period + t) p hp
  have hb := b.carrier.box_bound b.origin (b.phase % b.carrier.period + t) q hq
  rcases hlt with (h | h) | (h | h)
  · have hsep := axisMarginSafe_sound a.carrier.period (a.phase % a.carrier.period)
      b.carrier.period (b.phase % b.carrier.period) t a.carrier.pos b.carrier.pos
      (a.origin.1 + a.carrier.boxMax.1) a.carrier.vel.1
      (b.origin.1 + b.carrier.boxMin.1) b.carrier.vel.1 p.1 q.1 h (by omega) (by omega)
    omega
  · have hsep := axisMarginSafe_sound b.carrier.period (b.phase % b.carrier.period)
      a.carrier.period (a.phase % a.carrier.period) t b.carrier.pos a.carrier.pos
      (b.origin.1 + b.carrier.boxMax.1) b.carrier.vel.1
      (a.origin.1 + a.carrier.boxMin.1) a.carrier.vel.1 q.1 p.1 h (by omega) (by omega)
    omega
  · have hsep := axisMarginSafe_sound a.carrier.period (a.phase % a.carrier.period)
      b.carrier.period (b.phase % b.carrier.period) t a.carrier.pos b.carrier.pos
      (a.origin.2 + a.carrier.boxMax.2) a.carrier.vel.2
      (b.origin.2 + b.carrier.boxMin.2) b.carrier.vel.2 p.2 q.2 h (by omega) (by omega)
    omega
  · have hsep := axisMarginSafe_sound b.carrier.period (b.phase % b.carrier.period)
      a.carrier.period (a.phase % a.carrier.period) t b.carrier.pos a.carrier.pos
      (b.origin.2 + b.carrier.boxMax.2) b.carrier.vel.2
      (a.origin.2 + a.carrier.boxMin.2) a.carrier.vel.2 q.2 p.2 h (by omega) (by omega)
    omega

/-- Minimum pairwise safe tick horizon across a list of arbitrary-period carriers. -/
def dynAllPairsSafeTicks {r : Rule} : List (DynPlaced r) → Option Nat
  | [] => none
  | c :: rest =>
    minOpt (rest.foldl (fun acc d => minOpt acc (dynPairSafeTicks c d)) none)
           (dynAllPairsSafeTicks rest)

private theorem foldl_minOpt_leOpt_dyn {α : Type} (xs : List α) (f : α → Option Nat)
    (T : Nat) (acc : Option Nat) :
    leOpt T (xs.foldl (fun a x => minOpt a (f x)) acc) ↔
      leOpt T acc ∧ ∀ x ∈ xs, leOpt T (f x) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons,ih,leOpt_minOpt_iff,List.mem_cons,forall_eq_or_imp]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩, fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem dynAllPairs_evolve {r : Rule} (q : r false 0 = false)
    (cs : List (DynPlaced r)) (T : Nat)
    (safe : leOpt T (dynAllPairsSafeTicks cs)) (t : Nat) (le : t ≤ T) :
    evolve r t (PlanarIndex.layer cs (fun c => c.eval)) =
      PlanarIndex.layer cs (fun c => evolve r t c.eval) := by
  induction cs generalizing t with
  | nil =>
    exact steady r emptyConfig (step_empty r q) t
  | cons c rest ih =>
    simp only [dynAllPairsSafeTicks,leOpt_minOpt_iff,foldl_minOpt_leOpt_dyn] at safe
    obtain ⟨⟨_,hpairs⟩,hrest⟩ := safe
    change evolve r t (merge c.eval (PlanarIndex.layer rest (fun d => d.eval))) =
      merge (evolve r t c.eval) (PlanarIndex.layer rest (fun d => evolve r t d.eval))
    rw [merge_evolve r q,ih hrest t le]
    intro s hs
    rw [ih hrest s (by omega)]
    intro p p' hp hq
    obtain ⟨d,hd,hdp⟩ := (PlanarIndex.layer_iff ..).mp hq
    exact dynPairSafeTicks_sound c d T (hpairs d hd) s (by omega) p p' hp hdp

/-- Arbitrary-tick O(1) macro-jump theorem for mixed-period carrier ensembles. -/
theorem dynAllPairs_jump_exact {r : Rule} (q : r false 0 = false)
    (cs : List (DynPlaced r)) (dt : Nat)
    (safe : leOpt dt (dynAllPairsSafeTicks cs)) :
    evolve r dt (PlanarIndex.layer cs (fun c => c.eval)) =
      PlanarIndex.layer (cs.map (·.jumpTicks dt)) (fun c => c.eval) := by
  rw [dynAllPairs_evolve q cs dt safe dt (Nat.le_refl _)]
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [PlanarIndex.layer_iff,List.mem_map]
  constructor
  · rintro ⟨c,hc,hit⟩
    rw [DynPlaced.eval_jumpTicks] at hit
    exact ⟨c.jumpTicks dt,⟨c,hc,rfl⟩,hit⟩
  · rintro ⟨_,⟨c,hc,rfl⟩,hit⟩
    rw [← DynPlaced.eval_jumpTicks] at hit
    exact ⟨c,hc,hit⟩

/-! ### Exact 16-normal directional tick horizon against active cluster envelopes -/

private theorem two_dirBudget_le (u v : Int) (t : Nat) :
    2 * dirBudget u v t ≤
      (t : Int) * two (dirP u v) (dirQ u v) +
        (2 * one (dirP u v) (dirQ u v) - two (dirP u v) (dirQ u v)) := by
  have hle : two (dirP u v) (dirQ u v) ≤ 2 * one (dirP u v) (dirQ u v) := by
    unfold two; omega
  unfold dirBudget budget
  by_cases hev : t % 2 = 0
  · have h2 : 2 * ((t / 2 : Nat) : Int) = (t : Int) := by omega
    rw [hev]
    simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero]
    rw [← Int.mul_assoc,h2]
    omega
  · have hmod : t % 2 = 1 := by omega
    have h2 : 2 * ((t / 2 : Nat) : Int) = (t : Int) - 1 := by omega
    rw [hmod]
    simp only [Int.natCast_one,Int.one_mul]
    rw [Int.mul_add,← Int.mul_assoc,h2,Int.sub_mul,Int.one_mul]
    omega

/-- Cross-multiplied (`2 * P`) directional tick horizon between an active
    half-space `u x + v y ≤ a` and an arbitrary-period `DynPlaced` carrier `c`.
    Returns `none` (forever escaped) whenever `c` matches or exceeds the
    universal `PlanarSupport` speed limit along `(u, v)` with positive margin. -/
def dynEnvDirTicks {r : Rule} (u v a : Int) (c : DynPlaced r) : Option Nat :=
  let P := c.carrier.period
  let ph := c.phase % P
  let dp := dirP u v
  let dq := dirQ u v
  let vc := u * c.carrier.vel.1 + v * c.carrier.vel.2
  let b0 := u * c.origin.1 + v * c.origin.2 + Carrier.minCorner u v c.carrier.boxMin c.carrier.boxMax
  let g0 := 2 * (P : Int) * (b0 - a - 2 * (dp + dq)) +
    2 * divMulLo P ph vc - (P : Int) * (2 * one dp dq - two dp dq)
  let dv := 2 * vc - (P : Int) * two dp dq
  marginSafeCycles g0 dv

theorem dynEnvDirTicks_sound (high : Bool) (act : Mask) (u v a : Int)
    (hBelow : SignedBelow u v a (maskConfig act)) (c : DynPlaced (rasterRule high))
    (T : Nat) (safe : leOpt T (dynEnvDirTicks u v a c)) (t : Nat) (lt : t < T) :
    Apart (evolve (rasterRule high) t (maskConfig act))
      (evolve (rasterRule high) t c.eval) := by
  unfold dynEnvDirTicks at safe
  have hlt := ltOpt_of_lt_leOpt lt safe
  have hm := marginSafeCycles_sound _ _ t hlt
  let P := c.carrier.period
  let ph := c.phase % P
  let dp := dirP u v
  let dq := dirQ u v
  let vc := u * c.carrier.vel.1 + v * c.carrier.vel.2
  let b0 := u * c.origin.1 + v * c.origin.2 + Carrier.minCorner u v c.carrier.boxMin c.carrier.boxMax
  have hPpos : (0 : Int) < (P : Int) := by have := c.carrier.pos; omega
  have h2Ppos : (0 : Int) < 2 * (P : Int) := by omega
  have hdiv := Int.mul_le_mul_of_nonneg_left (mul_div_mul_ge P ph t c.carrier.pos vc) (by decide : (0 : Int) ≤ 2)
  have hbud := Int.mul_le_mul_of_nonneg_left (two_dirBudget_le u v t) (by omega : (0 : Int) ≤ (P : Int))
  rw [Int.mul_add] at hdiv hbud
  have hdiv' : (t : Int) * (2 * vc) + 2 * divMulLo P ph vc ≤
      (2 * (P : Int)) * ((((ph + t) / P : Nat) : Int) * vc) := by
    have e1 : 2 * ((t : Int) * vc) = (t : Int) * (2 * vc) := by
      rw [← Int.mul_assoc,Int.mul_comm (2 : Int) (t : Int),Int.mul_assoc]
    have e2 : 2 * ((P : Int) * ((((ph + t) / P : Nat) : Int) * vc)) =
        (2 * (P : Int)) * ((((ph + t) / P : Nat) : Int) * vc) := by
      rw [Int.mul_assoc]
    omega
  have hbud' : (2 * (P : Int)) * dirBudget u v t ≤
      (t : Int) * ((P : Int) * two dp dq) + (P : Int) * (2 * one dp dq - two dp dq) := by
    change (P : Int) * (2 * dirBudget u v t) ≤
        (P : Int) * ((t : Int) * two dp dq) + (P : Int) * (2 * one dp dq - two dp dq) at hbud
    have e1 : (P : Int) * (2 * dirBudget u v t) = (2 * (P : Int)) * dirBudget u v t := by
      rw [← Int.mul_assoc,Int.mul_comm (P : Int) (2 : Int),Int.mul_assoc]
    have e2 : (P : Int) * ((t : Int) * two dp dq) = (t : Int) * ((P : Int) * two dp dq) := by
      rw [← Int.mul_assoc,Int.mul_comm (P : Int) (t : Int),Int.mul_assoc]
    rw [e1,e2] at hbud
    exact hbud
  rw [Int.mul_sub (t : Int)] at hm
  have hpos : (0 : Int) < (2 * (P : Int)) *
      ((b0 + (((ph + t) / P : Nat) : Int) * vc) - (a + dirBudget u v t) - 2 * (dp + dq)) := by
    have hexp : (2 * (P : Int)) *
        ((b0 + (((ph + t) / P : Nat) : Int) * vc) - (a + dirBudget u v t) - 2 * (dp + dq)) =
        2 * (P : Int) * (b0 - a - 2 * (dp + dq)) +
        (2 * (P : Int)) * ((((ph + t) / P : Nat) : Int) * vc) -
        (2 * (P : Int)) * dirBudget u v t := by
      have hre : (b0 + (((ph + t) / P : Nat) : Int) * vc) - (a + dirBudget u v t) - 2 * (dp + dq) =
          (b0 - a - 2 * (dp + dq)) + (((ph + t) / P : Nat) : Int) * vc - dirBudget u v t := by omega
      rw [hre,Int.mul_sub,Int.mul_add]
    rw [hexp]
    change 0 < 2 * (P : Int) * (b0 - a - 2 * (dp + dq)) + 2 * divMulLo P ph vc -
        (P : Int) * (2 * one dp dq - two dp dq) +
        ((t : Int) * (2 * vc) - (t : Int) * ((P : Int) * two dp dq)) at hm
    omega
  have hwide : 2 * (dp + dq) < (b0 + (((ph + t) / P : Nat) : Int) * vc) - (a + dirBudget u v t) := by
    by_cases hgt : 2 * (dp + dq) < (b0 + (((ph + t) / P : Nat) : Int) * vc) - (a + dirBudget u v t)
    · exact hgt
    · have hle' : (b0 + (((ph + t) / P : Nat) : Int) * vc) - (a + dirBudget u v t) - 2 * (dp + dq) ≤ 0 := by omega
      have hnp := Int.mul_le_mul_of_nonneg_left hle' (by omega : (0 : Int) ≤ 2 * (P : Int))
      rw [Int.mul_zero] at hnp
      omega
  have hC := c.carrier.signed_above c.origin u v (ph + t)
  rw [DynPlaced.eval,← evolve_add]
  exact directional_apart
    (signed_below_bound (rasterRule high) (rasterRule_supported high) u v a (maskConfig act) hBelow t)
    hC (by dsimp only [P,ph,dp,dq,vc,b0] at hwide ⊢; omega)

/-- Best 16-normal directional tick horizon between an active cluster's `Envelope`
    and an arbitrary-period `DynPlaced` carrier. -/
def dynEnvSafeTicks {r : Rule} (env : Envelope) (c : DynPlaced r) : Option Nat :=
  if env.isEmpty then none
  else env.foldl (fun best e => maxOpt best (dynEnvDirTicks e.1 e.2.1 e.2.2 c)) (some 0)

theorem dynEnvSafeTicks_sound (high : Bool) (act : Mask) (c : DynPlaced (rasterRule high))
    (T : Nat) (safe : leOpt T (dynEnvSafeTicks (clusterEnvelope act) c)) (t : Nat) (lt : t < T) :
    Apart (evolve (rasterRule high) t (maskConfig act))
      (evolve (rasterRule high) t c.eval) := by
  unfold dynEnvSafeTicks at safe
  by_cases hempty : (clusterEnvelope act).isEmpty = true
  · have emptyAct := clusterEnvelope_empty_config act hempty
    rw [emptyAct,steady _ emptyConfig (step_empty _ (quiet high))]
    intro p q hp _
    simp [emptyConfig] at hp
  · rw [if_neg hempty] at safe
    have hlt := ltOpt_of_lt_leOpt lt safe
    have foldMem : ∀ (es : Envelope) (acc : Option Nat),
        ltOpt t (es.foldl (fun best e => maxOpt best (dynEnvDirTicks e.1 e.2.1 e.2.2 c)) acc) →
        ltOpt t acc ∨ ∃ e ∈ es, ltOpt t (dynEnvDirTicks e.1 e.2.1 e.2.2 c) := by
      intro es
      induction es with
      | nil => intro acc h; exact Or.inl h
      | cons e rest ih =>
        intro acc h
        rcases ih (maxOpt acc (dynEnvDirTicks e.1 e.2.1 e.2.2 c)) h with h1 | ⟨e',he',h2⟩
        · rcases ltOpt_maxOpt_iff.mp h1 with ha | hd
          · exact Or.inl ha
          · exact Or.inr ⟨e,List.mem_cons_self,hd⟩
        · exact Or.inr ⟨e',List.mem_cons_of_mem _ he',h2⟩
    rcases foldMem (clusterEnvelope act) (some 0) hlt with h0 | ⟨⟨u,v,a⟩,he,hd⟩
    · simp [ltOpt] at h0
    · have le1 : leOpt (t + 1) (dynEnvDirTicks u v a c) := by
        cases hval : dynEnvDirTicks u v a c with
        | none => trivial
        | some n => rw [hval] at hd; simp [ltOpt] at hd; simp [leOpt]; omega
      exact dynEnvDirTicks_sound high act u v a (clusterEnvelope_sound act u v a he) c (t + 1) le1 t (by omega)

end CVLab.PlanarSchedule
