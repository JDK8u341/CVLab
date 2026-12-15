import CVLab.PlanarSymmetry

namespace CVLab.RecursiveInteraction

open PlanarSupport PlanarRaster PlanarIndex PlanarSchedule

/-! ### General Affine-Isometry Recursive Interaction Dynamics (`D₄ ⋉ ℤ²`)

Unifies arbitrary planar affine isometries `R ∈ D₄ ⋉ ℤ²` (translations, rotations,
reflections, and glide reflections) with periodic carrier chains:

  Given ANY affine isometry `R`, ANY rule `r` with quiescent vacuum, and ANY
  periodic carrier `B₀` (`T^P(B₀) = S_{vel}(B₀)`), if the base collision satisfies
  `T^P(A ∪ B₀) = R(A)` and the queued carriers `G_j := R^j(S_{-j·vel}(B₀))`
  remain mutually separated (`Apart`) from `A ∪ B₀` and from one another over
  `0 ≤ t < P`, then for EVERY `n ≥ 1`:

    1. `T^P(X_n) = R(X_{n-1})`            (`AffineRecChain.chain_step_period`),
    2. `T^{k·P}(X_n) = R^k(X_{n-k})`      (`AffineRecChain.chain_iter_period`),
    3. `T^{n·P}(X_n) = R^n(A)`            (`AffineRecChain.chain_complete`),
    4. Exact `O(1)` / `O(log n)` direct spacetime point query evaluator
       (`AffineRecChain.fastQuery_exact`) evaluating arbitrary `(n, t, p)`
       (e.g. `n = 10⁵⁰`) without simulating `n` collisions.

Instantiated under ONE theorem across three genuinely distinct real reactions
spanning all three target classes (spaceship, still life, oscillator) and all
three affine isometry types (180° rotation, knight translation, glide reflection):
  1. `KickbackRot180` — Charter §6 exact 180°-rotation glider ping-pong
     (`T²⁸(X_n) = R(X_{n-1})`, `R(x,y) = (6-x, 8-y)`, `v = (7,-7)`, Life; plus
     formal HighLife separation `kickback_highLife_breaks`).
  2. `BlockPullTrans` — Dual-rule (Life AND HighLife!) knight-slope translation
     block-puller (`T¹²(Z_n) = S_{(1,2)}(Z_{n-1})`, `v = (3,3)`).
  3. `BlinkerGlideRefl` — Orientation-reversing diagonal glide-reflection
     oscillator chain (`T¹⁶(W_n) = R(W_{n-1})`, `R(x,y) = (y, x+2)`, `v = (4,4)`,
     Life; plus formal HighLife separation `blinkerGlide_highLife_breaks`).
-/

/-! ### 1. Dihedral & Affine Isometry Group `D₄ ⋉ ℤ²` -/

def frameId : Frame := ⟨false, false, false⟩

/-- Group composition of two `D₄` coordinate frames: `(frameComp f g).place p = f.place (g.place p)`. -/
def frameComp (f g : Frame) : Frame :=
  if g.swap then
    ⟨!f.swap, f.negY != g.negX, f.negX != g.negY⟩
  else
    ⟨f.swap, f.negX != g.negX, f.negY != g.negY⟩

@[simp] theorem frameId_place (p : Point) : frameId.place p = p := rfl
@[simp] theorem frameId_read (p : Point) : frameId.read p = p := rfl

theorem frameComp_place (f g : Frame) (p : Point) :
    (frameComp f g).place p = f.place (g.place p) := by
  rcases f with ⟨fs, fx, fy⟩
  rcases g with ⟨gs, gx, gy⟩
  rcases p with ⟨x, y⟩
  cases fs <;> cases fx <;> cases fy <;> cases gs <;> cases gx <;> cases gy <;>
    simp [frameComp, Frame.place]

theorem frameComp_read (f g : Frame) (p : Point) :
    (frameComp f g).read p = g.read (f.read p) := by
  have h := frameComp_place f g (g.read (f.read p))
  rw [Frame.place_read, Frame.place_read] at h
  have hr := congrArg (frameComp f g).read h
  rw [Frame.read_place] at hr
  exact hr.symm

theorem frameComp_assoc (f g h : Frame) :
    frameComp (frameComp f g) h = frameComp f (frameComp g h) := by
  rcases f with ⟨fs, fx, fy⟩
  rcases g with ⟨gs, gx, gy⟩
  rcases h with ⟨hs, hx, hy⟩
  cases fs <;> cases fx <;> cases fy <;> cases gs <;> cases gx <;> cases gy <;>
    cases hs <;> cases hx <;> cases hy <;> rfl

theorem frameId_comp (f : Frame) : frameComp frameId f = f := by
  rcases f with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;> rfl

theorem frameComp_id (f : Frame) : frameComp f frameId = f := by
  rcases f with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;> rfl

theorem frame_read_within (f : Frame) (rad : Nat) (p q : Point) :
    within rad (f.read p) (f.read q) ↔ within rad p q := by
  rcases f with ⟨s, a, b⟩
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  cases s <;> cases a <;> cases b <;> simp [Frame.read] <;> omega

/-- An affine isometry `p ↦ offset + lin.place p` in `D₄ ⋉ ℤ²`. -/
structure AffineIso where
  lin : Frame
  offset : Point
  deriving DecidableEq

namespace AffineIso

def id : AffineIso := ⟨frameId, (0, 0)⟩

def apply (I : AffineIso) (p : Point) : Point :=
  add I.offset (I.lin.place p)

def read (I : AffineIso) (q : Point) : Point :=
  I.lin.read (sub q I.offset)

def comp (I J : AffineIso) : AffineIso :=
  ⟨frameComp I.lin J.lin, I.apply J.offset⟩

def iter (I : AffineIso) : Nat → AffineIso
  | 0 => AffineIso.id
  | k + 1 => I.comp (I.iter k)

/-- Exact `O(log k)` binary exponentiation of any affine isometry in `D₄ ⋉ ℤ²`. -/
def iterFast (I : AffineIso) : Nat → AffineIso
  | 0 => AffineIso.id
  | k + 1 =>
    let half := I.iterFast ((k + 1) / 2)
    let sq := half.comp half
    if (k + 1) % 2 = 0 then sq else I.comp sq

def applyCfg (I : AffineIso) (X : Config) : Config :=
  fun q => X (I.read q)

@[simp] theorem id_apply (p : Point) : AffineIso.id.apply p = p := by
  rcases p with ⟨x, y⟩; simp [AffineIso.id, apply, add]

@[simp] theorem id_read (p : Point) : AffineIso.id.read p = p := by
  rcases p with ⟨x, y⟩; simp [AffineIso.id, read, sub]

@[simp] theorem apply_read (I : AffineIso) (q : Point) : I.apply (I.read q) = q := by
  unfold apply read
  rw [Frame.place_read]
  rcases q with ⟨x, y⟩; rcases I.offset with ⟨ox, oy⟩
  apply Prod.ext <;> simp [add, sub] <;> omega

@[simp] theorem read_apply (I : AffineIso) (p : Point) : I.read (I.apply p) = p := by
  unfold apply read
  have hsub : sub (add I.offset (I.lin.place p)) I.offset = I.lin.place p := by
    apply Prod.ext <;> simp [add, sub] <;> omega
  rw [hsub, Frame.read_place]

theorem comp_apply (I J : AffineIso) (p : Point) : (I.comp J).apply p = I.apply (J.apply p) := by
  unfold comp apply
  rw [frameComp_place, Frame.place_add]
  apply Prod.ext <;> simp [add] <;> omega

theorem comp_read (I J : AffineIso) (q : Point) : (I.comp J).read q = J.read (I.read q) := by
  have h := comp_apply I J (J.read (I.read q))
  rw [apply_read, apply_read] at h
  have hr := congrArg (I.comp J).read h
  rw [read_apply] at hr
  exact hr.symm

theorem comp_assoc (I J K : AffineIso) : (I.comp J).comp K = I.comp (J.comp K) := by
  cases I with | mk fi oi =>
  cases J with | mk fj oj =>
  cases K with | mk fk ok =>
  simp only [comp, frameComp_assoc]
  congr 1
  exact comp_apply ⟨fi, oi⟩ ⟨fj, oj⟩ ok

theorem id_comp (I : AffineIso) : AffineIso.id.comp I = I := by
  cases I with | mk f o =>
  simp [comp, AffineIso.id, frameId_comp, apply, add]

theorem comp_id (I : AffineIso) : I.comp AffineIso.id = I := by
  cases I with | mk f o =>
  have hz : f.place (0, 0) = (0, 0) := by
    rcases f with ⟨s, x, y⟩; cases s <;> cases x <;> cases y <;> rfl
  simp [comp, AffineIso.id, frameComp_id, apply, hz, add]

theorem iter_add (I : AffineIso) (a b : Nat) : I.iter (a + b) = (I.iter a).comp (I.iter b) := by
  induction a with
  | zero => simp [iter, id_comp]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, iter, ih, iter, comp_assoc]

theorem iterFast_eq (I : AffineIso) (k : Nat) : I.iterFast k = I.iter k := by
  refine Nat.strongRecOn k ?_
  intro n ih
  cases n with
  | zero => unfold iterFast; rfl
  | succ m =>
    unfold iterFast
    have hlt : (m + 1) / 2 < m + 1 := by omega
    rw [ih _ hlt]
    dsimp only
    rw [← iter_add]
    split
    · rename_i heven
      rw [show (m + 1) / 2 + (m + 1) / 2 = m + 1 by omega]
    · rename_i hodd
      rw [show (m + 1) / 2 + (m + 1) / 2 = m by omega]
      rfl

theorem id_applyCfg (X : Config) : AffineIso.id.applyCfg X = X := by
  funext p; simp [applyCfg]

theorem comp_applyCfg (I J : AffineIso) (X : Config) :
    (I.comp J).applyCfg X = I.applyCfg (J.applyCfg X) := by
  funext q; simp [applyCfg, comp_read]

theorem iter_succ_applyCfg (I : AffineIso) (k : Nat) (X : Config) :
    (I.iter (k + 1)).applyCfg X = I.applyCfg ((I.iter k).applyCfg X) := by
  rw [iter, comp_applyCfg]

theorem applyCfg_merge (I : AffineIso) (X Y : Config) :
    I.applyCfg (merge X Y) = merge (I.applyCfg X) (I.applyCfg Y) := rfl

theorem applyCfg_layer {α : Type} (I : AffineIso) (xs : List α) (F : α → Config) :
    I.applyCfg (PlanarIndex.layer xs F) = PlanarIndex.layer xs (fun i => I.applyCfg (F i)) := rfl

theorem applyCfg_finitePattern (I : AffineIso) (cells : List Point) :
    I.applyCfg (finitePattern cells) = finitePattern (cells.map I.apply) := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp only [applyCfg, finitePattern, List.contains_iff_mem, List.mem_map]
  constructor
  · intro h; exact ⟨I.read q, h, I.apply_read q⟩
  · rintro ⟨p, hp, rfl⟩; rw [I.read_apply]; exact hp

/-- Any affine isometry in `D₄ ⋉ ℤ²` commutes with multi-step CA evolution under ANY isotropic rule. -/
theorem applyCfg_evolve (I : AffineIso) (r : Rule) (t : Nat) (X : Config) :
    evolve r t (I.applyCfg X) = I.applyCfg (evolve r t X) := by
  have hfac : I.applyCfg X = shift I.offset (X ∘ I.lin.read) := rfl
  have hfac2 : I.applyCfg (evolve r t X) = shift I.offset ((evolve r t X) ∘ I.lin.read) := rfl
  rw [hfac, hfac2, evolve_shift, evolve_reindex r I.lin.read (frameRead_add I.lin) (frameRead_moore I.lin)]

theorem read_within (I : AffineIso) (rad : Nat) (p q : Point) :
    within rad (I.read p) (I.read q) ↔ within rad p q := by
  unfold read
  rw [frame_read_within]
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩; rcases I.offset with ⟨ox, oy⟩
  simp only [sub]; omega

theorem applyCfg_apart (I : AffineIso) {X Y : Config} (h : Apart X Y) :
    Apart (I.applyCfg X) (I.applyCfg Y) := by
  intro p q hp hq near
  exact h (I.read p) (I.read q) hp hq ((I.read_within 2 p q).mpr near)

end AffineIso

/-! ### 2. Universal Affine-Isometry Recursive Interaction Theorem -/

/-- A certified recursive interaction chain under any affine isometry `iso ∈ D₄ ⋉ ℤ²`. -/
structure AffineRecChain (r : Rule) where
  quiet : r false 0 = false
  period : Nat
  pos : 0 < period
  iso : AffineIso
  target : Config
  carrier : Config
  vel : Point
  carrier_step : evolve r period carrier = shift vel carrier
  base_step : evolve r period (merge target carrier) = iso.applyCfg target
  sep_head_tail : ∀ j, 1 ≤ j → ∀ t < period,
    Apart (evolve r t (merge target carrier))
      (evolve r t ((iso.iter j).applyCfg (shift (-(j : Int) * vel.1, -(j : Int) * vel.2) carrier)))
  sep_tail_tail : ∀ i j, 1 ≤ i → i < j → ∀ t < period,
    Apart (evolve r t ((iso.iter i).applyCfg (shift (-(i : Int) * vel.1, -(i : Int) * vel.2) carrier)))
      (evolve r t ((iso.iter j).applyCfg (shift (-(j : Int) * vel.1, -(j : Int) * vel.2) carrier)))

namespace AffineRecChain

/-- The `j`-th queued incoming carrier `G_j := R^j(S_{-j·vel}(B₀))`. -/
def queued {r : Rule} (C : AffineRecChain r) (j : Nat) : Config :=
  (C.iso.iter j).applyCfg (shift (-(j : Int) * C.vel.1, -(j : Int) * C.vel.2) C.carrier)

/-- The `n`-stage recursive interaction chain `X_n := A ∪ ⋃_{j=0}^{n-1} G_j`. -/
def chain {r : Rule} (C : AffineRecChain r) (n : Nat) : Config :=
  merge C.target (PlanarIndex.layer (List.range n) C.queued)

theorem queued_zero {r : Rule} (C : AffineRecChain r) : C.queued 0 = C.carrier := by
  unfold queued
  rw [AffineIso.iter, AffineIso.id_applyCfg]
  funext p; simp [shift, sub]

/-- Universal queued-carrier shift identity: `T^P(G_{j+1}) = R(G_j)` for EVERY `j : Nat`
    and EVERY affine isometry `R ∈ D₄ ⋉ ℤ²`. -/
theorem queued_step {r : Rule} (C : AffineRecChain r) (j : Nat) :
    evolve r C.period (C.queued (j + 1)) = C.iso.applyCfg (C.queued j) := by
  unfold queued
  rw [AffineIso.applyCfg_evolve, evolve_shift, C.carrier_step, ← shift_add, AffineIso.iter_succ_applyCfg]
  have hd : add (-((j + 1 : Nat) : Int) * C.vel.1, -((j + 1 : Nat) : Int) * C.vel.2) C.vel =
      (-(j : Int) * C.vel.1, -(j : Int) * C.vel.2) := by
    apply Prod.ext <;> simp [add, Int.natCast_succ, Int.neg_add, Int.add_mul, Int.one_mul] <;> omega
  rw [hd]

theorem chain_zero {r : Rule} (C : AffineRecChain r) : C.chain 0 = C.target := by
  funext p; simp [chain, merge, PlanarIndex.layer]

private theorem range_succ_eq (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc List.range (k + 1 + 1)
        = List.range (k + 1) ++ [k + 1] := @List.range_succ (k + 1)
      _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ih]
      _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := rfl
      _ = 0 :: (List.range k ++ [k]).map (· + 1) := by simp
      _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [← @List.range_succ k]

private theorem nodup_map_succ : ∀ xs : List Nat, xs.Nodup → (xs.map (· + 1)).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    obtain ⟨hfresh, hnd⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_succ xs hnd⟩
    intro hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, heq⟩
    have : y = x := by omega
    subst this
    exact hfresh hy

private theorem list_any_congr_nat (xs : List Nat) (f g : Nat → Bool)
    (h : ∀ x ∈ xs, f x = g x) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.any_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem chain_succ_split {r : Rule} (C : AffineRecChain r) (n : Nat) :
    C.chain (n + 1) =
      merge (merge C.target C.carrier) (PlanarIndex.layer ((List.range n).map (· + 1)) C.queued) := by
  funext p
  simp only [chain, range_succ_eq, merge, PlanarIndex.layer, List.any_cons, C.queued_zero, Bool.or_assoc]

/-- Exact sub-period evolution of `X_{n+1}` for all `0 ≤ t ≤ P`:
    the active collision `A ∪ B₀` and all remaining queued carriers `G₁, …, G_n` evolve independently. -/
theorem chain_step_subperiod {r : Rule} (C : AffineRecChain r) (n t : Nat) (ht : t ≤ C.period) :
    evolve r t (C.chain (n + 1)) =
      merge (evolve r t (merge C.target C.carrier))
        (PlanarIndex.layer ((List.range n).map (· + 1)) (fun j => evolve r t (C.queued j))) := by
  rw [chain_succ_split]
  have htail : ∀ s ≤ t, evolve r s (PlanarIndex.layer ((List.range n).map (· + 1)) C.queued) =
      PlanarIndex.layer ((List.range n).map (· + 1)) (fun j => evolve r s (C.queued j)) := by
    intro s hs
    apply PlanarIndex.layer_evolve r C.quiet _ (nodup_map_succ _ List.nodup_range) C.queued s
    intro k hk i hi j hj hne
    have hi1 : 1 ≤ i := by
      simp only [List.mem_map, List.mem_range] at hi; rcases hi with ⟨a, _, rfl⟩; omega
    have hj1 : 1 ≤ j := by
      simp only [List.mem_map, List.mem_range] at hj; rcases hj with ⟨b, _, rfl⟩; omega
    by_cases hlt : i < j
    · exact C.sep_tail_tail i j hi1 hlt k (by omega)
    · exact (C.sep_tail_tail j i hj1 (by omega) k (by omega)).flip
  rw [merge_evolve r C.quiet, htail t (Nat.le_refl t)]
  intro s hs
  rw [htail s (by omega)]
  intro p q hp hq
  obtain ⟨j, hj, hqj⟩ := (PlanarIndex.layer_iff ..).mp hq
  have hj1 : 1 ≤ j := by
    simp only [List.mem_map, List.mem_range] at hj; rcases hj with ⟨b, _, rfl⟩; omega
  exact C.sep_head_tail j hj1 s (by omega) p q hp hqj

/-- **Universal One-Period Recurrence Theorem**: `T^P(X_{n+1}) = R(X_n)` for EVERY `n : Nat`. -/
theorem chain_step_period {r : Rule} (C : AffineRecChain r) (n : Nat) :
    evolve r C.period (C.chain (n + 1)) = C.iso.applyCfg (C.chain n) := by
  rw [chain_step_subperiod C n C.period (Nat.le_refl _), C.base_step]
  funext p
  simp only [AffineIso.applyCfg, chain, merge, PlanarIndex.layer, List.any_map]
  congr 1
  apply list_any_congr_nat
  intro k _
  have h := congrFun (C.queued_step k) p
  simpa [AffineIso.applyCfg] using h

/-- **Arbitrary `k`-Period Jump Theorem**: `T^{k·P}(X_n) = R^k(X_{n-k})` for all `k ≤ n`. -/
theorem chain_iter_period {r : Rule} (C : AffineRecChain r) :
    ∀ k n : Nat, k ≤ n →
      evolve r (k * C.period) (C.chain n) = (C.iso.iter k).applyCfg (C.chain (n - k))
  | 0, n, _ => by simp [evolve, AffineIso.iter, AffineIso.id_applyCfg]
  | k + 1, n, hle => by
    have hsplit : (k + 1) * C.period = C.period + k * C.period := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hn : n = (n - 1) + 1 := by omega
    have hsub : n - 1 - k = n - (k + 1) := by omega
    calc evolve r ((k + 1) * C.period) (C.chain n)
        = evolve r (C.period + k * C.period) (C.chain ((n - 1) + 1)) := by rw [hsplit, ← hn]
      _ = evolve r (k * C.period) (evolve r C.period (C.chain ((n - 1) + 1))) := evolve_add ..
      _ = evolve r (k * C.period) (C.iso.applyCfg (C.chain (n - 1))) := by rw [C.chain_step_period]
      _ = C.iso.applyCfg (evolve r (k * C.period) (C.chain (n - 1))) := AffineIso.applyCfg_evolve ..
      _ = C.iso.applyCfg ((C.iso.iter k).applyCfg (C.chain (n - 1 - k))) := by
            rw [C.chain_iter_period k (n - 1) (by omega)]
      _ = (C.iso.iter (k + 1)).applyCfg (C.chain (n - (k + 1))) := by
            rw [← AffineIso.iter_succ_applyCfg, hsub]

/-- **Complete Collapse Theorem**: after `n` collisions, `T^{n·P}(X_n) = R^n(A)`. -/
theorem chain_complete {r : Rule} (C : AffineRecChain r) (n : Nat) :
    evolve r (n * C.period) (C.chain n) = (C.iso.iter n).applyCfg C.target := by
  have h := C.chain_iter_period n n (Nat.le_refl n)
  simpa [C.chain_zero] using h

/-- Exact evolution after all `n` collisions (`t ≥ n·P`). -/
theorem chain_eval_past {r : Rule} (C : AffineRecChain r) (n t : Nat) (hge : n * C.period ≤ t) :
    evolve r t (C.chain n) = (C.iso.iter n).applyCfg (evolve r (t - n * C.period) C.target) := by
  have hsp : t = n * C.period + (t - n * C.period) := by omega
  calc evolve r t (C.chain n)
      = evolve r (n * C.period + (t - n * C.period)) (C.chain n) := by rw [← hsp]
    _ = evolve r (t - n * C.period) (evolve r (n * C.period) (C.chain n)) := evolve_add ..
    _ = evolve r (t - n * C.period) ((C.iso.iter n).applyCfg C.target) := by rw [C.chain_complete]
    _ = (C.iso.iter n).applyCfg (evolve r (t - n * C.period) C.target) := AffineIso.applyCfg_evolve ..

/-- Exact evolution during the `q`-th collision (`q = t / P < n`, `s = t % P`). -/
theorem chain_eval_during {r : Rule} (C : AffineRecChain r) (n t : Nat) (hlt : t / C.period < n) :
    evolve r t (C.chain n) =
      (C.iso.iter (t / C.period)).applyCfg
        (merge (evolve r (t % C.period) (merge C.target C.carrier))
          (PlanarIndex.layer ((List.range (n - t / C.period - 1)).map (· + 1))
            (fun j => evolve r (t % C.period) (C.queued j)))) := by
  let q := t / C.period
  let s := t % C.period
  have hsp : t = q * C.period + s := by
    have := Nat.div_add_mod t C.period
    rw [Nat.mul_comm] at this; exact this.symm
  have hsub : n - q = (n - q - 1) + 1 := by omega
  calc evolve r t (C.chain n)
      = evolve r (q * C.period + s) (C.chain n) := by rw [← hsp]
    _ = evolve r s (evolve r (q * C.period) (C.chain n)) := evolve_add ..
    _ = evolve r s ((C.iso.iter q).applyCfg (C.chain (n - q))) := by
          rw [C.chain_iter_period q n (by omega)]
    _ = (C.iso.iter q).applyCfg (evolve r s (C.chain (n - q))) := AffineIso.applyCfg_evolve ..
    _ = (C.iso.iter q).applyCfg (evolve r s (C.chain ((n - q - 1) + 1))) :=
          congrArg (fun m => (C.iso.iter q).applyCfg (evolve r s (C.chain m))) hsub
    _ = _ := by
          rw [C.chain_step_subperiod (n - q - 1) s (Nat.le_of_lt (Nat.mod_lt t C.pos))]

/-- Universal `O(1)` / `O(log n)` direct spacetime point query evaluator for ANY `AffineRecChain`
    equipped with local evaluators and an `O(1)` spatial candidate inverter `candJ`. -/
def fastQuery {r : Rule} (C : AffineRecChain r)
    (evalTarget evalHead evalCarrier : Nat → Point → Bool)
    (candJ : Nat → Point → Option Nat)
    (n t : Nat) (p : Point) : Bool :=
  let q := t / C.period
  let s := t % C.period
  if n ≤ q then
    evalTarget (t - n * C.period) ((C.iso.iterFast n).read p)
  else
    let p' := (C.iso.iterFast q).read p
    evalHead s p' ||
      match candJ s p' with
      | none => false
      | some j =>
        decide (1 ≤ j ∧ j < n - q) &&
          evalCarrier s (add ((C.iso.iterFast j).read p') ((j : Int) * C.vel.1, (j : Int) * C.vel.2))

/-- **Universal Exactness of Direct Spacetime Query**: for EVERY `n`, EVERY `t`, and EVERY `p`,
    `fastQuery` returns the EXACT whole-plane CA state `evolve r t (C.chain n) p`. -/
theorem fastQuery_exact {r : Rule} (C : AffineRecChain r)
    (evalTarget evalHead evalCarrier : Nat → Point → Bool)
    (candJ : Nat → Point → Option Nat)
    (hT : ∀ k pt, evalTarget k pt = evolve r k C.target pt)
    (hH : ∀ s < C.period, ∀ pt, evalHead s pt = evolve r s (merge C.target C.carrier) pt)
    (hC : ∀ s < C.period, ∀ pt, evalCarrier s pt = evolve r s C.carrier pt)
    (hInv : ∀ s < C.period, ∀ j ≥ 1, ∀ pt, evolve r s (C.queued j) pt = true → candJ s pt = some j)
    (n t : Nat) (p : Point) :
    C.fastQuery evalTarget evalHead evalCarrier candJ n t p = evolve r t (C.chain n) p := by
  unfold fastQuery
  dsimp only
  have hmod : t % C.period < C.period := Nat.mod_lt t C.pos
  split
  · rename_i hge
    have hmul : n * C.period ≤ t := by
      have h1 := Nat.mul_le_mul_right C.period hge
      have h2 := Nat.div_add_mod t C.period
      rw [Nat.mul_comm] at h2
      omega
    rw [C.chain_eval_past n t hmul, AffineIso.iterFast_eq, hT]
    rfl
  · rename_i hlt_not
    have hlt : t / C.period < n := by omega
    rw [C.chain_eval_during n t hlt, AffineIso.iterFast_eq]
    simp only [AffineIso.applyCfg, merge]
    rw [hH _ hmod]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [PlanarIndex.layer_iff]
    constructor
    · intro h
      cases hc : candJ (t % C.period) ((C.iso.iter (t / C.period)).read p) with
      | none => rw [hc] at h; contradiction
      | some j =>
        rw [hc] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨hj1, hjlt⟩, hlive⟩
        refine ⟨j, ?_, ?_⟩
        · simp only [List.mem_map, List.mem_range]
          exact ⟨j - 1, by omega, by omega⟩
        · unfold queued
          rw [AffineIso.applyCfg_evolve, evolve_shift]
          rw [AffineIso.iterFast_eq, hC _ hmod] at hlive
          have hsub : sub ((C.iso.iter j).read ((C.iso.iter (t / C.period)).read p)) (-(j : Int) * C.vel.1, -(j : Int) * C.vel.2) =
              add ((C.iso.iter j).read ((C.iso.iter (t / C.period)).read p)) ((j : Int) * C.vel.1, (j : Int) * C.vel.2) := by
            apply Prod.ext <;> simp [add, sub, Int.neg_mul] <;> omega
          simpa [AffineIso.applyCfg, shift, hsub] using hlive
    · rintro ⟨j, hjmem, hlive⟩
      simp only [List.mem_map, List.mem_range] at hjmem
      rcases hjmem with ⟨a, ha, rfl⟩
      have hj1 : 1 ≤ a + 1 := by omega
      have hcand := hInv (t % C.period) hmod (a + 1) hj1 ((C.iso.iter (t / C.period)).read p) hlive
      rw [hcand]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hj1, by omega⟩, ?_⟩
      unfold queued at hlive
      rw [AffineIso.applyCfg_evolve, evolve_shift] at hlive
      rw [AffineIso.iterFast_eq, hC _ hmod]
      have hsub : sub ((C.iso.iter (a + 1)).read ((C.iso.iter (t / C.period)).read p)) (-((a + 1 : Nat) : Int) * C.vel.1, -((a + 1 : Nat) : Int) * C.vel.2) =
          add ((C.iso.iter (a + 1)).read ((C.iso.iter (t / C.period)).read p)) (((a + 1 : Nat) : Int) * C.vel.1, ((a + 1 : Nat) : Int) * C.vel.2) := by
        apply Prod.ext <;> simp [add, sub, Int.neg_mul] <;> omega
      simp only [AffineIso.applyCfg, shift] at hlive
      rwa [hsub] at hlive

end AffineRecChain

/-! ### Shared Sparse-Table Evaluator Helper for `O(1)` Frame Queries -/

private theorem nat_even_or_odd (n : Nat) : (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
  by_cases h : n % 2 = 0
  · exact Or.inl ⟨n / 2, by omega⟩
  · exact Or.inr ⟨n / 2, by omega⟩

private def traceFrames (r : Rule) : Nat → PlanarResidual.Mask → List PlanarResidual.Mask
  | 0, _ => []
  | k + 1, m => m :: traceFrames r k (stepSparse r m)

private theorem traceFrames_length (r : Rule) (k : Nat) (m : PlanarResidual.Mask) :
    (traceFrames r k m).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [traceFrames, ih]

private theorem traceFrames_getElem (r : Rule) (q : r false 0 = false)
    (k : Nat) (m : PlanarResidual.Mask) (s : Nat) (hs : s < k) :
    maskConfig ((traceFrames r k m)[s]'(by rw [traceFrames_length]; exact hs)) =
      evolve r s (maskConfig m) := by
  induction k generalizing m s with
  | zero => omega
  | succ k ih =>
    cases s with
    | zero => rfl
    | succ s =>
      simp only [traceFrames, List.getElem_cons_succ]
      rw [ih (stepSparse r m) s (by omega), stepSparse_exact r q]
      have h := evolve_add r 1 s (maskConfig m)
      simpa [show 1 + s = s + 1 by omega] using h.symm

private def evalTraceFrames (frames : List PlanarResidual.Mask) (s : Nat) (p : Point) : Bool :=
  match frames[s]? with
  | none => false
  | some m => maskConfig m p

private theorem maskConfig_ofList (cells : List Point) :
    maskConfig (Std.TreeSet.ofList cells) = finitePattern cells := by
  funext p
  apply Bool.eq_iff_iff.mpr
  change p ∈ Std.TreeSet.ofList cells ↔ cells.contains p = true
  rw [Std.TreeSet.mem_ofList, List.contains_iff_mem]

private theorem evalTraceFrames_exact (r : Rule) (q : r false 0 = false) (k : Nat) (seed : List Point)
    (s : Nat) (hs : s < k) (p : Point) :
    evalTraceFrames (traceFrames r k (Std.TreeSet.ofList seed)) s p =
      evolve r s (finitePattern seed) p := by
  unfold evalTraceFrames
  have hlen : s < (traceFrames r k (Std.TreeSet.ofList seed)).length := by
    rw [traceFrames_length]; exact hs
  rw [List.getElem?_eq_getElem hlen]
  dsimp only
  have heq := congrFun (traceFrames_getElem r q k (Std.TreeSet.ofList seed) s hs) p
  rw [maskConfig_ofList] at heq
  exact heq

private theorem glider4_flight (r : Rule) (X : Config) (vx vy : Int)
    (cycle : evolve r 4 X = shift (vx, vy) X) (t : Nat) :
    evolve r t X = shift (((t / 4 : Nat) : Int) * vx, ((t / 4 : Nat) : Int) * vy) (evolve r (t % 4) X) := by
  have loop (k : Nat) : evolve r (4 * k) X = shift ((k : Int) * vx, (k : Int) * vy) X := by
    induction k with
    | zero => funext p; simp [evolve, shift, sub]
    | succ k ih =>
      rw [Nat.mul_succ, evolve_add, ih, evolve_shift, cycle, ← shift_add]
      have hd : add ((k : Int) * vx, (k : Int) * vy) (vx, vy) =
          (((k + 1 : Nat) : Int) * vx, ((k + 1 : Nat) : Int) * vy) := by
        apply Prod.ext <;> simp [add, Int.natCast_succ, Int.add_mul, Int.one_mul] <;> omega
      rw [hd]
  have h := evolve_add r (4 * (t / 4)) (t % 4) X
  rw [show 4 * (t / 4) + t % 4 = t by omega, loop, evolve_shift] at h
  exact h

private theorem period2_flight (r : Rule) (X : Config)
    (cycle : evolve r 2 X = X) (t : Nat) :
    evolve r t X = evolve r (t % 2) X := by
  have loop (k : Nat) : evolve r (2 * k) X = X := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, evolve_add, ih, cycle]
  have h := evolve_add r (2 * (t / 2)) (t % 2) X
  rw [show 2 * (t / 2) + t % 2 = t by omega, loop] at h
  exact h

/-! ### 3. Instance 1: Charter §6 Exact 180°-Rotation Kickback Ping-Pong (`T²⁸(X_n) = R(X_{n-1})`) -/

namespace KickbackRot180

/-- Target SE glider `A` from Charter §6. -/
def seedA : List Point := [(0, 2), (1, 0), (1, 2), (2, 1), (2, 2)]

/-- Incoming SW glider `B₀` from Charter §6. -/
def seedB0 : List Point := [(10, 5), (10, 6), (11, 6), (11, 7), (12, 5)]

/-- The 180° rotation `R(x, y) = (6 - x, 8 - y)` from Charter §6. -/
def iso : AffineIso := ⟨⟨false, true, true⟩, (6, 8)⟩

theorem iso_apply_eq (x y : Int) : iso.apply (x, y) = (6 - x, 8 - y) := by
  simp [iso, AffineIso.apply, Frame.place, add]; omega

theorem iso_comp_self : iso.comp iso = AffineIso.id := by
  decide

theorem iso_iter_even (k : Nat) : iso.iter (2 * k) = AffineIso.id := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, AffineIso.iter_add, ih, AffineIso.comp_id]
    decide

theorem iso_iter_odd (k : Nat) : iso.iter (2 * k + 1) = iso := by
  rw [show 2 * k + 1 = 1 + 2 * k by omega, AffineIso.iter_add, iso_iter_even, AffineIso.comp_id]
  simp [AffineIso.iter, AffineIso.comp_id]

private def abBox : PlanarRaster := ⟨(-2, -2), 17, 18⟩
private def bBox  : PlanarRaster := ⟨(7, 3), 8, 8⟩
private def aBox  : PlanarRaster := ⟨(-2, -2), 8, 8⟩

set_option maxHeartbeats 4000000 in
theorem base_collision :
    evolve life 28 (merge (finitePattern seedA) (finitePattern seedB0)) =
      iso.applyCfg (finitePattern seedA) := by
  rw [merge_lists, AffineIso.applyCfg_finitePattern]
  change evolve (rasterRule false) 28 (finitePattern (seedA ++ seedB0)) = finitePattern (seedA.map iso.apply)
  apply checksEvolution_sound (box := abBox)
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem ab_sweep (t : Nat) (ht : t ≤ 27) (p : Point)
    (hit : evolve life t (merge (finitePattern seedA) (finitePattern seedB0)) p = true) :
    0 ≤ p.1 ∧ p.1 ≤ 12 ∧ 0 ≤ p.2 ∧ p.2 ≤ 13 := by
  rw [merge_lists] at hit
  have h : abBox.checksContained false 27 (seedA ++ seedB0) (inBox 0 12 0 13) = true := by
    decide +kernel
  exact of_decide_eq_true (checksContained_sound h t ht p hit)

theorem b0_cycle4 :
    evolve life 4 (finitePattern seedB0) = shift (-1, 1) (finitePattern seedB0) := by
  rw [← translate_finitePattern]
  change evolve (rasterRule false) 4 (finitePattern seedB0) = _
  apply checksEvolution_sound (box := bBox)
  decide +kernel

theorem b0_cycle28 :
    evolve life 28 (finitePattern seedB0) = shift (-7, 7) (finitePattern seedB0) := by
  have h := glider4_flight life (finitePattern seedB0) (-1) 1 b0_cycle4 28
  simpa [evolve] using h

theorem b0_sweep4 (s : Nat) (hs : s ≤ 3) (p : Point)
    (hit : evolve life s (finitePattern seedB0) p = true) :
    9 ≤ p.1 ∧ p.1 ≤ 12 ∧ 5 ≤ p.2 ∧ p.2 ≤ 8 := by
  have h : bBox.checksContained false 3 seedB0 (inBox 9 12 5 8) = true := by
    decide +kernel
  exact of_decide_eq_true (checksContained_sound h s hs p hit)

theorem b0_sweep28 (t : Nat) (ht : t < 28) (p : Point)
    (hit : evolve life t (finitePattern seedB0) p = true) :
    3 ≤ p.1 ∧ p.1 ≤ 12 := by
  rw [glider4_flight life _ (-1) 1 b0_cycle4 t, shift] at hit
  have hs := b0_sweep4 (t % 4) (by omega) _ hit
  simp only [sub] at hs
  omega

theorem a_cycle4 :
    evolve life 4 (finitePattern seedA) = shift (1, 1) (finitePattern seedA) := by
  rw [← translate_finitePattern]
  change evolve (rasterRule false) 4 (finitePattern seedA) = _
  apply checksEvolution_sound (box := aBox)
  decide +kernel

private theorem queued_x_even (k t : Nat) (ht : t < 28) (p : Point)
    (hit : evolve life t ((iso.iter (2 * k)).applyCfg
      (shift (-((2 * k : Nat) : Int) * (-7), -((2 * k : Nat) : Int) * 7) (finitePattern seedB0))) p = true) :
    14 * (k : Int) + 3 ≤ p.1 ∧ p.1 ≤ 14 * (k : Int) + 12 := by
  rw [iso_iter_even, AffineIso.id_applyCfg, evolve_shift, shift] at hit
  have hb := b0_sweep28 t ht _ hit
  simp only [sub] at hb
  omega

private theorem queued_x_odd (k t : Nat) (ht : t < 28) (p : Point)
    (hit : evolve life t ((iso.iter (2 * k + 1)).applyCfg
      (shift (-((2 * k + 1 : Nat) : Int) * (-7), -((2 * k + 1 : Nat) : Int) * 7) (finitePattern seedB0))) p = true) :
    -14 * (k : Int) - 13 ≤ p.1 ∧ p.1 ≤ -14 * (k : Int) - 4 := by
  rw [iso_iter_odd, AffineIso.applyCfg_evolve, evolve_shift] at hit
  have hb := b0_sweep28 t ht _ hit
  simp only [AffineIso.applyCfg, AffineIso.read, iso, Frame.read, shift, sub,
    Bool.false_eq_true, ite_false, ite_true] at hb
  omega

/-- Certified Charter §6 `AffineRecChain` instance. -/
def recChain : AffineRecChain life where
  quiet := rfl
  period := 28
  pos := by decide
  iso := iso
  target := finitePattern seedA
  carrier := finitePattern seedB0
  vel := (-7, 7)
  carrier_step := b0_cycle28
  base_step := base_collision
  sep_head_tail := by
    intro j hj t ht p q hp hq near
    have hab := ab_sweep t (by omega) p hp
    rcases nat_even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : 1 ≤ k := by omega
      have hqe := queued_x_even k t ht q hq
      omega
    · have hqo := queued_x_odd k t ht q hq
      omega
  sep_tail_tail := by
    intro i j hi hlt t ht p q hp hq near
    rcases nat_even_or_odd i with ⟨k1, rfl⟩ | ⟨k1, rfl⟩ <;>
    rcases nat_even_or_odd j with ⟨k2, rfl⟩ | ⟨k2, rfl⟩
    · have h1 := queued_x_even k1 t ht p hp
      have h2 := queued_x_even k2 t ht q hq
      omega
    · have h1 := queued_x_even k1 t ht p hp
      have h2 := queued_x_odd k2 t ht q hq
      omega
    · have h1 := queued_x_odd k1 t ht p hp
      have h2 := queued_x_even k2 t ht q hq
      omega
    · have h1 := queued_x_odd k1 t ht p hp
      have h2 := queued_x_odd k2 t ht q hq
      omega

/-- Charter §6 exact kickback chain `X_n`. -/
def X (n : Nat) : Config := recChain.chain n

/-- **Charter §6 Main Recurrence Theorem**: `∀ n ≥ 1, T²⁸(X_n) = R(X_{n-1})`. -/
theorem kickback_recurrence (n : Nat) (hn : 1 ≤ n) :
    evolve life 28 (X n) = iso.applyCfg (X (n - 1)) := by
  have h := recChain.chain_step_period (n - 1)
  rwa [show n - 1 + 1 = n by omega] at h

/-- **Charter §6 Complete Ping-Pong Theorem**: `∀ n, T^{28n}(X_n) = R^n(A)`. -/
theorem kickback_complete (n : Nat) :
    evolve life (28 * n) (X n) = (iso.iter n).applyCfg (finitePattern seedA) := by
  rw [Nat.mul_comm]
  exact recChain.chain_complete n

/-! #### `O(1)` Direct Spacetime Point Query Evaluator -/

private def framesA4 : List PlanarResidual.Mask := traceFrames life 4  (Std.TreeSet.ofList seedA)
private def framesB4 : List PlanarResidual.Mask := traceFrames life 4  (Std.TreeSet.ofList seedB0)
private def framesAB : List PlanarResidual.Mask := traceFrames life 28 (Std.TreeSet.ofList (seedA ++ seedB0))

def evalTarget (t : Nat) (p : Point) : Bool :=
  evalTraceFrames framesA4 (t % 4) (sub p (((t / 4 : Nat) : Int), ((t / 4 : Nat) : Int)))

def evalCarrier (s : Nat) (p : Point) : Bool :=
  evalTraceFrames framesB4 (s % 4) (sub p (-((s / 4 : Nat) : Int), ((s / 4 : Nat) : Int)))

def evalHead (s : Nat) (p : Point) : Bool :=
  evalTraceFrames framesAB s p

/-- `O(1)` single-division spatial index inverter for `KickbackRot180`. -/
def candJ (_s : Nat) (p : Point) : Option Nat :=
  if 17 ≤ p.1 then some (2 * ((p.1 - 3) / 14).toNat)
  else if p.1 ≤ -4 then some (2 * ((-4 - p.1) / 14).toNat + 1)
  else none

/-- Direct `O(1)` spacetime point query for `X_n` at arbitrary `(n, t, p)` (works for `n = 10⁵⁰`). -/
def query (n t : Nat) (p : Point) : Bool :=
  recChain.fastQuery evalTarget evalHead evalCarrier candJ n t p

theorem kickback_query_exact (n t : Nat) (p : Point) :
    query n t p = evolve life t (X n) p := by
  apply recChain.fastQuery_exact evalTarget evalHead evalCarrier candJ
  · intro k pt
    change evalTarget k pt = evolve life k (finitePattern seedA) pt
    unfold evalTarget framesA4
    rw [evalTraceFrames_exact life rfl 4 seedA (k % 4) (by omega),
      glider4_flight life (finitePattern seedA) 1 1 a_cycle4 k]
    simp [shift]
  · intro s hs pt
    change evalHead s pt = evolve life s (merge (finitePattern seedA) (finitePattern seedB0)) pt
    unfold evalHead framesAB
    rw [evalTraceFrames_exact life rfl 28 (seedA ++ seedB0) s hs, merge_lists]
  · intro s _ pt
    change evalCarrier s pt = evolve life s (finitePattern seedB0) pt
    unfold evalCarrier framesB4
    rw [evalTraceFrames_exact life rfl 4 seedB0 (s % 4) (by omega),
      glider4_flight life (finitePattern seedB0) (-1) 1 b0_cycle4 s]
    simp [shift]
  · intro s hs j hj pt hlive
    unfold candJ
    rcases nat_even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : 1 ≤ k := by omega
      have hqe := queued_x_even k s hs pt hlive
      rw [if_pos (by omega)]
      congr 1
      have hd : (pt.1 - 3) / 14 = (k : Int) := by omega
      omega
    · have hqo := queued_x_odd k s hs pt hlive
      rw [if_neg (by omega), if_pos (by omega)]
      congr 1
      have hd : (-4 - pt.1) / 14 = (k : Int) := by omega
      omega

private def hlBox : PlanarRaster := ⟨(-2, -2), 17, 19⟩

private def hl28 : List Point :=
  [(4, 8), (4, 11), (4, 12), (5, 8), (5, 11), (5, 12), (5, 14),
   (6, 6), (6, 9), (6, 10), (6, 14), (7, 7), (7, 8), (7, 10),
   (7, 11), (7, 14), (8, 8), (8, 9), (8, 13), (9, 11), (9, 12)]

set_option maxHeartbeats 4000000 in
/-- **Rule Separation**: HighLife (`B36/S23`) breaks the kickback recurrence at `t = 28`
    because `B6` alters the collision outcome (witnessed at `(4, 6)`). -/
theorem kickback_highLife_breaks :
    evolve highLife 28 (merge (finitePattern seedA) (finitePattern seedB0)) ≠
      iso.applyCfg (finitePattern seedA) := by
  have hhl : evolve (rasterRule true) 28 (finitePattern (seedA ++ seedB0)) = finitePattern hl28 := by
    apply checksEvolution_sound (box := hlBox)
    decide +kernel
  intro heq
  rw [merge_lists, AffineIso.applyCfg_finitePattern] at heq
  have hpt := congrFun (hhl.symm.trans heq) (4, 6)
  have hne : finitePattern hl28 (4, 6) ≠ finitePattern (seedA.map iso.apply) (4, 6) := by decide
  exact hne hpt

end KickbackRot180

/-! ### 4. Instance 2: Dual-Rule (Life & HighLife) Knight-Slope Block-Puller (`T¹²(Z_n) = S_{(1,2)}(Z_{n-1})`) -/

namespace BlockPullTrans

def seedA : List Point := [(0, 0), (1, 0), (0, 1), (1, 1)]
def seedB0 : List Point := [(-2, 4), (-1, 4), (0, 4), (-2, 5), (-1, 6)]

/-- Pure knight's-move translation `S_{(1, 2)}(x, y) = (x + 1, y + 2)`. -/
def iso : AffineIso := ⟨frameId, (1, 2)⟩

theorem iso_iter_eq (k : Nat) : iso.iter k = ⟨frameId, ((k : Int), 2 * (k : Int))⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [AffineIso.iter, ih]
    simp only [iso, AffineIso.comp, frameId_comp, AffineIso.apply, frameId_place, add]
    congr 1; apply Prod.ext <;> omega

private def abBox : PlanarRaster := ⟨(-5, -2), 10, 11⟩
private def bBox  : PlanarRaster := ⟨(-5, 1), 8, 8⟩
private def aBox  : PlanarRaster := ⟨(-2, -2), 6, 6⟩

theorem a_fixed (high : Bool) :
    step (rasterRule high) (finitePattern seedA) = finitePattern seedA := by
  apply checksEvolution_sound (box := aBox) (time := 1)
  cases high <;> decide +kernel

theorem base_collision (high : Bool) :
    evolve (rasterRule high) 12 (merge (finitePattern seedA) (finitePattern seedB0)) =
      iso.applyCfg (finitePattern seedA) := by
  rw [merge_lists, AffineIso.applyCfg_finitePattern]
  apply checksEvolution_sound (box := abBox)
  cases high <;> decide +kernel

private def abYMax (t : Nat) : Int :=
  if t = 0 then 6 else if t ≤ 5 then 5 else if t ≤ 7 then 4 else 3

theorem ab_phase_bound (high : Bool) (t : Nat) (ht : t < 12) (p : Point)
    (hit : evolve (rasterRule high) t (merge (finitePattern seedA) (finitePattern seedB0)) p = true) :
    p.2 ≤ abYMax t ∧ (t = 5 → p.1 + p.2 ≤ 4) := by
  rw [merge_lists] at hit
  have h : abBox.checksPhaseContained high 11 (seedA ++ seedB0) (by decide : 0 < 12)
      (fun (ph : Fin 12) pt => decide (pt.2 ≤ abYMax ph.val ∧ (ph.val = 5 → pt.1 + pt.2 ≤ 4))) = true := by
    cases high <;> decide +kernel
  have hres := checksPhaseContained_sound h t (by omega) p hit
  have hmod : t % 12 = t := Nat.mod_eq_of_lt ht
  simpa [hmod] using of_decide_eq_true hres

theorem b0_cycle4 (high : Bool) :
    evolve (rasterRule high) 4 (finitePattern seedB0) = shift (-1, -1) (finitePattern seedB0) := by
  rw [← translate_finitePattern]
  apply checksEvolution_sound (box := bBox)
  cases high <;> decide +kernel

theorem b0_cycle12 (high : Bool) :
    evolve (rasterRule high) 12 (finitePattern seedB0) = shift (-3, -3) (finitePattern seedB0) := by
  have h := glider4_flight (rasterRule high) (finitePattern seedB0) (-1) (-1) (b0_cycle4 high) 12
  simpa [evolve] using h

theorem b0_phase_bound (high : Bool) (s : Nat) (hs : s < 4) (p : Point)
    (hit : evolve (rasterRule high) s (finitePattern seedB0) p = true) :
    1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 5 ∧ 3 ≤ p.2 ∧ p.2 ≤ 6 ∧
    (s = 0 → 4 ≤ p.2) ∧ (s = 1 → 2 ≤ p.1 + p.2) := by
  have h : bBox.checksPhaseContained high 3 seedB0 (by decide : 0 < 4)
      (fun (ph : Fin 4) pt => decide (1 ≤ pt.1 + pt.2 ∧ pt.1 + pt.2 ≤ 5 ∧ 3 ≤ pt.2 ∧ pt.2 ≤ 6 ∧
        (ph.val = 0 → 4 ≤ pt.2) ∧ (ph.val = 1 → 2 ≤ pt.1 + pt.2))) = true := by
    cases high <;> decide +kernel
  have hres := checksPhaseContained_sound h s (by omega) p hit
  have hmod : s % 4 = s := Nat.mod_eq_of_lt hs
  simpa [hmod] using of_decide_eq_true hres

private theorem queued_bounds (high : Bool) (j t : Nat) (p : Point)
    (hit : evolve (rasterRule high) t ((iso.iter j).applyCfg
      (shift (-(j : Int) * (-3), -(j : Int) * (-3)) (finitePattern seedB0))) p = true) :
    1 + 9 * (j : Int) ≤ p.1 + p.2 + 2 * ((t / 4 : Nat) : Int) ∧
    p.1 + p.2 + 2 * ((t / 4 : Nat) : Int) ≤ 5 + 9 * (j : Int) ∧
    3 + 5 * (j : Int) - ((t / 4 : Nat) : Int) ≤ p.2 ∧
    (t % 4 = 0 → 4 + 5 * (j : Int) - ((t / 4 : Nat) : Int) ≤ p.2) ∧
    (t % 4 = 1 → 2 + 9 * (j : Int) ≤ p.1 + p.2 + 2 * ((t / 4 : Nat) : Int)) := by
  rw [AffineIso.applyCfg_evolve, evolve_shift,
    glider4_flight (rasterRule high) _ (-1) (-1) (b0_cycle4 high) t, iso_iter_eq] at hit
  have hs := b0_phase_bound high (t % 4) (by omega) _ hit
  simp only [AffineIso.applyCfg, AffineIso.read, frameId_read, shift, sub] at hs
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · intro h0; have := hs.2.2.2.2.1 h0; omega
  · intro h1; have := hs.2.2.2.2.2 h1; omega

/-- Certified Dual-Rule (`high : Bool` — BOTH Life AND HighLife!) `AffineRecChain`. -/
def recChain (high : Bool) : AffineRecChain (rasterRule high) where
  quiet := quiet high
  period := 12
  pos := by decide
  iso := iso
  target := finitePattern seedA
  carrier := finitePattern seedB0
  vel := (-3, -3)
  carrier_step := b0_cycle12 high
  base_step := base_collision high
  sep_head_tail := by
    intro j hj t ht p q hp hq near
    have hab := ab_phase_bound high t ht p hp
    have hqb := queued_bounds high j t q hq
    unfold abYMax at hab
    by_cases ht5 : t = 5
    · subst ht5
      have h1 := hab.2 rfl
      have h2 := hqb.2.2.2.2 (by decide)
      omega
    · by_cases ht0 : t = 0
      · subst ht0
        have h2 := hqb.2.2.2.1 (by decide)
        omega
      · by_cases ht4 : t = 4
        · subst ht4
          have h2 := hqb.2.2.2.1 (by decide)
          omega
        · omega
  sep_tail_tail := by
    intro i j hi hlt t _ht p q hp hq near
    have h1 := queued_bounds high i t p hp
    have h2 := queued_bounds high j t q hq
    omega

/-- Dual-rule knight-slope block-puller chain `Z_n`. -/
def Z (high : Bool) (n : Nat) : Config := (recChain high).chain n

/-- **Dual-Rule Translation Recurrence**: works identically in BOTH Conway's Life (`false`)
    and HighLife (`true`): `∀ high n ≥ 1, T¹²(Z_n) = S_{(1,2)}(Z_{n-1})`. -/
theorem blockPull_recurrence (high : Bool) (n : Nat) (hn : 1 ≤ n) :
    evolve (rasterRule high) 12 (Z high n) = shift (1, 2) (Z high (n - 1)) := by
  have h := (recChain high).chain_step_period (n - 1)
  rw [show n - 1 + 1 = n by omega] at h
  exact h

/-- **Dual-Rule Complete Displacement Theorem**: `T^{12n}(Z_n) = S_{(n, 2n)}(block)`. -/
theorem blockPull_complete (high : Bool) (n : Nat) :
    evolve (rasterRule high) (12 * n) (Z high n) = shift ((n : Int), 2 * (n : Int)) (finitePattern seedA) := by
  have hc : evolve (rasterRule high) (n * 12) (Z high n) = (iso.iter n).applyCfg (finitePattern seedA) :=
    (recChain high).chain_complete n
  rw [iso_iter_eq] at hc
  simpa [Nat.mul_comm, AffineIso.applyCfg, AffineIso.read, frameId_read, shift] using hc

private def framesB4 (high : Bool) : List PlanarResidual.Mask :=
  traceFrames (rasterRule high) 4 (Std.TreeSet.ofList seedB0)
private def framesAB (high : Bool) : List PlanarResidual.Mask :=
  traceFrames (rasterRule high) 12 (Std.TreeSet.ofList (seedA ++ seedB0))

def evalTarget (_t : Nat) (p : Point) : Bool := finitePattern seedA p

def evalCarrier (high : Bool) (s : Nat) (p : Point) : Bool :=
  evalTraceFrames (framesB4 high) (s % 4) (sub p (-((s / 4 : Nat) : Int), -((s / 4 : Nat) : Int)))

def evalHead (high : Bool) (s : Nat) (p : Point) : Bool :=
  evalTraceFrames (framesAB high) s p

def candJ (s : Nat) (p : Point) : Option Nat :=
  let u := p.1 + p.2 + 2 * ((s / 4 : Nat) : Int)
  if 10 ≤ u then some ((u - 1) / 9).toNat else none

def query (high : Bool) (n t : Nat) (p : Point) : Bool :=
  (recChain high).fastQuery evalTarget (evalHead high) (evalCarrier high) candJ n t p

theorem blockPull_query_exact (high : Bool) (n t : Nat) (p : Point) :
    query high n t p = evolve (rasterRule high) t (Z high n) p := by
  apply (recChain high).fastQuery_exact evalTarget (evalHead high) (evalCarrier high) candJ
  · intro k pt
    change finitePattern seedA pt = evolve (rasterRule high) k (finitePattern seedA) pt
    rw [steady _ _ (a_fixed high) k]
  · intro s hs pt
    change evalHead high s pt = evolve (rasterRule high) s (merge (finitePattern seedA) (finitePattern seedB0)) pt
    unfold evalHead framesAB
    rw [evalTraceFrames_exact (rasterRule high) (quiet high) 12 (seedA ++ seedB0) s hs, merge_lists]
  · intro s _ pt
    change evalCarrier high s pt = evolve (rasterRule high) s (finitePattern seedB0) pt
    unfold evalCarrier framesB4
    rw [evalTraceFrames_exact (rasterRule high) (quiet high) 4 seedB0 (s % 4) (by omega),
      glider4_flight (rasterRule high) (finitePattern seedB0) (-1) (-1) (b0_cycle4 high) s]
    simp [shift]
  · intro s _hs j hj pt hlive
    unfold candJ
    have hqb := queued_bounds high j s pt hlive
    dsimp only
    rw [if_pos (by omega)]
    congr 1
    have hd : (pt.1 + pt.2 + 2 * ((s / 4 : Nat) : Int) - 1) / 9 = (j : Int) := by omega
    omega

end BlockPullTrans

/-! ### 5. Instance 3: Orientation-Reversing Diagonal Glide-Reflection Blinker Chain (`T¹⁶(W_n) = R(W_{n-1})`) -/

namespace BlinkerGlideRefl

/-- Period-2 blinker oscillator target `A`. -/
def seedA : List Point := [(0, 0), (1, 0), (2, 0)]

/-- Incoming NW glider `B₀`. -/
def seedB0 : List Point := [(3, 6), (4, 6), (5, 6), (3, 7), (4, 8)]

/-- Diagonal glide reflection `R(x, y) = (y, x + 2)` (`det R = -1`, `R²(x, y) = (x + 2, y + 2)`). -/
def iso : AffineIso := ⟨⟨true, false, false⟩, (0, 2)⟩

theorem iso_apply_eq (x y : Int) : iso.apply (x, y) = (y, x + 2) := by
  simp [iso, AffineIso.apply, Frame.place, add]; omega

theorem iso_sum_invariant (k : Nat) (p : Point) :
    ((iso.iter k).read p).1 + ((iso.iter k).read p).2 = p.1 + p.2 - 2 * (k : Int) := by
  induction k generalizing p with
  | zero => simp [AffineIso.iter]
  | succ k ih =>
    rw [AffineIso.iter, AffineIso.comp_read, ih]
    simp only [iso, AffineIso.read, Frame.read, sub, Bool.false_eq_true, ite_false, ite_true]
    omega

private def abBox : PlanarRaster := ⟨(-3, -3), 11, 14⟩
private def bBox  : PlanarRaster := ⟨(0, 3), 8, 8⟩
private def aBox  : PlanarRaster := ⟨(-2, -3), 7, 7⟩

theorem a_cycle2 :
    evolve life 2 (finitePattern seedA) = finitePattern seedA := by
  change evolve (rasterRule false) 2 (finitePattern seedA) = _
  apply checksEvolution_sound (box := aBox)
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem base_collision :
    evolve life 16 (merge (finitePattern seedA) (finitePattern seedB0)) =
      iso.applyCfg (finitePattern seedA) := by
  rw [merge_lists, AffineIso.applyCfg_finitePattern]
  change evolve (rasterRule false) 16 (finitePattern (seedA ++ seedB0)) = _
  apply checksEvolution_sound (box := abBox)
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem ab_sum_bound (t : Nat) (ht : t < 16) (p : Point)
    (hit : evolve life t (merge (finitePattern seedA) (finitePattern seedB0)) p = true) :
    p.1 + p.2 + 2 * ((t / 4 : Nat) : Int) ≤ 12 := by
  rw [merge_lists] at hit
  have h : abBox.checksPhaseContained false 15 (seedA ++ seedB0) (by decide : 0 < 16)
      (fun (ph : Fin 16) pt => decide (pt.1 + pt.2 + 2 * ((ph.val / 4 : Nat) : Int) ≤ 12)) = true := by
    decide +kernel
  have hres := checksPhaseContained_sound h t (by omega) p hit
  have hmod : t % 16 = t := Nat.mod_eq_of_lt ht
  simpa [hmod] using of_decide_eq_true hres

theorem b0_cycle4 :
    evolve life 4 (finitePattern seedB0) = shift (-1, -1) (finitePattern seedB0) := by
  rw [← translate_finitePattern]
  change evolve (rasterRule false) 4 (finitePattern seedB0) = _
  apply checksEvolution_sound (box := bBox)
  decide +kernel

theorem b0_cycle16 :
    evolve life 16 (finitePattern seedB0) = shift (-4, -4) (finitePattern seedB0) := by
  have h := glider4_flight life (finitePattern seedB0) (-1) (-1) b0_cycle4 16
  simpa [evolve] using h

theorem b0_sweep4 (s : Nat) (hs : s ≤ 3) (p : Point)
    (hit : evolve life s (finitePattern seedB0) p = true) :
    8 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 12 := by
  have h : bBox.checksContained false 3 seedB0
      (fun pt => decide (8 ≤ pt.1 + pt.2 ∧ pt.1 + pt.2 ≤ 12)) = true := by
    decide +kernel
  exact of_decide_eq_true (checksContained_sound h s hs p hit)

private theorem queued_sum_bound (j t : Nat) (p : Point)
    (hit : evolve life t ((iso.iter j).applyCfg
      (shift (-(j : Int) * (-4), -(j : Int) * (-4)) (finitePattern seedB0))) p = true) :
    8 + 10 * (j : Int) ≤ p.1 + p.2 + 2 * ((t / 4 : Nat) : Int) ∧
    p.1 + p.2 + 2 * ((t / 4 : Nat) : Int) ≤ 12 + 10 * (j : Int) := by
  rw [AffineIso.applyCfg_evolve, evolve_shift,
    glider4_flight life _ (-1) (-1) b0_cycle4 t] at hit
  have hs := b0_sweep4 (t % 4) (by omega) _ hit
  have hinv := iso_sum_invariant j p
  simp only [AffineIso.applyCfg, shift, sub] at hs
  omega

/-- Certified glide-reflection oscillator `AffineRecChain` instance. -/
def recChain : AffineRecChain life where
  quiet := rfl
  period := 16
  pos := by decide
  iso := iso
  target := finitePattern seedA
  carrier := finitePattern seedB0
  vel := (-4, -4)
  carrier_step := b0_cycle16
  base_step := base_collision
  sep_head_tail := by
    intro j hj t ht p q hp hq near
    have hab := ab_sum_bound t ht p hp
    have hqb := queued_sum_bound j t q hq
    omega
  sep_tail_tail := by
    intro i j hi hlt t _ht p q hp hq near
    have h1 := queued_sum_bound i t p hp
    have h2 := queued_sum_bound j t q hq
    omega

/-- Glide-reflection oscillator chain `W_n`. -/
def W (n : Nat) : Config := recChain.chain n

/-- **Glide-Reflection Recurrence Theorem**: `∀ n ≥ 1, T¹⁶(W_n) = R(W_{n-1})`. -/
theorem blinkerGlide_recurrence (n : Nat) (hn : 1 ≤ n) :
    evolve life 16 (W n) = iso.applyCfg (W (n - 1)) := by
  have h := recChain.chain_step_period (n - 1)
  rwa [show n - 1 + 1 = n by omega] at h

/-- **Glide-Reflection Complete Displacement Theorem**: `∀ n, T^{16n}(W_n) = R^n(blinker)`. -/
theorem blinkerGlide_complete (n : Nat) :
    evolve life (16 * n) (W n) = (iso.iter n).applyCfg (finitePattern seedA) := by
  rw [Nat.mul_comm]
  exact recChain.chain_complete n

private def framesA2 : List PlanarResidual.Mask := traceFrames life 2  (Std.TreeSet.ofList seedA)
private def framesB4 : List PlanarResidual.Mask := traceFrames life 4  (Std.TreeSet.ofList seedB0)
private def framesAB : List PlanarResidual.Mask := traceFrames life 16 (Std.TreeSet.ofList (seedA ++ seedB0))

def evalTarget (t : Nat) (p : Point) : Bool :=
  evalTraceFrames framesA2 (t % 2) p

def evalCarrier (s : Nat) (p : Point) : Bool :=
  evalTraceFrames framesB4 (s % 4) (sub p (-((s / 4 : Nat) : Int), -((s / 4 : Nat) : Int)))

def evalHead (s : Nat) (p : Point) : Bool :=
  evalTraceFrames framesAB s p

def candJ (s : Nat) (p : Point) : Option Nat :=
  let u := p.1 + p.2 + 2 * ((s / 4 : Nat) : Int)
  if 18 ≤ u then some ((u - 8) / 10).toNat else none

def query (n t : Nat) (p : Point) : Bool :=
  recChain.fastQuery evalTarget evalHead evalCarrier candJ n t p

theorem blinkerGlide_query_exact (n t : Nat) (p : Point) :
    query n t p = evolve life t (W n) p := by
  apply recChain.fastQuery_exact evalTarget evalHead evalCarrier candJ
  · intro k pt
    change evalTarget k pt = evolve life k (finitePattern seedA) pt
    unfold evalTarget framesA2
    rw [evalTraceFrames_exact life rfl 2 seedA (k % 2) (by omega),
      period2_flight life (finitePattern seedA) a_cycle2 k]
  · intro s hs pt
    change evalHead s pt = evolve life s (merge (finitePattern seedA) (finitePattern seedB0)) pt
    unfold evalHead framesAB
    rw [evalTraceFrames_exact life rfl 16 (seedA ++ seedB0) s hs, merge_lists]
  · intro s _ pt
    change evalCarrier s pt = evolve life s (finitePattern seedB0) pt
    unfold evalCarrier framesB4
    rw [evalTraceFrames_exact life rfl 4 seedB0 (s % 4) (by omega),
      glider4_flight life (finitePattern seedB0) (-1) (-1) b0_cycle4 s]
    simp [shift]
  · intro s _hs j hj pt hlive
    unfold candJ
    have hqb := queued_sum_bound j s pt hlive
    dsimp only
    rw [if_pos (by omega)]
    congr 1
    have hd : (pt.1 + pt.2 + 2 * ((s / 4 : Nat) : Int) - 8) / 10 = (j : Int) := by omega
    omega

private def hl16 : List Point :=
  [(0, 4), (1, 1), (1, 2), (1, 5), (2, 2), (2, 4), (3, 3)]

set_option maxHeartbeats 2000000 in
/-- **Rule Separation**: HighLife (`B36/S23`) breaks the blinker glide-reflection recurrence at `t = 16`. -/
theorem blinkerGlide_highLife_breaks :
    evolve highLife 16 (merge (finitePattern seedA) (finitePattern seedB0)) ≠
      iso.applyCfg (finitePattern seedA) := by
  have hhl : evolve (rasterRule true) 16 (finitePattern (seedA ++ seedB0)) = finitePattern hl16 := by
    apply checksEvolution_sound (box := abBox)
    decide +kernel
  intro heq
  rw [merge_lists, AffineIso.applyCfg_finitePattern] at heq
  have hpt := congrFun (hhl.symm.trans heq) (0, 2)
  have hne : finitePattern hl16 (0, 2) ≠ finitePattern (seedA.map iso.apply) (0, 2) := by decide
  exact hne hpt

end BlinkerGlideRefl

end CVLab.RecursiveInteraction
