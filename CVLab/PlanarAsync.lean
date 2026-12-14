import CVLab.PlanarDynamic

namespace CVLab.PlanarSchedule

open PlanarSupport PlanarRaster PlanarIndex PlanarResidual

/-! ### Recursive asynchronous divide-and-conquer scheduler for arbitrary-period worlds

Builds on `CVLab.PlanarDynamic` to deliver an end-to-end whole-plane scheduler
with ZERO hard-coded carrier templates, NO modulo-4 time restriction, and
recursive asynchronous divide-and-conquer across decoupled spatial regions:

- `DynWorld (high : Bool) := { carriers : List (DynPlaced (rasterRule high)), clusters : List Mask }`,
  combining arbitrary-period dynamically certified carriers with mutually
  decoupled active clusters.
- `DynWorld.discoverCarriers`: Chebyshev-2 component splitting + zero-template
  online `detectPlaced` certification + automatic composite-bounce fallback
  (certifying tight-box composite ash such as 24-cell honeyfarms or traffic
  lights as single `DynCarrier`s when their axis boxes sit within 2 cells).
- `worldDirHorizon` & `splitSubUniverse`: 16-normal `PlanarSupport` hyperplane
  partitioning of multi-cluster worlds with midpoint carrier assignment,
  certifying exact decoupling `evolve r dt (merge w₁.eval w₂.eval) =
  merge (evolve r dt w₁.eval) (evolve r dt w₂.eval)` for every `dt ≤ H`
  regardless of arbitrary internal collisions, chaos, or extractions inside
  `w₁` and `w₂`.
- `DynWorld.runTicks`: recursive asynchronous divide-and-conquer scheduler
  terminating via the lexicographic measure `(rem, w.clusters.length)`,
  allowing decoupled sub-universes to evolve, settle, and macro-jump on
  independent local clocks, proved exact for every `rem : Nat`
  (`DynWorld.runTicks_exact`).
- `DynWorld.settled_forever` & `DynWorld.settledCertifiedTile`: infinite-horizon
  exact closed-form evolution for EVERY future tick `dt ∈ ℕ` (no modulo-4
  restriction) and zero-defect `PlanarResidual.CertifiedTile` on EVERY
  adaptive `Mesh` (`stepDur : Nat → Nat`).
-/

/-! ### Dynamic multi-cluster world representation -/

structure DynWorld (high : Bool) where
  carriers : List (DynPlaced (rasterRule high))
  clusters : List Mask

def DynWorld.eval {high : Bool} (w : DynWorld high) : Config :=
  merge (PlanarIndex.layer w.clusters maskConfig)
        (PlanarIndex.layer w.carriers (fun c => c.eval))

def DynWorld.toMask {high : Bool} (w : DynWorld high) : Mask :=
  let mClusters := w.clusters.foldl maskUnion maskEmpty
  w.carriers.foldl (fun acc c => maskUnion acc c.cells) mClusters

private theorem maskConfig_false_of_not_mem_async {m : Mask} {p : Point} (h : p ∉ m) :
    maskConfig m p = false := Bool.eq_false_iff.mpr h

private theorem foldl_maskUnion_eval_async (ms : List Mask) (acc : Mask) :
    maskConfig (ms.foldl maskUnion acc) =
      merge (maskConfig acc) (PlanarIndex.layer ms maskConfig) := by
  induction ms generalizing acc with
  | nil =>
    funext p; simp [PlanarIndex.layer,merge]
  | cons m rest ih =>
    rw [List.foldl_cons,ih]
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [merge,maskConfig,PlanarIndex.layer,List.any_cons,Bool.or_eq_true]
    change (p ∈ maskUnion acc m ∨ PlanarIndex.layer rest maskConfig p = true) ↔
      (p ∈ acc ∨ (p ∈ m ∨ PlanarIndex.layer rest maskConfig p = true))
    rw [mem_maskUnion]
    exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
           fun h => by rcases h with h | (h | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩

theorem DynWorld.eval_toMask {high : Bool} (w : DynWorld high) :
    maskConfig w.toMask = w.eval := by
  have foldCarriers (cs : List (DynPlaced (rasterRule high))) (acc : Mask) :
      maskConfig (cs.foldl (fun a c => maskUnion a c.cells) acc) =
        merge (maskConfig acc) (PlanarIndex.layer cs (fun c => c.eval)) := by
    induction cs generalizing acc with
    | nil => funext p; simp [PlanarIndex.layer,merge]
    | cons c rest ih =>
      rw [List.foldl_cons,ih]
      funext p
      apply Bool.eq_iff_iff.mpr
      simp only [merge,maskConfig,PlanarIndex.layer,List.any_cons,Bool.or_eq_true]
      change (p ∈ maskUnion acc c.cells ∨ PlanarIndex.layer rest (fun d => d.eval) p = true) ↔
        (p ∈ acc ∨ (c.eval p = true ∨ PlanarIndex.layer rest (fun d => d.eval) p = true))
      rw [mem_maskUnion,DynPlaced.mem_cells (quiet high)]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
             fun h => by rcases h with h | (h | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
  unfold DynWorld.toMask DynWorld.eval
  rw [foldCarriers,foldl_maskUnion_eval_async]
  funext p
  simp [merge,maskConfig_false_of_not_mem_async (mem_maskEmpty (p := p))]

/-- Build a raw zero-template `DynWorld` directly from an arbitrary finite mask. -/
def DynWorld.ofMask (high : Bool) (m : Mask) : DynWorld high :=
  ⟨[], if m.isEmpty then [] else [m]⟩

theorem DynWorld.eval_ofMask (high : Bool) (m : Mask) :
    (DynWorld.ofMask high m).eval = maskConfig m := by
  unfold DynWorld.ofMask DynWorld.eval
  by_cases hempty : m.isEmpty = true
  · rw [if_pos hempty]
    funext p
    have hno : p ∉ m := Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty p
    simp [PlanarIndex.layer,merge,maskConfig_false_of_not_mem_async hno]
  · rw [if_neg hempty]
    funext p
    simp [PlanarIndex.layer,merge]

/-- Embed a Round 3 `ClusterWorld` into `DynWorld`. -/
def ClusterWorld.toDynWorld (high : Bool) (w : ClusterWorld) : DynWorld high :=
  ⟨w.carriers.map (·.toDyn high), w.clusters⟩

theorem ClusterWorld.toDynWorld_eval (high : Bool) (w : ClusterWorld) :
    (w.toDynWorld high).eval = w.eval high := by
  unfold ClusterWorld.toDynWorld DynWorld.eval ClusterWorld.eval
  funext p
  apply Bool.eq_iff_iff.mpr
  have hcarriers :
      PlanarIndex.layer (w.carriers.map (·.toDyn high)) (fun c => c.eval) p = true ↔
      PlanarIndex.layer w.carriers (fun c => c.eval high) p = true := by
    simp only [PlanarIndex.layer_iff,List.mem_map]
    constructor
    · rintro ⟨_,⟨c,hc,rfl⟩,hit⟩
      rw [SymPlaced.toDyn_eval] at hit
      exact ⟨c,hc,hit⟩
    · rintro ⟨c,hc,hit⟩
      refine ⟨c.toDyn high,⟨c,hc,rfl⟩,?_⟩
      rw [SymPlaced.toDyn_eval]
      exact hit
  simp only [merge,Bool.or_eq_true]
  exact ⟨fun h => h.elim Or.inl (fun hr => Or.inr (hcarriers.mp hr)),
         fun h => h.elim Or.inl (fun hr => Or.inr (hcarriers.mpr hr))⟩

/-! ### Exact k-tick sparse evolution & multi-cluster partition safety -/

/-- Exact `k`-tick sparse evolution of a single active cluster, stopping early
    with 0 extra probes if the cluster dies out. -/
@[nospecialize] def stepSparseK (r : Rule) : Nat → Mask → Mask × Nat
  | 0, m => (m, 0)
  | k + 1, m =>
    if m.isEmpty then (m, 0)
    else
      let p0 := (expand 1 m).size
      let (m', pRest) := stepSparseK r k (stepSparse r m)
      (m', p0 + pRest)

theorem stepSparseK_exact (r : Rule) (q : r false 0 = false) (k : Nat) (m : Mask) :
    maskConfig (stepSparseK r k m).1 = evolve r k (maskConfig m) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    unfold stepSparseK
    by_cases hempty : m.isEmpty = true
    · rw [if_pos hempty]
      have hnil : maskConfig m = emptyConfig := by
        funext p
        exact maskConfig_false_of_not_mem_async (Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty p)
      rw [hnil,steady r emptyConfig (step_empty r q) (k + 1)]
    · rw [if_neg hempty]
      dsimp only
      rw [ih,stepSparse_exact r q]
      have h := evolve_add r 1 k (maskConfig m)
      simpa only [show 1 + k = k + 1 by omega] using h.symm

def leOptB (k : Nat) : Option Nat → Bool
  | none => true
  | some n => decide (k ≤ n)

theorem leOptB_iff (k : Nat) (h : Option Nat) : leOptB k h = true ↔ leOpt k h := by
  cases h <;> simp [leOptB,leOpt]

def clustersPairSafeK (k : Nat) : List Mask → Bool
  | [] => true
  | m :: rest =>
    rest.all (fun r => decide (k ≤ maskSafeJump m r)) && clustersPairSafeK k rest

theorem clusters_evolve_k (high : Bool) (k : Nat) (ms : List Mask)
    (safe : clustersPairSafeK k ms = true) (t : Nat) (le : t ≤ k) :
    evolve (rasterRule high) t (PlanarIndex.layer ms maskConfig) =
      PlanarIndex.layer ms (fun m => evolve (rasterRule high) t (maskConfig m)) := by
  induction ms generalizing t with
  | nil =>
    exact steady _ emptyConfig (step_empty _ (quiet high)) t
  | cons m rest ih =>
    simp only [clustersPairSafeK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at safe
    obtain ⟨hhead,hrest⟩ := safe
    change evolve (rasterRule high) t (merge (maskConfig m) (PlanarIndex.layer rest maskConfig)) =
      merge (evolve (rasterRule high) t (maskConfig m))
        (PlanarIndex.layer rest (fun r => evolve (rasterRule high) t (maskConfig r)))
    rw [merge_evolve _ (quiet high),ih hrest t le]
    intro s hs
    rw [ih hrest s (by omega)]
    intro p q hp hq
    obtain ⟨r,hr,hrp⟩ := (PlanarIndex.layer_iff ..).mp hq
    exact (maskSafeJump_sound (rasterRule high) (rasterRule_supported high) m r k (hhead r hr)).1 s (by omega) p q hp hrp

def allClustersSafeK {high : Bool} (k : Nat)
    (cs : List (DynPlaced (rasterRule high))) (ms : List Mask) : Bool :=
  let envs := ms.map clusterEnvelope
  clustersPairSafeK k ms &&
    (cs.all fun c => envs.all fun env => leOptB k (dynEnvSafeTicks env c)) &&
    leOptB k (dynAllPairsSafeTicks cs)

def insertClusterK (k : Nat) (m : Mask) (ms : List Mask) : List Mask :=
  if m.isEmpty then ms
  else
    let (close, far) := ms.partition fun r => maskSafeJump m r < k
    let merged := close.foldl maskUnion m
    merged :: far

private theorem insertClusterK_eval (k : Nat) (m : Mask) (ms : List Mask) :
    PlanarIndex.layer (insertClusterK k m ms) maskConfig =
      merge (maskConfig m) (PlanarIndex.layer ms maskConfig) := by
  unfold insertClusterK
  by_cases hempty : m.isEmpty = true
  · rw [if_pos hempty]
    funext p
    have hno : p ∉ m := Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty p
    simp [merge,maskConfig_false_of_not_mem_async hno]
  · rw [if_neg hempty]
    dsimp only
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [PlanarIndex.layer_iff,merge,Bool.or_eq_true,List.mem_cons]
    have hfold := congrFun (foldl_maskUnion_eval_async (ms.partition fun r => maskSafeJump m r < k).1 m) p
    have hpart : ∀ r, r ∈ ms ↔
        r ∈ (ms.partition fun r => maskSafeJump m r < k).1 ∨
        r ∈ (ms.partition fun r => maskSafeJump m r < k).2 := by
      intro r
      simp only [List.partition_eq_filter_filter,List.mem_filter]
      by_cases hb : decide (maskSafeJump m r < k) = true
      · simp [hb]
      · simp [hb]
    constructor
    · rintro ⟨x,rfl | hfar,hp⟩
      · rw [hfold] at hp
        simp only [merge,Bool.or_eq_true,PlanarIndex.layer_iff] at hp
        rcases hp with hm | ⟨r,hr,hrp⟩
        · exact Or.inl hm
        · exact Or.inr ⟨r,(hpart r).mpr (Or.inl hr),hrp⟩
      · exact Or.inr ⟨x,(hpart x).mpr (Or.inr hfar),hp⟩
    · rintro (hm | ⟨r,hr,hp⟩)
      · refine ⟨(ms.partition fun r => maskSafeJump m r < k).1.foldl maskUnion m,Or.inl rfl,?_⟩
        rw [hfold]; simp [merge,hm]
      · rcases (hpart r).mp hr with h1 | h2
        · refine ⟨(ms.partition fun r => maskSafeJump m r < k).1.foldl maskUnion m,Or.inl rfl,?_⟩
          rw [hfold]
          simp only [merge,Bool.or_eq_true,PlanarIndex.layer_iff]
          exact Or.inr ⟨r,h1,hp⟩
        · exact ⟨r,Or.inr h2,hp⟩

def coalesceClustersK (k : Nat) : List Mask → List Mask
  | [] => []
  | m :: rest => insertClusterK k m (coalesceClustersK k rest)

theorem coalesceClustersK_eval (k : Nat) (ms : List Mask) :
    PlanarIndex.layer (coalesceClustersK k ms) maskConfig = PlanarIndex.layer ms maskConfig := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    unfold coalesceClustersK
    rw [insertClusterK_eval,ih]
    rfl

private def peelDynCarriersK {high : Bool} (k : Nat)
    (allCs : List (DynPlaced (rasterRule high))) (envs : List Envelope)
    (ms : List Mask) : Nat → List (DynPlaced (rasterRule high)) →
    List (DynPlaced (rasterRule high)) × List Mask
  | _, [] => ([], ms)
  | idx, c :: rest =>
    let hitsClust := envs.any fun env => !(leOptB k (dynEnvSafeTicks env c))
    let hitsPeer := (List.finRange allCs.length).any fun j =>
      (j.val != idx) && !(leOptB k (dynPairSafeTicks c allCs[j]))
    if hitsClust || hitsPeer then
      peelDynCarriersK k allCs envs (insertClusterK k c.cells ms) (idx + 1) rest
    else
      let (kept, ms') := peelDynCarriersK k allCs envs ms (idx + 1) rest
      (c :: kept, ms')

private theorem peelDynCarriersK_eval {high : Bool} (k : Nat)
    (allCs : List (DynPlaced (rasterRule high))) (envs : List Envelope)
    (ms : List Mask) (idx : Nat) (cs : List (DynPlaced (rasterRule high))) :
    let (kept, ms') := peelDynCarriersK k allCs envs ms idx cs
    merge (PlanarIndex.layer ms' maskConfig) (PlanarIndex.layer kept (fun c => c.eval)) =
      merge (PlanarIndex.layer ms maskConfig) (PlanarIndex.layer cs (fun c => c.eval)) := by
  induction cs generalizing ms idx with
  | nil => rfl
  | cons c rest ih =>
    unfold peelDynCarriersK
    dsimp only
    split
    · rw [ih,insertClusterK_eval]
      funext p
      apply Bool.eq_iff_iff.mpr
      simp only [merge,maskConfig,PlanarIndex.layer,List.any_cons,Bool.or_eq_true]
      change ((p ∈ c.cells ∨ PlanarIndex.layer ms maskConfig p = true) ∨
              PlanarIndex.layer rest (fun d => d.eval) p = true) ↔
             (PlanarIndex.layer ms maskConfig p = true ∨
              (c.eval p = true ∨ PlanarIndex.layer rest (fun d => d.eval) p = true))
      rw [DynPlaced.mem_cells (quiet high)]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
             fun h => by rcases h with h | (h | h); exact Or.inl (Or.inr h); exact Or.inl (Or.inl h); exact Or.inr h⟩
    · have hrest := ih ms (idx + 1)
      funext p
      have hp := congrFun hrest p
      simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
      cases h1 : c.eval p <;> simp [h1] at hp ⊢ <;> exact hp

private def dynPartitionLoop {high : Bool} (k : Nat) :
    Nat → List (DynPlaced (rasterRule high)) → List Mask →
    List (DynPlaced (rasterRule high)) × List Mask
  | 0, cs, ms =>
    let u := (DynWorld.toMask (⟨cs, ms⟩ : DynWorld high))
    ([], if u.isEmpty then [] else [u])
  | fuel + 1, cs, ms =>
    if allClustersSafeK k cs ms then (cs, ms)
    else
      let ms0 := coalesceClustersK k ms
      let envs := ms0.map clusterEnvelope
      let (cs1, ms1) := peelDynCarriersK k cs envs ms0 0 cs
      dynPartitionLoop k fuel cs1 ms1

def DynWorld.partitionSafe {high : Bool} (k : Nat) (w : DynWorld high) :
    List (DynPlaced (rasterRule high)) × List Mask :=
  dynPartitionLoop k (w.carriers.length + w.clusters.length + 2) w.carriers w.clusters

theorem DynWorld.partitionSafe_spec {high : Bool} (k : Nat) (w : DynWorld high) :
    let (kept, ms) := w.partitionSafe k
    (⟨kept, ms⟩ : DynWorld high).eval = w.eval ∧
      clustersPairSafeK k ms = true ∧
      (∀ c ∈ kept, ∀ m ∈ ms, leOpt k (dynEnvSafeTicks (clusterEnvelope m) c)) ∧
      leOpt k (dynAllPairsSafeTicks kept) := by
  have loopSpec (fuel : Nat) (cs : List (DynPlaced (rasterRule high))) (ms : List Mask) :
      let (kept, ms') := dynPartitionLoop k fuel cs ms
      (⟨kept, ms'⟩ : DynWorld high).eval = (⟨cs, ms⟩ : DynWorld high).eval ∧
        clustersPairSafeK k ms' = true ∧
        (∀ c ∈ kept, ∀ m ∈ ms', leOpt k (dynEnvSafeTicks (clusterEnvelope m) c)) ∧
        leOpt k (dynAllPairsSafeTicks kept) := by
    induction fuel generalizing cs ms with
    | zero =>
      unfold dynPartitionLoop
      dsimp only
      refine ⟨?_,?_,fun _ h => by simp at h,by simp [dynAllPairsSafeTicks,leOpt]⟩
      · by_cases hempty : (DynWorld.toMask (⟨cs, ms⟩ : DynWorld high)).isEmpty = true
        · rw [if_pos hempty]
          funext p
          have hto := congrFun (DynWorld.eval_toMask (⟨cs, ms⟩ : DynWorld high)) p
          have hno : p ∉ DynWorld.toMask (⟨cs, ms⟩ : DynWorld high) :=
            Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty p
          rw [← hto,maskConfig_false_of_not_mem_async hno]
          simp [DynWorld.eval,PlanarIndex.layer,merge]
        · rw [if_neg hempty]
          funext p
          have hto := congrFun (DynWorld.eval_toMask (⟨cs, ms⟩ : DynWorld high)) p
          simpa [DynWorld.eval,PlanarIndex.layer,merge] using hto
      · split <;> simp [clustersPairSafeK]
    | succ fuel ih =>
      unfold dynPartitionLoop
      by_cases hsafe : allClustersSafeK k cs ms = true
      · rw [if_pos hsafe]
        simp only [allClustersSafeK,Bool.and_eq_true,List.all_eq_true,List.mem_map] at hsafe
        refine ⟨rfl,hsafe.1.1,?_,(leOptB_iff k _).mp hsafe.2⟩
        intro c hc m hm
        exact (leOptB_iff k _).mp (hsafe.1.2 c hc (clusterEnvelope m) ⟨m,hm,rfl⟩)
      · rw [if_neg hsafe]
        dsimp only
        have hpeel := peelDynCarriersK_eval (high := high) k cs ((coalesceClustersK k ms).map clusterEnvelope)
          (coalesceClustersK k ms) 0 cs
        have hcoal := coalesceClustersK_eval k ms
        obtain ⟨hev,hcp,hact,hp⟩ := ih
          (peelDynCarriersK k cs ((coalesceClustersK k ms).map clusterEnvelope) (coalesceClustersK k ms) 0 cs).1
          (peelDynCarriersK k cs ((coalesceClustersK k ms).map clusterEnvelope) (coalesceClustersK k ms) 0 cs).2
        refine ⟨?_,hcp,hact,hp⟩
        rw [hev]
        dsimp only [DynWorld.eval]
        dsimp only at hpeel
        rw [hpeel,hcoal]
  exact loopSpec (w.carriers.length + w.clusters.length + 2) w.carriers w.clusters

/-- Advance a `DynWorld` by `k` ticks: decoupled clusters evolve independently
    via `stepSparseK`, while all safe arbitrary-period carriers advance in O(1)
    with 0 unit probes. -/
def DynWorld.stepTicks {high : Bool} (k : Nat) (w : DynWorld high) : DynWorld high × Nat :=
  let (kept, ms) := w.partitionSafe k
  let (msNext, probes) := ms.foldl (fun (acc, p) m =>
    let (mNext, pm) := stepSparseK (rasterRule high) k m
    let acc' := if mNext.isEmpty then acc else mNext :: acc
    (acc', p + pm)) ([], 0)
  (⟨kept.map (·.jumpTicks k), msNext⟩, probes)

private theorem foldl_stepSparseK_eval (high : Bool) (k : Nat)
    (ms : List Mask) (acc : List Mask) (p0 : Nat) :
    PlanarIndex.layer (ms.foldl (fun (a, p) m =>
      let (mNext, pm) := stepSparseK (rasterRule high) k m
      let a' := if mNext.isEmpty then a else mNext :: a
      (a', p + pm)) (acc, p0)).1 maskConfig =
    merge (PlanarIndex.layer acc maskConfig)
      (PlanarIndex.layer ms (fun m => evolve (rasterRule high) k (maskConfig m))) := by
  induction ms generalizing acc p0 with
  | nil =>
    funext z; simp [PlanarIndex.layer,merge]
  | cons m rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    funext z
    apply Bool.eq_iff_iff.mpr
    have hstep := congrFun (stepSparseK_exact (rasterRule high) (quiet high) k m) z
    by_cases hempty : (stepSparseK (rasterRule high) k m).1.isEmpty = true
    · rw [if_pos hempty]
      have hfalse : evolve (rasterRule high) k (maskConfig m) z = false := by
        rw [← hstep]
        exact Bool.eq_false_iff.mpr (Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty z)
      simp [merge,PlanarIndex.layer,List.any_cons,hfalse]
    · rw [if_neg hempty]
      simp only [merge,PlanarIndex.layer,List.any_cons,Bool.or_eq_true]
      rw [hstep]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
             fun h => by rcases h with h | (h | h); exact Or.inl (Or.inr h); exact Or.inl (Or.inl h); exact Or.inr h⟩

theorem DynWorld.stepTicks_exact {high : Bool} (k : Nat) (w : DynWorld high) :
    (w.stepTicks k).1.eval = evolve (rasterRule high) k w.eval := by
  obtain ⟨hpart,hcp,hact,hpairs⟩ := w.partitionSafe_spec k
  let kept := (w.partitionSafe k).1
  let ms := (w.partitionSafe k).2
  change merge (PlanarIndex.layer (ms.foldl _ ([], 0)).1 maskConfig)
      (PlanarIndex.layer (kept.map (·.jumpTicks k)) (fun c => c.eval)) =
    evolve (rasterRule high) k w.eval
  rw [← hpart]
  change merge (PlanarIndex.layer (ms.foldl _ ([], 0)).1 maskConfig)
      (PlanarIndex.layer (kept.map (·.jumpTicks k)) (fun c => c.eval)) =
    evolve (rasterRule high) k (merge (PlanarIndex.layer ms maskConfig)
      (PlanarIndex.layer kept (fun c => c.eval)))
  rw [foldl_stepSparseK_eval]
  have hmergeEmpty : merge (PlanarIndex.layer ([] : List Mask) maskConfig)
      (PlanarIndex.layer ms (fun m => evolve (rasterRule high) k (maskConfig m))) =
      PlanarIndex.layer ms (fun m => evolve (rasterRule high) k (maskConfig m)) := by
    funext z; simp [PlanarIndex.layer,merge]
  rw [hmergeEmpty,← clusters_evolve_k high k ms hcp k (Nat.le_refl k),
      ← dynAllPairs_jump_exact (quiet high) kept k hpairs]
  symm
  apply merge_evolve _ (quiet high)
  intro s hs
  rw [clusters_evolve_k high k ms hcp s (by omega),dynAllPairs_evolve (quiet high) kept k hpairs s (by omega)]
  intro p q hp hq
  obtain ⟨m,hm,hmp⟩ := (PlanarIndex.layer_iff ..).mp hp
  obtain ⟨c,hc,hcp'⟩ := (PlanarIndex.layer_iff ..).mp hq
  exact dynEnvSafeTicks_sound high m c k (hact c hc m hm) s (by omega) p q hmp hcp'

/-- Macro-jump an arbitrary number of ticks `dt` with 0 unit probes when
    `clusters = []` and all carriers are certified safe for `dt` ticks. -/
def DynWorld.macroJump {high : Bool} (w : DynWorld high) (dt : Nat) : DynWorld high :=
  ⟨w.carriers.map (·.jumpTicks dt), []⟩

theorem DynWorld.macroJump_exact {high : Bool} (w : DynWorld high) (dt : Nat)
    (empty : w.clusters = [])
    (safe : leOpt dt (dynAllPairsSafeTicks w.carriers)) :
    (w.macroJump dt).eval = evolve (rasterRule high) dt w.eval := by
  have mergeNil (X : Config) : merge (PlanarIndex.layer ([] : List Mask) maskConfig) X = X := by
    funext p; simp [PlanarIndex.layer,merge]
  rw [DynWorld.eval,DynWorld.eval,DynWorld.macroJump,empty,mergeNil,mergeNil]
  exact (dynAllPairs_jump_exact (quiet high) w.carriers dt safe).symm

/-! ### Zero-template online batch discovery with composite-bounce fallback -/

private theorem layer_flatMap_split_async (ms : List Mask) :
    PlanarIndex.layer (ms.flatMap splitComponents) maskConfig =
      PlanarIndex.layer ms maskConfig := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [List.flatMap_cons,PlanarIndex.layer_iff,List.mem_append]
    constructor
    · rintro ⟨c,hc | hc,hp⟩
      · have hs := congrFun (splitComponents_eval m) p
        have h1 : PlanarIndex.layer (splitComponents m) maskConfig p = true :=
          (PlanarIndex.layer_iff ..).mpr ⟨c,hc,hp⟩
        rw [hs] at h1
        exact ⟨m,List.mem_cons_self,h1⟩
      · have h2 : PlanarIndex.layer (rest.flatMap splitComponents) maskConfig p = true :=
          (PlanarIndex.layer_iff ..).mpr ⟨c,hc,hp⟩
        rw [ih] at h2
        obtain ⟨r,hr,hrp⟩ := (PlanarIndex.layer_iff ..).mp h2
        exact ⟨r,List.mem_cons_of_mem _ hr,hrp⟩
    · rintro ⟨r,hr,hrp⟩
      rcases List.mem_cons.mp hr with rfl | hrest
      · rw [← splitComponents_eval] at hrp
        obtain ⟨c,hc,hcp⟩ := (PlanarIndex.layer_iff ..).mp hrp
        exact ⟨c,Or.inl hc,hcp⟩
      · have h2 : PlanarIndex.layer rest maskConfig p = true :=
          (PlanarIndex.layer_iff ..).mpr ⟨r,hrest,hrp⟩
        rw [← ih] at h2
        obtain ⟨c,hc,hcp⟩ := (PlanarIndex.layer_iff ..).mp h2
        exact ⟨c,Or.inr hc,hcp⟩

private theorem layer_append_async {α : Type} (xs ys : List α) (F : α → Config) :
    PlanarIndex.layer (xs ++ ys) F = merge (PlanarIndex.layer xs F) (PlanarIndex.layer ys F) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [merge,Bool.or_eq_true,PlanarIndex.layer_iff,List.mem_append]
  constructor
  · rintro ⟨a,h1 | h2,hp⟩
    · exact Or.inl ⟨a,h1,hp⟩
    · exact Or.inr ⟨a,h2,hp⟩
  · rintro (⟨a,h1,hp⟩ | ⟨a,h2,hp⟩)
    · exact ⟨a,Or.inl h1,hp⟩
    · exact ⟨a,Or.inr h2,hp⟩

private def detectComps (high : Bool) (maxP : Nat) (deep : Bool) :
    List Mask → List (DynPlaced (rasterRule high)) × List Mask × Nat
  | [] => ([], [], 0)
  | comp :: rest =>
    let (cs, us, pRest) := detectComps high maxP deep rest
    if comp.isEmpty then (cs, us, pRest)
    else
      let pCap :=
        if deep then (if comp.size ≤ 56 then maxP else 0)
        else (if comp.size ≤ 14 then min maxP 4 else 0)
      if pCap == 0 then (cs, comp :: us, pRest)
      else
        let res := detectPlaced high pCap comp
        match res.1 with
        | some c => (c :: cs, us, res.2 + pRest)
        | none => (cs, comp :: us, res.2 + pRest)

private theorem detectComps_eval (high : Bool) (maxP : Nat) (deep : Bool) (comps : List Mask) :
    let r := detectComps high maxP deep comps
    merge (PlanarIndex.layer r.2.1 maskConfig) (PlanarIndex.layer r.1 (fun c => c.eval)) =
      PlanarIndex.layer comps maskConfig := by
  induction comps with
  | nil =>
    funext p; simp [detectComps,PlanarIndex.layer,merge]
  | cons comp rest ih =>
    unfold detectComps
    dsimp only
    by_cases hempty : comp.isEmpty = true
    · rw [if_pos hempty]
      rw [ih]
      funext p
      have hno : p ∉ comp := Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty p
      simp [PlanarIndex.layer,List.any_cons,maskConfig_false_of_not_mem_async hno]
    · rw [if_neg hempty]
      let pCap := if deep then (if comp.size ≤ 56 then maxP else 0)
        else (if comp.size ≤ 14 then min maxP 4 else 0)
      by_cases hp0 : (pCap == 0) = true
      · rw [if_pos hp0]
        funext p
        have hp := congrFun ih p
        simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
        cases h1 : maskConfig comp p <;> simp [h1] at hp ⊢ <;> exact hp
      · rw [if_neg hp0]
        cases hhit : (detectPlaced high pCap comp).1 with
        | none =>
          dsimp only
          funext p
          have hp := congrFun ih p
          simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
          cases h1 : maskConfig comp p <;> simp [h1] at hp ⊢ <;> exact hp
        | some c =>
          dsimp only
          have hsound := detectPlaced_eval high pCap comp c hhit
          funext p
          have hp := congrFun ih p
          have hcp := congrFun hsound p
          simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
          rw [hcp]
          cases h1 : maskConfig comp p <;> simp [h1] at hp ⊢ <;> exact hp

private def filterSafeDynCandidates (high : Bool)
    (existing allCands : List (DynPlaced (rasterRule high))) (uEnvs : List Envelope) :
    Nat → List (DynPlaced (rasterRule high)) →
    List (DynPlaced (rasterRule high)) × List Mask
  | _, [] => ([], [])
  | idx, c :: rest =>
    let (acc, bounced) := filterSafeDynCandidates high existing allCands uEnvs (idx + 1) rest
    let okUnmatched := uEnvs.all fun env => leOptB 1 (dynEnvSafeTicks env c)
    let okExisting := existing.all fun e => leOptB 1 (dynPairSafeTicks c e)
    let okPeers := (List.finRange allCands.length).all fun j =>
      (j.val == idx) || leOptB 1 (dynPairSafeTicks c allCands[j])
    if okUnmatched && okExisting && okPeers then
      (c :: acc, bounced)
    else
      (acc, c.cells :: bounced)

private theorem filterSafeDynCandidates_eval (high : Bool)
    (existing allCands : List (DynPlaced (rasterRule high))) (uEnvs : List Envelope)
    (idx : Nat) (cs : List (DynPlaced (rasterRule high))) :
    let (acc, bounced) := filterSafeDynCandidates high existing allCands uEnvs idx cs
    merge (PlanarIndex.layer bounced maskConfig) (PlanarIndex.layer acc (fun c => c.eval)) =
      PlanarIndex.layer cs (fun c => c.eval) := by
  induction cs generalizing idx with
  | nil => funext p; simp [filterSafeDynCandidates,PlanarIndex.layer,merge]
  | cons c rest ih =>
    unfold filterSafeDynCandidates
    dsimp only
    split
    · dsimp only
      funext p
      have hp := congrFun (ih (idx + 1)) p
      simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
      cases h1 : c.eval p <;> simp [h1] at hp ⊢ <;> exact hp
    · dsimp only
      funext p
      have hp := congrFun (ih (idx + 1)) p
      have hcell : maskConfig c.cells p = c.eval p :=
        Bool.eq_iff_iff.mpr (DynPlaced.mem_cells (quiet high) c p)
      simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
      rw [hcell]
      cases h1 : c.eval p <;> simp [h1] at hp ⊢ <;> exact hp

private def detectWholeClusters (high : Bool) (maxP : Nat) :
    List Mask → List (DynPlaced (rasterRule high)) × List Mask × Nat
  | [] => ([], [], 0)
  | bm :: rest =>
    let (cs, us, pRest) := detectWholeClusters high maxP rest
    if bm.isEmpty then (cs, us, pRest)
    else if bm.size > 56 then (cs, bm :: us, pRest)
    else
      let res := detectPlaced high maxP bm
      match res.1 with
      | some c => (c :: cs, us, res.2 + pRest)
      | none => (cs, bm :: us, res.2 + pRest)

private theorem detectWholeClusters_eval (high : Bool) (maxP : Nat) (ms : List Mask) :
    let r := detectWholeClusters high maxP ms
    merge (PlanarIndex.layer r.2.1 maskConfig) (PlanarIndex.layer r.1 (fun c => c.eval)) =
      PlanarIndex.layer ms maskConfig := by
  induction ms with
  | nil => funext p; simp [detectWholeClusters,PlanarIndex.layer,merge]
  | cons bm rest ih =>
    unfold detectWholeClusters
    dsimp only
    by_cases hempty : bm.isEmpty = true
    · rw [if_pos hempty,ih]
      funext p
      have hno : p ∉ bm := Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty p
      simp [PlanarIndex.layer,List.any_cons,maskConfig_false_of_not_mem_async hno]
    · rw [if_neg hempty]
      by_cases hbig : bm.size > 56
      · rw [if_pos hbig]
        funext p
        have hp := congrFun ih p
        simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
        cases h1 : maskConfig bm p <;> simp [h1] at hp ⊢ <;> exact hp
      · rw [if_neg hbig]
        cases hhit : (detectPlaced high maxP bm).1 with
        | none =>
          dsimp only
          funext p
          have hp := congrFun ih p
          simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
          cases h1 : maskConfig bm p <;> simp [h1] at hp ⊢ <;> exact hp
        | some c =>
          dsimp only
          have hsound := detectPlaced_eval high maxP bm c hhit
          funext p
          have hp := congrFun ih p
          have hcp := congrFun hsound p
          simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
          rw [hcp]
          cases h1 : maskConfig bm p <;> simp [h1] at hp ⊢ <;> exact hp

/-- Zero-template online batch carrier discovery:
    1. Splits all active clusters into Chebyshev-2 connected components,
    2. Certifies periodic components on the fly via `detectPlaced`,
    3. Batch-extracts all safe candidates into `w.carriers`,
    4. For any tight-box bounced components (e.g. a 4-beehive honeyfarm or
       traffic light whose axis boxes lie within 2 cells), coalesces them and
       certifies the composite cluster directly as a single `DynPlaced`.
    Returns `(w', newlyDiscoveredCount, detectProbesSpent)`. -/
def DynWorld.discoverCarriers {high : Bool} (maxP : Nat) (deep : Bool)
    (w : DynWorld high) : DynWorld high × Nat × Nat :=
  if w.clusters.isEmpty then (w, 0, 0)
  else
    let allComps := w.clusters.flatMap splitComponents
    let det1 := detectComps high maxP deep allComps
    let cands := det1.1
    let unmatched := det1.2.1
    let p1 := det1.2.2
    let uEnvs := unmatched.map clusterEnvelope
    let (accepted, bounced) := filterSafeDynCandidates high w.carriers cands uEnvs 0 cands
    if bounced.isEmpty then
      let nextClusters := coalesceClustersK 4 unmatched
      (⟨accepted ++ w.carriers, nextClusters⟩, accepted.length, p1)
    else
      let bClusters := coalesceClustersK 4 bounced
      let compMaxP := if deep then maxP else min maxP 2
      let det2 := detectWholeClusters high compMaxP bClusters
      let compCands := det2.1
      let compUnmatched := det2.2.1
      let p2 := det2.2.2
      let uAll := unmatched ++ compUnmatched
      let uAllEnvs := uAll.map clusterEnvelope
      let kept1 := accepted ++ w.carriers
      let (accepted2, bounced2) := filterSafeDynCandidates high kept1 compCands uAllEnvs 0 compCands
      let nextClusters := coalesceClustersK 4 (uAll ++ bounced2)
      (⟨accepted2 ++ kept1, nextClusters⟩, accepted.length + accepted2.length, p1 + p2)

theorem DynWorld.discoverCarriers_eval {high : Bool} (maxP : Nat) (deep : Bool)
    (w : DynWorld high) :
    (w.discoverCarriers maxP deep).1.eval = w.eval := by
  unfold DynWorld.discoverCarriers
  by_cases hempty : w.clusters.isEmpty = true
  · rw [if_pos hempty]
  · rw [if_neg hempty]
    dsimp only
    let allComps := w.clusters.flatMap splitComponents
    let det1 := detectComps high maxP deep allComps
    let flt1 := filterSafeDynCandidates high w.carriers det1.1 (det1.2.1.map clusterEnvelope) 0 det1.1
    have hspl := layer_flatMap_split_async w.clusters
    have hdet1 := detectComps_eval high maxP deep allComps
    have hflt1 := filterSafeDynCandidates_eval high w.carriers det1.1 (det1.2.1.map clusterEnvelope) 0 det1.1
    by_cases hbEmpty : flt1.2.isEmpty = true
    · rw [if_pos hbEmpty]
      have hbnil : flt1.2 = [] := List.isEmpty_iff.mp hbEmpty
      unfold DynWorld.eval
      rw [coalesceClustersK_eval,layer_append_async]
      funext p
      have hp1 := congrFun hflt1 p
      have hp2 := congrFun hdet1 p
      have hp3 := congrFun hspl p
      simp only [merge] at hp1 hp2 ⊢
      have hnilL : PlanarIndex.layer ([] : List Mask) maskConfig p = false := rfl
      rw [hbnil,hnilL,Bool.false_or] at hp1
      rw [← hp3,← hp2,← hp1]
      cases PlanarIndex.layer det1.2.1 maskConfig p <;>
      cases PlanarIndex.layer flt1.1 (fun c => c.eval) p <;>
      cases PlanarIndex.layer w.carriers (fun c => c.eval) p <;> rfl
    · rw [if_neg hbEmpty]
      dsimp only
      let bClusters := coalesceClustersK 4 flt1.2
      let compMaxP := if deep then maxP else min maxP 2
      let det2 := detectWholeClusters high compMaxP bClusters
      let uAll := det1.2.1 ++ det2.2.1
      let kept1 := flt1.1 ++ w.carriers
      let flt2 := filterSafeDynCandidates high kept1 det2.1 (uAll.map clusterEnvelope) 0 det2.1
      have hcoalB := coalesceClustersK_eval 4 flt1.2
      have hdet2 := detectWholeClusters_eval high compMaxP bClusters
      have hflt2 := filterSafeDynCandidates_eval high kept1 det2.1 (uAll.map clusterEnvelope) 0 det2.1
      unfold DynWorld.eval
      rw [coalesceClustersK_eval,layer_append_async,layer_append_async,layer_append_async,layer_append_async]
      funext p
      have hp1 := congrFun hflt1 p
      have hp2 := congrFun hdet1 p
      have hp3 := congrFun hspl p
      have hp4 := congrFun hcoalB p
      have hp5 := congrFun hdet2 p
      have hp6 := congrFun hflt2 p
      simp only [merge] at hp1 hp2 hp5 hp6 ⊢
      rw [← hp3,← hp2,← hp1,← hp4,← hp5,← hp6]
      cases PlanarIndex.layer det1.2.1 maskConfig p <;>
      cases PlanarIndex.layer det2.2.1 maskConfig p <;>
      cases PlanarIndex.layer flt2.2 maskConfig p <;>
      cases PlanarIndex.layer flt2.1 (fun c => c.eval) p <;>
      cases PlanarIndex.layer flt1.1 (fun c => c.eval) p <;>
      cases PlanarIndex.layer w.carriers (fun c => c.eval) p <;> rfl

/-! ### 16-normal world-level `PlanarSupport` decoupling & sub-universe splitting -/

/-- Maximum value of `u * x + v * y` over the axis-aligned box `[lo, hi]`. -/
def Carrier.maxCorner (u v : Int) (lo hi : Point) : Int :=
  (if 0 ≤ u then u * hi.1 else u * lo.1) + (if 0 ≤ v then v * hi.2 else v * lo.2)

theorem Carrier.maxCorner_ge (u v : Int) (lo hi p : Point)
    (hx : lo.1 ≤ p.1 ∧ p.1 ≤ hi.1) (hy : lo.2 ≤ p.2 ∧ p.2 ≤ hi.2) :
    u * p.1 + v * p.2 ≤ Carrier.maxCorner u v lo hi := by
  unfold Carrier.maxCorner
  have h1 : u * p.1 ≤ (if 0 ≤ u then u * hi.1 else u * lo.1) := by
    split
    · exact Int.mul_le_mul_of_nonneg_left hx.2 (by assumption)
    · have h := Int.mul_le_mul_of_nonneg_left hx.1 (by omega : 0 ≤ -u)
      rw [Int.neg_mul,Int.neg_mul] at h
      omega
  have h2 : v * p.2 ≤ (if 0 ≤ v then v * hi.2 else v * lo.2) := by
    split
    · exact Int.mul_le_mul_of_nonneg_left hy.2 (by assumption)
    · have h := Int.mul_le_mul_of_nonneg_left hy.1 (by omega : 0 ≤ -v)
      rw [Int.neg_mul,Int.neg_mul] at h
      omega
  omega

def dynPlacedMinPot {r : Rule} (u v : Int) (c : DynPlaced r) : Int :=
  u * c.origin.1 + v * c.origin.2 + Carrier.minCorner u v c.carrier.boxMin c.carrier.boxMax

def dynPlacedMaxPot {r : Rule} (u v : Int) (c : DynPlaced r) : Int :=
  u * c.origin.1 + v * c.origin.2 + Carrier.maxCorner u v c.carrier.boxMin c.carrier.boxMax

private theorem dynPlaced_box_at_zero {r : Rule} (c : DynPlaced r) (p : Point)
    (hp : c.eval p = true) :
    c.carrier.boxMin.1 ≤ (sub p c.origin).1 ∧ (sub p c.origin).1 ≤ c.carrier.boxMax.1 ∧
    c.carrier.boxMin.2 ≤ (sub p c.origin).2 ∧ (sub p c.origin).2 ≤ c.carrier.boxMax.2 := by
  unfold DynPlaced.eval DynCarrier.place at hp
  rw [evolve_shift,shift] at hp
  exact c.carrier.sweep (c.phase % c.carrier.period) (Nat.mod_lt _ c.carrier.pos) _ hp

theorem dynPlaced_signedAbove {r : Rule} (u v : Int) (c : DynPlaced r) :
    SignedAbove u v (dynPlacedMinPot u v c) c.eval := by
  intro p hp
  have hb := dynPlaced_box_at_zero c p hp
  have hc := Carrier.minCorner_le u v c.carrier.boxMin c.carrier.boxMax (sub p c.origin)
    ⟨hb.1,hb.2.1⟩ ⟨hb.2.2.1,hb.2.2.2⟩
  have hexp : u * p.1 + v * p.2 =
      u * (sub p c.origin).1 + v * (sub p c.origin).2 + u * c.origin.1 + v * c.origin.2 := by
    simp only [sub,Prod.fst,Prod.snd]
    rw [Int.mul_sub,Int.mul_sub]; omega
  unfold dynPlacedMinPot
  omega

theorem dynPlaced_signedBelow {r : Rule} (u v : Int) (c : DynPlaced r) :
    SignedBelow u v (dynPlacedMaxPot u v c) c.eval := by
  intro p hp
  have hb := dynPlaced_box_at_zero c p hp
  have hc := Carrier.maxCorner_ge u v c.carrier.boxMin c.carrier.boxMax (sub p c.origin)
    ⟨hb.1,hb.2.1⟩ ⟨hb.2.2.1,hb.2.2.2⟩
  have hexp : u * p.1 + v * p.2 =
      u * (sub p c.origin).1 + v * (sub p c.origin).2 + u * c.origin.1 + v * c.origin.2 := by
    simp only [sub,Prod.fst,Prod.snd]
    rw [Int.mul_sub,Int.mul_sub]; omega
  unfold dynPlacedMaxPot
  omega

def optMaxInt : Option Int → Option Int → Option Int
  | none, y => y
  | x, none => x
  | some a, some b => some (max a b)

def optMinInt : Option Int → Option Int → Option Int
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

private theorem maxPotList_none_not_mem (u v : Int) (ps : List Point)
    (h : maxPotList u v ps = none) : ∀ p, p ∉ ps := by
  cases ps with
  | nil => intro p; simp
  | cons _ _ =>
    simp only [maxPotList] at h
    split at h <;> contradiction

private theorem minPotList_none_not_mem (u v : Int) (ps : List Point)
    (h : minPotList u v ps = none) : ∀ p, p ∉ ps := by
  cases ps with
  | nil => intro p; simp
  | cons _ _ =>
    simp only [minPotList] at h
    split at h <;> contradiction

private theorem foldl_optMaxInt_spec {α : Type} (xs : List α) (f : α → Option Int)
    (acc : Option Int) (a : Int) (h : xs.foldl (fun b x => optMaxInt b (f x)) acc = some a) :
    (∀ a0, acc = some a0 → a0 ≤ a) ∧
    (∀ x ∈ xs, ∀ v, f x = some v → v ≤ a) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.foldl_nil] at h
    refine ⟨?_,fun _ hx => by simp at hx⟩
    intro a0 h0; rw [h0] at h; injection h with heq; omega
  | cons x rest ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨hacc,hrest⟩ := ih (optMaxInt acc (f x)) h
    refine ⟨?_,?_⟩
    · intro a0 h0
      cases hfx : f x with
      | none =>
        have h1 : optMaxInt acc (f x) = some a0 := by rw [h0,hfx]; rfl
        exact hacc a0 h1
      | some v =>
        have h1 : optMaxInt acc (f x) = some (max a0 v) := by rw [h0,hfx]; rfl
        have := hacc (max a0 v) h1
        omega
    · intro y hy v hfy
      rcases List.mem_cons.mp hy with rfl | hmem
      · cases acc with
        | none =>
          have h1 : optMaxInt none (f y) = some v := by rw [hfy]; rfl
          exact hacc v h1
        | some a0 =>
          have h1 : optMaxInt (some a0) (f y) = some (max a0 v) := by rw [hfy]; rfl
          have := hacc (max a0 v) h1
          omega
      · exact hrest y hmem v hfy

private theorem foldl_optMinInt_spec {α : Type} (xs : List α) (f : α → Option Int)
    (acc : Option Int) (b : Int) (h : xs.foldl (fun a x => optMinInt a (f x)) acc = some b) :
    (∀ b0, acc = some b0 → b ≤ b0) ∧
    (∀ x ∈ xs, ∀ v, f x = some v → b ≤ v) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.foldl_nil] at h
    refine ⟨?_,fun _ hx => by simp at hx⟩
    intro b0 h0; rw [h0] at h; injection h with heq; omega
  | cons x rest ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨hacc,hrest⟩ := ih (optMinInt acc (f x)) h
    refine ⟨?_,?_⟩
    · intro b0 h0
      cases hfx : f x with
      | none =>
        have h1 : optMinInt acc (f x) = some b0 := by rw [h0,hfx]; rfl
        exact hacc b0 h1
      | some v =>
        have h1 : optMinInt acc (f x) = some (min b0 v) := by rw [h0,hfx]; rfl
        have := hacc (min b0 v) h1
        omega
    · intro y hy v hfy
      rcases List.mem_cons.mp hy with rfl | hmem
      · cases acc with
        | none =>
          have h1 : optMinInt none (f y) = some v := by rw [hfy]; rfl
          exact hacc v h1
        | some b0 =>
          have h1 : optMinInt (some b0) (f y) = some (min b0 v) := by rw [hfy]; rfl
          have := hacc (min b0 v) h1
          omega
      · exact hrest y hmem v hfy

private theorem foldl_optMaxInt_none {α : Type} (xs : List α) (f : α → Option Int)
    (acc : Option Int) (h : xs.foldl (fun b x => optMaxInt b (f x)) acc = none) :
    acc = none ∧ ∀ x ∈ xs, f x = none := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.foldl_nil] at h
    exact ⟨h,fun _ hx => by simp at hx⟩
  | cons x rest ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨h1,hrest⟩ := ih (optMaxInt acc (f x)) h
    have hab : acc = none ∧ f x = none := by
      cases acc <;> cases hfx : f x <;> simp [optMaxInt,hfx] at h1
      exact ⟨rfl,rfl⟩
    refine ⟨hab.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hab.2
    · exact hrest y hmem

private theorem foldl_optMinInt_none {α : Type} (xs : List α) (f : α → Option Int)
    (acc : Option Int) (h : xs.foldl (fun a x => optMinInt a (f x)) acc = none) :
    acc = none ∧ ∀ x ∈ xs, f x = none := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.foldl_nil] at h
    exact ⟨h,fun _ hx => by simp at hx⟩
  | cons x rest ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨h1,hrest⟩ := ih (optMinInt acc (f x)) h
    have hab : acc = none ∧ f x = none := by
      cases acc <;> cases hfx : f x <;> simp [optMinInt,hfx] at h1
      exact ⟨rfl,rfl⟩
    refine ⟨hab.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hab.2
    · exact hrest y hmem

/-- Upper bound on `u*x + v*y` across all active clusters and carriers of `w`,
    computed in O(|clusters| + |carriers|) without materializing carrier masks. -/
def worldMaxPot {high : Bool} (u v : Int) (w : DynWorld high) : Option Int :=
  let mMax := w.clusters.foldl (fun acc m => optMaxInt acc (maxPotList u v m.toList)) none
  w.carriers.foldl (fun acc c => optMaxInt acc (some (dynPlacedMaxPot u v c))) mMax

/-- Lower bound on `u*x + v*y` across all active clusters and carriers of `w`. -/
def worldMinPot {high : Bool} (u v : Int) (w : DynWorld high) : Option Int :=
  let mMin := w.clusters.foldl (fun acc m => optMinInt acc (minPotList u v m.toList)) none
  w.carriers.foldl (fun acc c => optMinInt acc (some (dynPlacedMinPot u v c))) mMin

theorem worldMaxPot_sound {high : Bool} (u v : Int) (w : DynWorld high) (a : Int)
    (h : worldMaxPot u v w = some a) : SignedBelow u v a w.eval := by
  unfold worldMaxPot at h
  obtain ⟨hmAcc,hcar⟩ := foldl_optMaxInt_spec w.carriers (fun c => some (dynPlacedMaxPot u v c)) _ a h
  intro p hp
  unfold DynWorld.eval at hp
  simp only [merge,Bool.or_eq_true,PlanarIndex.layer_iff] at hp
  rcases hp with ⟨m,hm,hmp⟩ | ⟨c,hc,hcp⟩
  · cases hmRes : w.clusters.foldl (fun acc m => optMaxInt acc (maxPotList u v m.toList)) none with
    | none =>
      have hnone := (foldl_optMaxInt_none w.clusters (fun m => maxPotList u v m.toList) none hmRes).2 m hm
      exact False.elim (maxPotList_none_not_mem u v m.toList hnone p (Std.TreeSet.mem_toList.mpr hmp))
    | some a0 =>
      have ha0 := hmAcc a0 hmRes
      have hmSpec := (foldl_optMaxInt_spec w.clusters (fun m => maxPotList u v m.toList) none a0 hmRes).2 m hm
      cases hmpot : maxPotList u v m.toList with
      | none =>
        exact False.elim (maxPotList_none_not_mem u v m.toList hmpot p (Std.TreeSet.mem_toList.mpr hmp))
      | some am =>
        have h1 := maxPotList_sound u v m.toList am hmpot p (Std.TreeSet.mem_toList.mpr hmp)
        have h2 := hmSpec am hmpot
        omega
  · have h1 := dynPlaced_signedBelow u v c p hcp
    have h2 := hcar c hc (dynPlacedMaxPot u v c) rfl
    omega

theorem worldMinPot_sound {high : Bool} (u v : Int) (w : DynWorld high) (b : Int)
    (h : worldMinPot u v w = some b) : SignedAbove u v b w.eval := by
  unfold worldMinPot at h
  obtain ⟨hmAcc,hcar⟩ := foldl_optMinInt_spec w.carriers (fun c => some (dynPlacedMinPot u v c)) _ b h
  intro p hp
  unfold DynWorld.eval at hp
  simp only [merge,Bool.or_eq_true,PlanarIndex.layer_iff] at hp
  rcases hp with ⟨m,hm,hmp⟩ | ⟨c,hc,hcp⟩
  · cases hmRes : w.clusters.foldl (fun acc m => optMinInt acc (minPotList u v m.toList)) none with
    | none =>
      have hnone := (foldl_optMinInt_none w.clusters (fun m => minPotList u v m.toList) none hmRes).2 m hm
      exact False.elim (minPotList_none_not_mem u v m.toList hnone p (Std.TreeSet.mem_toList.mpr hmp))
    | some b0 =>
      have hb0 := hmAcc b0 hmRes
      have hmSpec := (foldl_optMinInt_spec w.clusters (fun m => minPotList u v m.toList) none b0 hmRes).2 m hm
      cases hmpot : minPotList u v m.toList with
      | none =>
        exact False.elim (minPotList_none_not_mem u v m.toList hmpot p (Std.TreeSet.mem_toList.mpr hmp))
      | some bm =>
        have h1 := minPotList_sound u v m.toList bm hmpot p (Std.TreeSet.mem_toList.mpr hmp)
        have h2 := hmSpec bm hmpot
        omega
  · have h1 := dynPlaced_signedAbove u v c p hcp
    have h2 := hcar c hc (dynPlacedMinPot u v c) rfl
    omega

/-- Safe decoupling horizon between two arbitrary (possibly chaotic/colliding)
    sub-universes `w₁` and `w₂` along signed normal `(u, v)`. -/
def worldDirHorizon {high : Bool} (u v : Int) (w₁ w₂ : DynWorld high) : Nat :=
  match worldMaxPot u v w₁, worldMinPot u v w₂ with
  | some a, some b => dirSafeHorizon u v (b - a)
  | _, _ => 0

theorem worldDirHorizon_sound {high : Bool} (u v : Int) (w₁ w₂ : DynWorld high)
    (dt : Nat) (le : dt ≤ worldDirHorizon u v w₁ w₂) :
    evolve (rasterRule high) dt (merge w₁.eval w₂.eval) =
      merge (evolve (rasterRule high) dt w₁.eval) (evolve (rasterRule high) dt w₂.eval) := by
  unfold worldDirHorizon at le
  cases hA : worldMaxPot u v w₁ with
  | none =>
    simp [hA] at le
    subst le; rfl
  | some a =>
    cases hB : worldMinPot u v w₂ with
    | none =>
      simp [hA,hB] at le
      subst le; rfl
    | some b =>
      simp only [hA,hB] at le
      exact (directional_safe_horizon (rasterRule high) (rasterRule_supported high) u v a b
        w₁.eval w₂.eval (worldMaxPot_sound u v w₁ a hA) (worldMinPot_sound u v w₂ b hB) dt
        fun s hs => ((dirSafeHorizon_spec u v (b - a) s).mp (by omega)).2).2

/-- Specification of a certified asynchronous sub-universe split `(w₁, w₂, H)`. -/
def ValidSplit {high : Bool} (w : DynWorld high)
    (res : DynWorld high × DynWorld high × Nat) : Prop :=
  merge res.1.eval res.2.1.eval = w.eval ∧
  res.1.clusters.length < w.clusters.length ∧
  res.2.1.clusters.length < w.clusters.length ∧
  ∀ dt ≤ res.2.2,
    evolve (rasterRule high) dt (merge res.1.eval res.2.1.eval) =
      merge (evolve (rasterRule high) dt res.1.eval) (evolve (rasterRule high) dt res.2.1.eval)

private theorem partition_layer_eval {α : Type} (xs : List α) (pred : α → Bool) (F : α → Config) :
    merge (PlanarIndex.layer (xs.partition pred).1 F)
          (PlanarIndex.layer (xs.partition pred).2 F) =
      PlanarIndex.layer xs F := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [merge,Bool.or_eq_true,PlanarIndex.layer_iff,List.partition_eq_filter_filter,List.mem_filter]
  constructor
  · rintro (⟨a,⟨ha,_⟩,hp⟩ | ⟨a,⟨ha,_⟩,hp⟩)
    · exact ⟨a,ha,hp⟩
    · exact ⟨a,ha,hp⟩
  · rintro ⟨a,ha,hp⟩
    cases hpr : pred a
    · exact Or.inr ⟨a,⟨ha,by simp [hpr]⟩,hp⟩
    · exact Or.inl ⟨a,⟨ha,hpr⟩,hp⟩

private theorem partition_length_sum {α : Type} (xs : List α) (pred : α → Bool) :
    (xs.partition pred).1.length + (xs.partition pred).2.length = xs.length := by
  induction xs with
  | nil => simp [List.partition_eq_filter_filter]
  | cons x rest ih =>
    simp only [List.partition_eq_filter_filter,List.filter_cons] at ih ⊢
    cases h : pred x <;> simp [h] <;> omega

/-- Try splitting `w` across a hyperplane along normal `(u, v)` at cluster cut `cut`,
    assigning carriers by the midpoint between the two cluster groups. -/
def trySplitNormal {high : Bool} (u v cut : Int) (w : DynWorld high) :
    Option (DynWorld high × DynWorld high × Nat) :=
  let (csL, csR) := w.clusters.partition fun m =>
    match maxPotList u v m.toList with
    | none => true
    | some a => decide (a ≤ cut)
  if csL.isEmpty || csR.isEmpty then none
  else
    let hiL := csL.foldl (fun acc m => optMaxInt acc (maxPotList u v m.toList)) none
    let loR := csR.foldl (fun acc m => optMinInt acc (minPotList u v m.toList)) none
    let carCut := match hiL, loR with
      | some a, some b => (a + b) / 2
      | _, _ => cut
    let (carL, carR) := w.carriers.partition fun c =>
      decide (dynPlacedMaxPot u v c ≤ carCut)
    let w₁ : DynWorld high := ⟨carL, csL⟩
    let w₂ : DynWorld high := ⟨carR, csR⟩
    let H := worldDirHorizon u v w₁ w₂
    if 0 < H then some (w₁, w₂, H) else none

theorem trySplitNormal_valid {high : Bool} (u v cut : Int) (w : DynWorld high)
    (res : DynWorld high × DynWorld high × Nat)
    (h : trySplitNormal u v cut w = some res) : ValidSplit w res := by
  unfold trySplitNormal at h
  dsimp only at h
  let pClust : Mask → Bool := fun m =>
    match maxPotList u v m.toList with
    | none => true
    | some a => decide (a ≤ cut)
  let csL := (w.clusters.partition pClust).1
  let csR := (w.clusters.partition pClust).2
  by_cases hempty : (csL.isEmpty || csR.isEmpty) = true
  · rw [if_pos hempty] at h; contradiction
  · rw [if_neg hempty] at h
    let hiL := csL.foldl (fun acc m => optMaxInt acc (maxPotList u v m.toList)) none
    let loR := csR.foldl (fun acc m => optMinInt acc (minPotList u v m.toList)) none
    let carCut := match hiL, loR with
      | some a, some b => (a + b) / 2
      | _, _ => cut
    let pCar : DynPlaced (rasterRule high) → Bool := fun c => decide (dynPlacedMaxPot u v c ≤ carCut)
    let carL := (w.carriers.partition pCar).1
    let carR := (w.carriers.partition pCar).2
    let w₁ : DynWorld high := ⟨carL, csL⟩
    let w₂ : DynWorld high := ⟨carR, csR⟩
    by_cases hH : 0 < worldDirHorizon u v w₁ w₂
    · rw [if_pos hH] at h
      injection h with hres
      subst hres
      have hneL : csL.length ≠ 0 := by
        intro hz
        have he : csL.isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr hz
        simp [he] at hempty
      have hneR : csR.length ≠ 0 := by
        intro hz
        have he : csR.isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr hz
        simp [he] at hempty
      have hsum : csL.length + csR.length = w.clusters.length :=
        partition_length_sum w.clusters pClust
      refine ⟨?_,by change csL.length < w.clusters.length; omega,
                 by change csR.length < w.clusters.length; omega,
                 fun dt hdt => worldDirHorizon_sound u v w₁ w₂ dt hdt⟩
      have hpc := partition_layer_eval w.clusters pClust maskConfig
      have hpk := partition_layer_eval w.carriers pCar (fun c => c.eval)
      funext p
      have h1 := congrFun hpc p
      have h2 := congrFun hpk p
      simp only [DynWorld.eval,merge] at h1 h2 ⊢
      rw [← h1,← h2]
      cases PlanarIndex.layer csL maskConfig p <;>
      cases PlanarIndex.layer csR maskConfig p <;>
      cases PlanarIndex.layer carL (fun c => c.eval) p <;>
      cases PlanarIndex.layer carR (fun c => c.eval) p <;> rfl
    · rw [if_neg hH] at h; contradiction

def pickBetterSplit {high : Bool}
    (a b : Option (DynWorld high × DynWorld high × Nat)) :
    Option (DynWorld high × DynWorld high × Nat) :=
  match a, b with
  | none, y => y
  | x, none => x
  | some s1, some s2 => if s2.2.2 > s1.2.2 then some s2 else some s1

private theorem pickBetterSplit_valid {high : Bool} (w : DynWorld high)
    (a b : Option (DynWorld high × DynWorld high × Nat))
    (ha : ∀ r, a = some r → ValidSplit w r)
    (hb : ∀ r, b = some r → ValidSplit w r) :
    ∀ r, pickBetterSplit a b = some r → ValidSplit w r := by
  intro r hr
  cases a with
  | none =>
    simp only [pickBetterSplit] at hr
    exact hb r hr
  | some s1 =>
    cases b with
    | none =>
      simp only [pickBetterSplit] at hr
      exact ha r hr
    | some s2 =>
      simp only [pickBetterSplit] at hr
      split at hr
      · injection hr with heq; subst heq; exact hb s2 rfl
      · injection hr with heq; subst heq; exact ha s1 rfl

/-- Scan all 16 canonical normals and cluster cut thresholds to find the
    sub-universe hyperplane split maximizing the certified decoupling horizon `H`. -/
def splitSubUniverse {high : Bool} (w : DynWorld high) :
    Option (DynWorld high × DynWorld high × Nat) :=
  if w.clusters.length < 2 then none
  else
    canonicalNormals.foldl (fun best d =>
      let cuts := w.clusters.filterMap fun m => maxPotList d.1 d.2 m.toList
      cuts.foldl (fun acc cut => pickBetterSplit acc (trySplitNormal d.1 d.2 cut w)) best) none

theorem splitSubUniverse_valid {high : Bool} (w : DynWorld high)
    (res : DynWorld high × DynWorld high × Nat)
    (h : splitSubUniverse w = some res) : ValidSplit w res := by
  have foldInner (u v : Int) (cuts : List Int) (acc : Option (DynWorld high × DynWorld high × Nat))
      (hacc : ∀ r, acc = some r → ValidSplit w r) :
      ∀ r, cuts.foldl (fun a cut => pickBetterSplit a (trySplitNormal u v cut w)) acc = some r →
        ValidSplit w r := by
    induction cuts generalizing acc with
    | nil => exact hacc
    | cons cut rest ih =>
      exact ih (pickBetterSplit acc (trySplitNormal u v cut w))
        (pickBetterSplit_valid w acc (trySplitNormal u v cut w) hacc (fun r hr => trySplitNormal_valid u v cut w r hr))
  have foldOuter (ns : List Point) (acc : Option (DynWorld high × DynWorld high × Nat))
      (hacc : ∀ r, acc = some r → ValidSplit w r) :
      ∀ r, ns.foldl (fun best d =>
        let cuts := w.clusters.filterMap fun m => maxPotList d.1 d.2 m.toList
        cuts.foldl (fun a cut => pickBetterSplit a (trySplitNormal d.1 d.2 cut w)) best) acc = some r →
        ValidSplit w r := by
    induction ns generalizing acc with
    | nil => exact hacc
    | cons d rest ih =>
      exact ih _ (foldInner d.1 d.2 _ acc hacc)
  unfold splitSubUniverse at h
  by_cases hlt : w.clusters.length < 2
  · rw [if_pos hlt] at h; contradiction
  · rw [if_neg hlt] at h
    exact foldOuter canonicalNormals none (fun _ h0 => by contradiction) res h

/-! ### Recursive asynchronous divide-and-conquer scheduler (`runTicks`) -/

/-- Run statistics tracked across an asynchronous dynamic scheduled evolution.
    Explicitly separates active evolution rule probes (`evolveProbes`) from
    online periodicity-discovery probes (`detectProbes`). -/
structure AsyncStats where
  evolveProbes : Nat
  detectProbes : Nat
  macroJumps : Nat
  ticksSkipped : Nat
  discoveries : Nat
  asyncSplits : Nat
  peakClusters : Nat
  deriving Repr

/-- Merge two evolved sub-universes back into a single `DynWorld`. -/
def DynWorld.union {high : Bool} (w₁ w₂ : DynWorld high) : DynWorld high :=
  ⟨w₁.carriers ++ w₂.carriers, w₁.clusters ++ w₂.clusters⟩

theorem DynWorld.union_eval {high : Bool} (w₁ w₂ : DynWorld high) :
    (w₁.union w₂).eval = merge w₁.eval w₂.eval := by
  unfold DynWorld.union DynWorld.eval
  rw [layer_append_async,layer_append_async]
  funext p
  simp only [merge]
  cases PlanarIndex.layer w₁.clusters maskConfig p <;>
  cases PlanarIndex.layer w₂.clusters maskConfig p <;>
  cases PlanarIndex.layer w₁.carriers (fun c => c.eval) p <;>
  cases PlanarIndex.layer w₂.carriers (fun c => c.eval) p <;> rfl

set_option linter.unusedVariables false in
/-- End-to-end recursive asynchronous divide-and-conquer tick scheduler:
    - When `w.clusters.length ≥ 2` and `splitSubUniverse` certifies a decoupling
      horizon `dt ≥ 8`, splits BEFORE online discovery (eliminating redundant
      scans across sub-universes) and recursively solves `w₁` and `w₂`
      asynchronously on independent local clocks for `dt` ticks, then merges
      and continues for `rem - dt`.
    - Zero hard-coded shape templates: discovers arbitrary-period carriers
      online via `discoverCarriers` on even cycles (`stepIdx % 2 == 0`), using
      a full `maxP` deep scan at `stepIdx == 0` and every 16 cycles (64 ticks)
      and a fast `≤ 14`-cell `min maxP 4` scan on intermediate even cycles.
    - Macro-jumps arbitrary `avail` ticks (no modulo-4 restriction) with 0
      unit probes whenever `clusters = []` and carriers are certified safe.
    - Otherwise steps active clusters by `k = min rem 4` ticks via `stepTicks`. -/
def DynWorld.runTicks (high : Bool) (maxP : Nat) :
    (rem : Nat) → Nat → DynWorld high → DynWorld high × AsyncStats
  | 0, _, w => (w, ⟨0, 0, 0, 0, 0, 0, w.clusters.length⟩)
  | rem + 1, stepIdx, w =>
    match splitSubUniverse w with
    | some (w₁, w₂, H) =>
      if hlen : w₁.clusters.length < w.clusters.length ∧ w₂.clusters.length < w.clusters.length then
        let dt := min (rem + 1) H
        if hdt : 8 ≤ dt then
          let (w₁', st₁) := DynWorld.runTicks high maxP dt 0 w₁
          let (w₂', st₂) := DynWorld.runTicks high maxP dt 0 w₂
          let wMerged := w₁'.union w₂'
          let (wEnd, stRest) := DynWorld.runTicks high maxP (rem + 1 - dt) 0 wMerged
          (wEnd, ⟨st₁.evolveProbes + st₂.evolveProbes + stRest.evolveProbes,
                  st₁.detectProbes + st₂.detectProbes + stRest.detectProbes,
                  st₁.macroJumps + st₂.macroJumps + stRest.macroJumps,
                  st₁.ticksSkipped + st₂.ticksSkipped + stRest.ticksSkipped,
                  st₁.discoveries + st₂.discoveries + stRest.discoveries,
                  1 + st₁.asyncSplits + st₂.asyncSplits + stRest.asyncSplits,
                  max w.clusters.length (max (st₁.peakClusters + st₂.peakClusters) stRest.peakClusters)⟩)
        else
          let doDisc := !w.clusters.isEmpty && (stepIdx % 2 == 0) && (stepIdx == 0 || 4 ≤ rem + 1)
          let deep := (stepIdx % 16 == 0)
          let disc := if doDisc then w.discoverCarriers maxP deep else (w, 0, 0)
          let w0 := disc.1
          let discCount := disc.2.1
          let dProbes := disc.2.2
          let curC := w0.clusters.length
          if w0.clusters.isEmpty then
            let avail := clampOpt (rem + 1) (dynAllPairsSafeTicks w0.carriers)
            if hpos : 0 < avail then
              let jumped := w0.macroJump avail
              let (wEnd, rest) := DynWorld.runTicks high maxP (rem + 1 - avail) 0 jumped
              (wEnd, ⟨rest.evolveProbes, dProbes + rest.detectProbes,
                      rest.macroJumps + 1, rest.ticksSkipped + avail,
                      discCount + rest.discoveries, rest.asyncSplits,
                      max curC rest.peakClusters⟩)
            else
              let k := min (rem + 1) 4
              let (wNext, eProbes) := w0.stepTicks k
              let (wEnd, rest) := DynWorld.runTicks high maxP (rem + 1 - k) (stepIdx + 1) wNext
              (wEnd, ⟨eProbes + rest.evolveProbes, dProbes + rest.detectProbes,
                      rest.macroJumps, rest.ticksSkipped,
                      discCount + rest.discoveries, rest.asyncSplits,
                      max (max curC wNext.clusters.length) rest.peakClusters⟩)
          else
            let k := min (rem + 1) 4
            let (wNext, eProbes) := w0.stepTicks k
            let (wEnd, rest) := DynWorld.runTicks high maxP (rem + 1 - k) (stepIdx + 1) wNext
            (wEnd, ⟨eProbes + rest.evolveProbes, dProbes + rest.detectProbes,
                    rest.macroJumps, rest.ticksSkipped,
                    discCount + rest.discoveries, rest.asyncSplits,
                    max (max curC wNext.clusters.length) rest.peakClusters⟩)
      else
        let k := min (rem + 1) 4
        let (wNext, eProbes) := w.stepTicks k
        let (wEnd, rest) := DynWorld.runTicks high maxP (rem + 1 - k) (stepIdx + 1) wNext
        (wEnd, ⟨eProbes + rest.evolveProbes, rest.detectProbes,
                rest.macroJumps, rest.ticksSkipped,
                rest.discoveries, rest.asyncSplits,
                max (max w.clusters.length wNext.clusters.length) rest.peakClusters⟩)
    | none =>
      let doDisc := !w.clusters.isEmpty && (stepIdx % 2 == 0) && (stepIdx == 0 || 4 ≤ rem + 1)
      let deep := (stepIdx % 16 == 0)
      let disc := if doDisc then w.discoverCarriers maxP deep else (w, 0, 0)
      let w0 := disc.1
      let discCount := disc.2.1
      let dProbes := disc.2.2
      let curC := w0.clusters.length
      if w0.clusters.isEmpty then
        let avail := clampOpt (rem + 1) (dynAllPairsSafeTicks w0.carriers)
        if hpos : 0 < avail then
          let jumped := w0.macroJump avail
          let (wEnd, rest) := DynWorld.runTicks high maxP (rem + 1 - avail) 0 jumped
          (wEnd, ⟨rest.evolveProbes, dProbes + rest.detectProbes,
                  rest.macroJumps + 1, rest.ticksSkipped + avail,
                  discCount + rest.discoveries, rest.asyncSplits,
                  max curC rest.peakClusters⟩)
        else
          let k := min (rem + 1) 4
          let (wNext, eProbes) := w0.stepTicks k
          let (wEnd, rest) := DynWorld.runTicks high maxP (rem + 1 - k) (stepIdx + 1) wNext
          (wEnd, ⟨eProbes + rest.evolveProbes, dProbes + rest.detectProbes,
                  rest.macroJumps, rest.ticksSkipped,
                  discCount + rest.discoveries, rest.asyncSplits,
                  max (max curC wNext.clusters.length) rest.peakClusters⟩)
      else
        let k := min (rem + 1) 4
        let (wNext, eProbes) := w0.stepTicks k
        let (wEnd, rest) := DynWorld.runTicks high maxP (rem + 1 - k) (stepIdx + 1) wNext
        (wEnd, ⟨eProbes + rest.evolveProbes, dProbes + rest.detectProbes,
                rest.macroJumps, rest.ticksSkipped,
                discCount + rest.discoveries, rest.asyncSplits,
                max (max curC wNext.clusters.length) rest.peakClusters⟩)
termination_by rem _ w => (rem, w.clusters.length)
decreasing_by
  all_goals simp_wf
  · by_cases hlt : min (rem + 1) H < rem + 1
    · exact Prod.Lex.left _ _ hlt
    · have heq : min (rem + 1) H = rem + 1 := by omega
      rw [heq]; exact Prod.Lex.right _ hlen.1
  · by_cases hlt : min (rem + 1) H < rem + 1
    · exact Prod.Lex.left _ _ hlt
    · have heq : min (rem + 1) H = rem + 1 := by omega
      rw [heq]; exact Prod.Lex.right _ hlen.2
  · exact Prod.Lex.left _ _ (by dsimp only [dt] at hdt; omega)
  · exact Prod.Lex.left _ _ (Nat.sub_lt (Nat.succ_pos rem) hpos)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (Nat.sub_lt (Nat.succ_pos rem) hpos)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

/-- End-to-end whole-plane exactness of the recursive asynchronous dynamic
    scheduler for EVERY target generation `rem : Nat` (no modulo-4 restriction). -/
theorem DynWorld.runTicks_exact (high : Bool) (maxP rem stepIdx : Nat) (w : DynWorld high) :
    (DynWorld.runTicks high maxP rem stepIdx w).1.eval = evolve (rasterRule high) rem w.eval := by
  induction rem using Nat.strongRecOn generalizing stepIdx w with
  | ind rem ihRem =>
    have go : ∀ n, ∀ (stepIdx : Nat) (w : DynWorld high), w.clusters.length = n →
        (DynWorld.runTicks high maxP rem stepIdx w).1.eval = evolve (rasterRule high) rem w.eval := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ihLen =>
        intro stepIdx w hlen
        cases rem with
        | zero =>
          simp [DynWorld.runTicks,evolve]
        | succ rem =>
          have discEval (doDisc deep : Bool) :
              (if doDisc then w.discoverCarriers maxP deep else (w, 0, 0)).1.eval = w.eval := by
            cases doDisc
            · rfl
            · exact w.discoverCarriers_eval maxP deep
          rw [DynWorld.runTicks]
          cases hsplit : splitSubUniverse w with
          | none =>
            dsimp only
            let doDisc := !w.clusters.isEmpty && (stepIdx % 2 == 0) && (stepIdx == 0 || 4 ≤ rem + 1)
            let deep := (stepIdx % 16 == 0)
            let w0 := (if doDisc then w.discoverCarriers maxP deep else (w, 0, 0)).1
            have hdisc : w0.eval = w.eval := discEval doDisc deep
            by_cases hempty : w0.clusters.isEmpty = true
            · rw [if_pos hempty]
              have hnil : w0.clusters = [] := List.isEmpty_iff.mp hempty
              let avail := clampOpt (rem + 1) (dynAllPairsSafeTicks w0.carriers)
              by_cases hpos : 0 < avail
              · rw [dif_pos hpos]
                dsimp only
                have hle : avail ≤ rem + 1 := clampOpt_le_cap (rem + 1) _
                have hsub := ihRem (rem + 1 - avail) (by omega) 0 (w0.macroJump avail)
                have hjump := w0.macroJump_exact avail hnil (clampOpt_leOpt (rem + 1) _)
                have hsum : avail + (rem + 1 - avail) = rem + 1 := by omega
                rw [hsub,hjump,← evolve_add,hdisc,hsum]
              · rw [dif_neg hpos]
                dsimp only
                let k := min (rem + 1) 4
                have hsub := ihRem (rem + 1 - k) (by omega) (stepIdx + 1) (w0.stepTicks k).1
                have hstep := w0.stepTicks_exact k
                have hsum : k + (rem + 1 - k) = rem + 1 := by omega
                rw [hsub,hstep,← evolve_add,hdisc,hsum]
            · rw [if_neg hempty]
              dsimp only
              let k := min (rem + 1) 4
              have hsub := ihRem (rem + 1 - k) (by omega) (stepIdx + 1) (w0.stepTicks k).1
              have hstep := w0.stepTicks_exact k
              have hsum : k + (rem + 1 - k) = rem + 1 := by omega
              rw [hsub,hstep,← evolve_add,hdisc,hsum]
          | some sp =>
            rcases sp with ⟨w₁,w₂,H⟩
            obtain ⟨hmerge,_,_,hdec⟩ := splitSubUniverse_valid w (w₁, w₂, H) hsplit
            dsimp only
            by_cases hclen : w₁.clusters.length < w.clusters.length ∧ w₂.clusters.length < w.clusters.length
            · rw [dif_pos hclen]
              let dt := min (rem + 1) H
              by_cases hdt : 8 ≤ dt
              · rw [dif_pos hdt]
                dsimp only
                have h1 : (DynWorld.runTicks high maxP dt 0 w₁).1.eval =
                    evolve (rasterRule high) dt w₁.eval := by
                  by_cases hlt : dt < rem + 1
                  · exact ihRem dt hlt 0 w₁
                  · have heq : dt = rem + 1 := by omega
                    rw [heq]
                    exact ihLen w₁.clusters.length (by omega) 0 w₁ rfl
                have h2 : (DynWorld.runTicks high maxP dt 0 w₂).1.eval =
                    evolve (rasterRule high) dt w₂.eval := by
                  by_cases hlt : dt < rem + 1
                  · exact ihRem dt hlt 0 w₂
                  · have heq : dt = rem + 1 := by omega
                    rw [heq]
                    exact ihLen w₂.clusters.length (by omega) 0 w₂ rfl
                have hrest := ihRem (rem + 1 - dt) (by omega) 0
                  ((DynWorld.runTicks high maxP dt 0 w₁).1.union (DynWorld.runTicks high maxP dt 0 w₂).1)
                have hunion := DynWorld.union_eval
                  (DynWorld.runTicks high maxP dt 0 w₁).1 (DynWorld.runTicks high maxP dt 0 w₂).1
                have hdtH : dt ≤ H := Nat.min_le_right _ _
                have hsum : dt + (rem + 1 - dt) = rem + 1 := by omega
                rw [hrest,hunion,h1,h2,← hdec dt hdtH,hmerge,← evolve_add,hsum]
              · rw [dif_neg hdt]
                let doDisc := !w.clusters.isEmpty && (stepIdx % 2 == 0) && (stepIdx == 0 || 4 ≤ rem + 1)
                let deep := (stepIdx % 16 == 0)
                let w0 := (if doDisc then w.discoverCarriers maxP deep else (w, 0, 0)).1
                have hdisc : w0.eval = w.eval := discEval doDisc deep
                by_cases hempty : w0.clusters.isEmpty = true
                · rw [if_pos hempty]
                  have hnil : w0.clusters = [] := List.isEmpty_iff.mp hempty
                  let avail := clampOpt (rem + 1) (dynAllPairsSafeTicks w0.carriers)
                  by_cases hpos : 0 < avail
                  · rw [dif_pos hpos]
                    dsimp only
                    have hle : avail ≤ rem + 1 := clampOpt_le_cap (rem + 1) _
                    have hsub := ihRem (rem + 1 - avail) (by omega) 0 (w0.macroJump avail)
                    have hjump := w0.macroJump_exact avail hnil (clampOpt_leOpt (rem + 1) _)
                    have hsum : avail + (rem + 1 - avail) = rem + 1 := by omega
                    rw [hsub,hjump,← evolve_add,hdisc,hsum]
                  · rw [dif_neg hpos]
                    dsimp only
                    let k := min (rem + 1) 4
                    have hsub := ihRem (rem + 1 - k) (by omega) (stepIdx + 1) (w0.stepTicks k).1
                    have hstep := w0.stepTicks_exact k
                    have hsum : k + (rem + 1 - k) = rem + 1 := by omega
                    rw [hsub,hstep,← evolve_add,hdisc,hsum]
                · rw [if_neg hempty]
                  dsimp only
                  let k := min (rem + 1) 4
                  have hsub := ihRem (rem + 1 - k) (by omega) (stepIdx + 1) (w0.stepTicks k).1
                  have hstep := w0.stepTicks_exact k
                  have hsum : k + (rem + 1 - k) = rem + 1 := by omega
                  rw [hsub,hstep,← evolve_add,hdisc,hsum]
            · rw [dif_neg hclen]
              dsimp only
              let k := min (rem + 1) 4
              have hsub := ihRem (rem + 1 - k) (by omega) (stepIdx + 1) (w.stepTicks k).1
              have hstep := w.stepTicks_exact k
              have hsum : k + (rem + 1 - k) = rem + 1 := by omega
              rw [hsub,hstep,← evolve_add,hsum]
    exact go w.clusters.length stepIdx w rfl

/-- Zero-probe (0 evolve probes AND 0 detect probes) macro-jump guarantee for
    any quiet `DynWorld` over any arbitrary tick horizon `T : Nat`. -/
theorem DynWorld.runTicks_quiet_zero_probes (high : Bool) (maxP T stepIdx : Nat)
    (w : DynWorld high)
    (empty : w.clusters = [])
    (safe : leOpt T (dynAllPairsSafeTicks w.carriers)) :
    (DynWorld.runTicks high maxP T stepIdx w).2.evolveProbes = 0 ∧
      (DynWorld.runTicks high maxP T stepIdx w).2.detectProbes = 0 ∧
      (DynWorld.runTicks high maxP T stepIdx w).2.macroJumps ≤ 1 := by
  cases T with
  | zero => simp [DynWorld.runTicks]
  | succ rem =>
    have hempty : w.clusters.isEmpty = true := by simp [empty]
    have hsplitNone : splitSubUniverse w = none := by
      simp [splitSubUniverse,empty]
    have havail : clampOpt (rem + 1) (dynAllPairsSafeTicks w.carriers) = rem + 1 := by
      cases h : dynAllPairsSafeTicks w.carriers with
      | none => rfl
      | some n =>
        rw [h] at safe
        simp only [leOpt] at safe
        simp only [clampOpt]
        omega
    rw [DynWorld.runTicks]
    simp only [hsplitNone,hempty,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,
      ite_true,havail,Nat.succ_pos,dif_pos,Nat.sub_self,DynWorld.runTicks]
    exact ⟨trivial,trivial,Nat.le_refl 1⟩

/-! ### Infinite-horizon asymptotic fate & universal `PlanarResidual` bridge -/

/-- Infinite-horizon asymptotic fate certificate (NO modulo-4 restriction!):
    once `runTicks high maxP N 0 w` settles to `clusters = []` with
    `dynAllPairsSafeTicks = none`, we obtain an exact closed-form whole-plane
    evolution law for EVERY future tick `dt ∈ ℕ` to infinity — across arbitrary
    mixed periods discovered with zero hard-coded templates. -/
theorem DynWorld.settled_forever (high : Bool) (maxP N : Nat) (w : DynWorld high)
    (hEmpty : (DynWorld.runTicks high maxP N 0 w).1.clusters = [])
    (hForever : dynAllPairsSafeTicks (DynWorld.runTicks high maxP N 0 w).1.carriers = none) :
    ∀ dt : Nat,
      evolve (rasterRule high) (N + dt) w.eval =
        PlanarIndex.layer ((DynWorld.runTicks high maxP N 0 w).1.carriers.map (·.jumpTicks dt))
          (fun c => c.eval) := by
  intro dt
  let wN := (DynWorld.runTicks high maxP N 0 w).1
  have hN : wN.eval = evolve (rasterRule high) N w.eval :=
    DynWorld.runTicks_exact high maxP N 0 w
  have hsafe : leOpt dt (dynAllPairsSafeTicks wN.carriers) := by
    rw [hForever]; trivial
  have hjump := wN.macroJump_exact dt hEmpty hsafe
  have hmergeNil (X : Config) : merge (PlanarIndex.layer ([] : List Mask) maskConfig) X = X := by
    funext p; simp [PlanarIndex.layer,merge]
  rw [DynWorld.eval,DynWorld.macroJump,hmergeNil] at hjump
  rw [evolve_add,← hN,← hjump]

/-- Universal bridge to `PlanarResidual`: any stabilized `DynWorld` yields a
    zero-defect `CertifiedTile` on EVERY post-settlement adaptive `Mesh` with
    ARBITRARY step durations `stepDur : Nat → Nat` (lifting Round 3's
    `4 * cycleStep n` restriction completely!). -/
def DynWorld.settledCertifiedTile (high : Bool) (maxP N : Nat) (w : DynWorld high)
    (hEmpty : (DynWorld.runTicks high maxP N 0 w).1.clusters = [])
    (hForever : dynAllPairsSafeTicks (DynWorld.runTicks high maxP N 0 w).1.carriers = none)
    (stepDur : Nat → Nat) :
    CertifiedTile ⟨rasterRule high, stepDur⟩ where
  trace := fun z =>
    let dt := (Mesh.mk (rasterRule high) stepDur).time z.1
    PlanarIndex.layer ((DynWorld.runTicks high maxP N 0 w).1.carriers.map (·.jumpTicks dt))
      (fun c => c.eval) z.2
  defects := fun _ => maskEmpty
  exact := by
    have hlayer (k : Nat) :
        CVLab.layer (fun z =>
          let dt := (Mesh.mk (rasterRule high) stepDur).time z.1
          PlanarIndex.layer ((DynWorld.runTicks high maxP N 0 w).1.carriers.map (·.jumpTicks dt))
            (fun c => c.eval) z.2) k =
        evolve (rasterRule high) (N + (Mesh.mk (rasterRule high) stepDur).time k) w.eval :=
      (DynWorld.settled_forever high maxP N w hEmpty hForever
        ((Mesh.mk (rasterRule high) stepDur).time k)).symm
    intro n p
    have hfire : (Mesh.mk (rasterRule high) stepDur).fire n
        (CVLab.layer (fun z =>
          let dt := (Mesh.mk (rasterRule high) stepDur).time z.1
          PlanarIndex.layer ((DynWorld.runTicks high maxP N 0 w).1.carriers.map (·.jumpTicks dt))
            (fun c => c.eval) z.2) n) p =
        CVLab.layer (fun z =>
          let dt := (Mesh.mk (rasterRule high) stepDur).time z.1
          PlanarIndex.layer ((DynWorld.runTicks high maxP N 0 w).1.carriers.map (·.jumpTicks dt))
            (fun c => c.eval) z.2) (n + 1) p := by
      rw [hlayer n,hlayer (n + 1),Mesh.fire,← evolve_add]
      have hsum : N + (Mesh.mk (rasterRule high) stepDur).time n + stepDur n =
          N + (Mesh.mk (rasterRule high) stepDur).time (n + 1) := by
        change N + (Mesh.mk (rasterRule high) stepDur).time n + stepDur n =
          N + ((Mesh.mk (rasterRule high) stepDur).time n + stepDur n)
        omega
      rw [hsum]
    simp [mem_maskEmpty,defect,hfire,CVLab.layer]

/-- Convenience entry point: start directly from a raw `Mask`, split it into
    initial decoupled clusters via `coalesceClustersK 4 (splitComponents m)`,
    and run `runTicks high maxP T 0`. -/
def DynWorld.fromMask (high : Bool) (m : Mask) : DynWorld high :=
  ⟨[], coalesceClustersK 4 (splitComponents m)⟩

theorem DynWorld.eval_fromMask (high : Bool) (m : Mask) :
    (DynWorld.fromMask high m).eval = maskConfig m := by
  unfold DynWorld.fromMask DynWorld.eval
  rw [coalesceClustersK_eval,splitComponents_eval]
  funext p; simp [PlanarIndex.layer,merge]

def DynWorld.runMask (high : Bool) (maxP T : Nat) (m : Mask) :
    DynWorld high × AsyncStats :=
  DynWorld.runTicks high maxP T 0 (DynWorld.fromMask high m)

theorem DynWorld.runMask_exact (high : Bool) (maxP T : Nat) (m : Mask) :
    maskConfig (DynWorld.runMask high maxP T m).1.toMask =
      evolve (rasterRule high) T (maskConfig m) := by
  unfold DynWorld.runMask
  rw [DynWorld.eval_toMask,DynWorld.runTicks_exact,DynWorld.eval_fromMask]

end CVLab.PlanarSchedule
