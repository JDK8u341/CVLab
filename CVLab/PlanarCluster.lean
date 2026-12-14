import CVLab.PlanarSymmetry

namespace CVLab.PlanarSchedule

open PlanarSupport PlanarRaster PlanarIndex PlanarResidual

/-! ### Multi-cluster spatial decomposition, batch component extraction, and
        forever-stability certificates

Extends `PlanarScheduler` from a single monolithic `active : Mask` and 7 fixed
templates to:
- `ClusterWorld := { carriers : List SymPlaced, clusters : List Mask }`,
  maintaining arbitrarily many mutually decoupled sparse active clusters
  certified pairwise via `maskSafeJump` (breaking the single-active convex-hull
  barrier for interior carriers and multi-source chaos),
- exact Chebyshev-2 connected-component splitting (`splitComponents`) paired
  with O(log |table|) $D_4 \times \text{phase}$ canonical shape matching
  (`matchComponent`) and simultaneous batch extraction (`extractAll`),
- end-to-end whole-plane soundness (`ClusterWorld.runCycles_exact`,
  `ClusterWorld.run_exact`), zero-probe quiet jump guarantee, and an infinite-time
  asymptotic stability theorem (`ClusterWorld.settled_forever`) plus direct
  bridge to `PlanarResidual.CertifiedTile` (`ClusterWorld.settledCertifiedTile`).
-/

/-! ### O(1) symmetric carrier kinematics & cluster envelopes -/

/-- Exact pairwise safe cycle horizon between two `SymPlaced` carriers using
    their O(1) pure-integer bounding boxes and velocities. -/
def symPairSafeCycles (a b : SymPlaced) : Option Nat :=
  let amin := a.kind.boxMin
  let amax := a.kind.boxMax
  let av := a.kind.vel
  let bmin := b.kind.boxMin
  let bmax := b.kind.boxMax
  let bv := b.kind.vel
  let xr := marginSafeCycles ((b.origin.1 + bmin.1) - (a.origin.1 + amax.1) - 2) (bv.1 - av.1)
  let xl := marginSafeCycles ((a.origin.1 + amin.1) - (b.origin.1 + bmax.1) - 2) (av.1 - bv.1)
  let ya := marginSafeCycles ((b.origin.2 + bmin.2) - (a.origin.2 + amax.2) - 2) (bv.2 - av.2)
  let yb := marginSafeCycles ((a.origin.2 + amin.2) - (b.origin.2 + bmax.2) - 2) (av.2 - bv.2)
  maxOpt (maxOpt xr xl) (maxOpt ya yb)

theorem symPairSafeCycles_sound (high : Bool) (a b : SymPlaced) (Q : Nat)
    (safe : leOpt Q (symPairSafeCycles a b)) (t : Nat) (lt : t < 4 * Q) :
    Apart (evolve (rasterRule high) t (a.eval high))
      (evolve (rasterRule high) t (b.eval high)) := by
  have hlt : ltOpt (t / 4) (symPairSafeCycles a b) :=
    ltOpt_of_lt_leOpt (by omega) safe
  unfold symPairSafeCycles at hlt
  simp only [ltOpt_maxOpt_iff] at hlt
  intro p q hp hq near
  have ha := (a.kind.carrier high).box_bound a.origin t p hp
  have hb := (b.kind.carrier high).box_bound b.origin t q hq
  rw [SymKind.period_eq_four,SymKind.vel_eq,SymKind.boxMin_eq,SymKind.boxMax_eq] at ha hb
  rcases hlt with (h | h) | (h | h)
  · have hm := marginSafeCycles_sound _ _ _ h
    rw [Int.mul_sub] at hm; omega
  · have hm := marginSafeCycles_sound _ _ _ h
    rw [Int.mul_sub] at hm; omega
  · have hm := marginSafeCycles_sound _ _ _ h
    rw [Int.mul_sub] at hm; omega
  · have hm := marginSafeCycles_sound _ _ _ h
    rw [Int.mul_sub] at hm; omega

def symAllPairsSafeCycles : List SymPlaced → Option Nat
  | [] => none
  | c :: rest =>
    minOpt (rest.foldl (fun acc d => minOpt acc (symPairSafeCycles c d)) none)
           (symAllPairsSafeCycles rest)

private theorem foldl_minOpt_leOpt' {α : Type} (xs : List α) (f : α → Option Nat)
    (Q : Nat) (acc : Option Nat) :
    leOpt Q (xs.foldl (fun a x => minOpt a (f x)) acc) ↔
      leOpt Q acc ∧ ∀ x ∈ xs, leOpt Q (f x) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons,ih,leOpt_minOpt_iff,List.mem_cons,forall_eq_or_imp]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩, fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem symAllPairs_evolve (high : Bool) (cs : List SymPlaced) (Q : Nat)
    (safe : leOpt Q (symAllPairsSafeCycles cs)) (t : Nat) (le : t ≤ 4 * Q) :
    evolve (rasterRule high) t (PlanarIndex.layer cs (fun c => c.eval high)) =
      PlanarIndex.layer cs (fun c => evolve (rasterRule high) t (c.eval high)) := by
  induction cs generalizing t with
  | nil =>
    exact steady _ emptyConfig (step_empty _ (quiet high)) t
  | cons c rest ih =>
    simp only [symAllPairsSafeCycles,leOpt_minOpt_iff,foldl_minOpt_leOpt'] at safe
    obtain ⟨⟨_,hpairs⟩,hrest⟩ := safe
    change evolve (rasterRule high) t (merge (c.eval high) (PlanarIndex.layer rest (fun d => d.eval high))) =
      merge (evolve (rasterRule high) t (c.eval high))
        (PlanarIndex.layer rest (fun d => evolve (rasterRule high) t (d.eval high)))
    rw [merge_evolve _ (quiet high),ih hrest t le]
    intro s hs
    rw [ih hrest s (by omega)]
    intro p q hp hq
    obtain ⟨d,hd,hdp⟩ := (PlanarIndex.layer_iff ..).mp hq
    exact symPairSafeCycles_sound high c d Q (hpairs d hd) s (by omega) p q hp hdp

theorem symAllPairs_jump_exact (high : Bool) (cs : List SymPlaced) (Q : Nat)
    (safe : leOpt Q (symAllPairsSafeCycles cs)) :
    evolve (rasterRule high) (4 * Q) (PlanarIndex.layer cs (fun c => c.eval high)) =
      PlanarIndex.layer (cs.map (·.jumpCycles Q)) (fun c => c.eval high) := by
  rw [symAllPairs_evolve high cs Q safe (4 * Q) (Nat.le_refl _)]
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [PlanarIndex.layer_iff,List.mem_map]
  constructor
  · rintro ⟨c,hc,hit⟩
    rw [SymPlaced.eval_jumpCycles] at hit
    exact ⟨c.jumpCycles Q,⟨c,hc,rfl⟩,hit⟩
  · rintro ⟨_,⟨c,hc,rfl⟩,hit⟩
    rw [← SymPlaced.eval_jumpCycles] at hit
    exact ⟨c,hc,hit⟩

/-- Precomputed 16-normal directional potential envelope of a single active cluster. -/
abbrev Envelope := List (Int × Int × Int)

def clusterEnvelope (act : Mask) : Envelope :=
  let pts := act.toList
  canonicalNormals.filterMap fun d =>
    (maxPotList d.1 d.2 pts).map fun a => (d.1, d.2, a)

private theorem maskConfig_false_of_not_mem {m : Mask} {p : Point} (h : p ∉ m) :
    maskConfig m p = false := Bool.eq_false_iff.mpr h

theorem clusterEnvelope_sound (act : Mask) (u v a : Int)
    (h : (u, v, a) ∈ clusterEnvelope act) : SignedBelow u v a (maskConfig act) := by
  unfold clusterEnvelope at h
  rw [List.mem_filterMap] at h
  obtain ⟨d,_,hd⟩ := h
  cases hmax : maxPotList d.1 d.2 act.toList with
  | none => rw [hmax] at hd; simp at hd
  | some m =>
    rw [hmax] at hd
    simp only [Option.map,Option.some.injEq,Prod.mk.injEq] at hd
    obtain ⟨rfl,rfl,rfl⟩ := hd
    intro p hp
    exact maxPotList_sound d.1 d.2 act.toList m hmax p (Std.TreeSet.mem_toList.mpr hp)

theorem clusterEnvelope_empty_config (act : Mask) (h : (clusterEnvelope act).isEmpty = true) :
    maskConfig act = emptyConfig := by
  have hnil : clusterEnvelope act = [] := List.isEmpty_iff.mp h
  have h10 : (1, 0) ∈ canonicalNormals := by decide
  cases hlist : act.toList with
  | nil =>
    funext p
    apply Bool.eq_false_iff.mpr
    intro hp
    have mem := Std.TreeSet.mem_toList.mpr hp
    rw [hlist] at mem
    simp at mem
  | cons hd tl =>
    cases hmax : maxPotList 1 0 (hd :: tl) with
    | none =>
      simp only [maxPotList] at hmax
      split at hmax <;> contradiction
    | some a =>
      have hmem : (1, 0, a) ∈ clusterEnvelope act := by
        unfold clusterEnvelope
        rw [List.mem_filterMap]
        refine ⟨(1, 0),h10,?_⟩
        rw [hlist,hmax]
        rfl
      rw [hnil] at hmem
      simp at hmem

def envDirCycles (u v a : Int) (c : SymPlaced) : Option Nat :=
  let b0 := u * c.origin.1 + v * c.origin.2 + Carrier.minCorner u v c.kind.boxMin c.kind.boxMax
  let g0 := b0 - a - dirBudget u v 3 - 2 * (dirP u v + dirQ u v)
  let dv := (u * c.kind.vel.1 + v * c.kind.vel.2) - 2 * two (dirP u v) (dirQ u v)
  marginSafeCycles g0 dv

theorem envDirCycles_sound (high : Bool) (act : Mask) (u v a : Int)
    (hBelow : SignedBelow u v a (maskConfig act)) (c : SymPlaced) (Q : Nat)
    (safe : leOpt Q (envDirCycles u v a c)) (t : Nat) (lt : t < 4 * Q) :
    Apart (evolve (rasterRule high) t (maskConfig act))
      (evolve (rasterRule high) t (c.eval high)) := by
  unfold envDirCycles at safe
  have hlt := ltOpt_of_lt_leOpt (show t / 4 < Q by omega) safe
  have hm := marginSafeCycles_sound _ _ (t / 4) hlt
  have hbud : dirBudget u v t = ((t / 4 : Nat) : Int) * (2 * two (dirP u v) (dirQ u v)) +
      dirBudget u v (t % 4) := by
    unfold dirBudget budget
    have hd : t / 2 = 2 * (t / 4) + (t % 4) / 2 := by omega
    have hmod : t % 2 = (t % 4) % 2 := by omega
    rw [hd,hmod,Int.natCast_add,Int.natCast_mul,Int.add_mul]
    have hassoc : ((2 : Nat) : Int) * ((t / 4 : Nat) : Int) * two (dirP u v) (dirQ u v) =
        ((t / 4 : Nat) : Int) * (2 * two (dirP u v) (dirQ u v)) := by
      change (2 : Int) * ((t / 4 : Nat) : Int) * two (dirP u v) (dirQ u v) = _
      rw [Int.mul_comm (2 : Int) _,Int.mul_assoc]
    rw [hassoc]
    omega
  have hmono : dirBudget u v (t % 4) ≤ dirBudget u v 3 := dirBudget_mono u v (by omega)
  have hC := (c.kind.carrier high).signed_above c.origin u v t
  rw [SymKind.period_eq_four,SymKind.vel_eq,SymKind.boxMin_eq,SymKind.boxMax_eq] at hC
  rw [Int.mul_sub] at hm
  exact directional_apart
    (signed_below_bound (rasterRule high) (rasterRule_supported high) u v a (maskConfig act) hBelow t)
    hC (by omega)

def envCarrierSafeCycles (env : Envelope) (c : SymPlaced) : Option Nat :=
  if env.isEmpty then none
  else env.foldl (fun best e => maxOpt best (envDirCycles e.1 e.2.1 e.2.2 c)) (some 0)

theorem envCarrierSafeCycles_sound (high : Bool) (act : Mask) (c : SymPlaced) (Q : Nat)
    (safe : leOpt Q (envCarrierSafeCycles (clusterEnvelope act) c)) (t : Nat) (lt : t < 4 * Q) :
    Apart (evolve (rasterRule high) t (maskConfig act))
      (evolve (rasterRule high) t (c.eval high)) := by
  unfold envCarrierSafeCycles at safe
  by_cases hempty : (clusterEnvelope act).isEmpty = true
  · have emptyAct := clusterEnvelope_empty_config act hempty
    rw [emptyAct,steady _ emptyConfig (step_empty _ (quiet high))]
    intro p q hp _
    simp [emptyConfig] at hp
  · rw [if_neg hempty] at safe
    have hlt := ltOpt_of_lt_leOpt (show t / 4 < Q by omega) safe
    have foldMem : ∀ (es : Envelope) (acc : Option Nat),
        ltOpt (t / 4) (es.foldl (fun best e => maxOpt best (envDirCycles e.1 e.2.1 e.2.2 c)) acc) →
        ltOpt (t / 4) acc ∨ ∃ e ∈ es, ltOpt (t / 4) (envDirCycles e.1 e.2.1 e.2.2 c) := by
      intro es
      induction es with
      | nil => intro acc h; exact Or.inl h
      | cons e rest ih =>
        intro acc h
        rcases ih (maxOpt acc (envDirCycles e.1 e.2.1 e.2.2 c)) h with h1 | ⟨e',he',h2⟩
        · rcases ltOpt_maxOpt_iff.mp h1 with ha | hd
          · exact Or.inl ha
          · exact Or.inr ⟨e,List.mem_cons_self,hd⟩
        · exact Or.inr ⟨e',List.mem_cons_of_mem _ he',h2⟩
    rcases foldMem (clusterEnvelope act) (some 0) hlt with h0 | ⟨⟨u,v,a⟩,he,hd⟩
    · simp [ltOpt] at h0
    · have le1 : leOpt (t / 4 + 1) (envDirCycles u v a c) := by
        cases hval : envDirCycles u v a c with
        | none => trivial
        | some n => rw [hval] at hd; simp [ltOpt] at hd; simp [leOpt]; omega
      exact envDirCycles_sound high act u v a (clusterEnvelope_sound act u v a he) c (t / 4 + 1) le1 t (by omega)

/-! ### Exact Chebyshev-2 connected component splitting -/

def cheb2Offsets : List Point :=
  [-2, -1, 0, 1, 2].flatMap fun dx =>
    [-2, -1, 0, 1, 2].map fun dy => (dx, dy)

private def floodNeighbors (p : Point) (st : Mask × Mask × List Point) (d : Point) :
    Mask × Mask × List Point :=
  let nb := add p d
  if st.1.contains nb then (st.1.erase nb, st.2.1.insert nb, nb :: st.2.2) else st

private def floodStep (ds : List Point) : Nat → Mask → Mask → List Point → Mask × Mask
  | 0, rem, comp, _ => (comp, rem)
  | _ + 1, rem, comp, [] => (comp, rem)
  | fuel + 1, rem, comp, p :: rest =>
    let st' := ds.foldl (floodNeighbors p) (rem, comp, rest)
    floodStep ds fuel st'.1 st'.2.1 st'.2.2

private theorem floodStep_union (ds : List Point) (fuel : Nat) (rem comp : Mask)
    (queue : List Point) (z : Point) :
    (z ∈ (floodStep ds fuel rem comp queue).1 ∨ z ∈ (floodStep ds fuel rem comp queue).2) ↔
      (z ∈ comp ∨ z ∈ rem) := by
  have foldUnion (p : Point) (os : List Point) (r c : Mask) (q : List Point) :
      (z ∈ (os.foldl (floodNeighbors p) (r, c, q)).2.1 ∨
       z ∈ (os.foldl (floodNeighbors p) (r, c, q)).1) ↔ (z ∈ c ∨ z ∈ r) := by
    induction os generalizing r c q with
    | nil => rfl
    | cons d rest ih =>
      simp only [List.foldl_cons,floodNeighbors]
      by_cases hmem : r.contains (add p d) = true
      · rw [if_pos hmem]
        rw [ih]
        have hnb : add p d ∈ r := hmem
        simp only [Std.TreeSet.mem_insert,Std.TreeSet.mem_erase,beq_iff_eq]
        by_cases heq : z = add p d
        · subst heq; simp [hnb]
        · have hne : add p d ≠ z := fun h => heq h.symm
          simp [heq,hne]
      · rw [if_neg hmem]
        exact ih r c q
  induction fuel generalizing rem comp queue with
  | zero => rfl
  | succ fuel ih =>
    cases queue with
    | nil => rfl
    | cons p rest =>
      let st' := ds.foldl (floodNeighbors p) (rem, comp, rest)
      change (z ∈ (floodStep ds fuel st'.1 st'.2.1 st'.2.2).1 ∨
              z ∈ (floodStep ds fuel st'.1 st'.2.1 st'.2.2).2) ↔ (z ∈ comp ∨ z ∈ rem)
      exact (ih st'.1 st'.2.1 st'.2.2).trans (foldUnion p ds rem comp rest)

private def splitLoop : Nat → Mask → List Mask
  | 0, rem => if rem.isEmpty then [] else [rem]
  | fuel + 1, rem =>
    match rem.min? with
    | none => if rem.isEmpty then [] else [rem]
    | some seed =>
      if rem.contains seed then
        let rem0 := rem.erase seed
        let comp0 := maskEmpty.insert seed
        let (comp, rem1) := floodStep cheb2Offsets (rem0.size + 1) rem0 comp0 [seed]
        comp :: splitLoop fuel rem1
      else
        if rem.isEmpty then [] else [rem]

/-- Partition a finite `Mask` into Chebyshev-2 connected components whose union
    identically equals the original mask. -/
def splitComponents (s : Mask) : List Mask :=
  splitLoop s.size s

theorem splitComponents_eval (s : Mask) :
    PlanarIndex.layer (splitComponents s) maskConfig = maskConfig s := by
  have loopEval (fuel : Nat) (rem : Mask) :
      PlanarIndex.layer (splitLoop fuel rem) maskConfig = maskConfig rem := by
    induction fuel generalizing rem with
    | zero =>
      unfold splitLoop
      by_cases hempty : rem.isEmpty = true
      · rw [if_pos hempty]
        funext z
        have hno : z ∉ rem := Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty z
        simp [PlanarIndex.layer,maskConfig_false_of_not_mem hno]
      · rw [if_neg hempty]
        funext z
        simp [PlanarIndex.layer]
    | succ fuel ih =>
      unfold splitLoop
      cases hmin : rem.min? with
      | none =>
        dsimp only
        by_cases hempty : rem.isEmpty = true
        · rw [if_pos hempty]
          funext z
          have hno : z ∉ rem := Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty z
          simp [PlanarIndex.layer,maskConfig_false_of_not_mem hno]
        · rw [if_neg hempty]
          funext z; simp [PlanarIndex.layer]
      | some seed =>
        dsimp only
        by_cases hcont : rem.contains seed = true
        · rw [if_pos hcont]
          funext z
          apply Bool.eq_iff_iff.mpr
          have htail := congrFun (ih (floodStep cheb2Offsets ((rem.erase seed).size + 1) (rem.erase seed) (maskEmpty.insert seed) [seed]).2) z
          simp only [PlanarIndex.layer] at htail ⊢
          simp only [List.any_cons,Bool.or_eq_true]
          rw [htail]
          change (z ∈ (floodStep cheb2Offsets ((rem.erase seed).size + 1) (rem.erase seed) (maskEmpty.insert seed) [seed]).1 ∨
                  z ∈ (floodStep cheb2Offsets ((rem.erase seed).size + 1) (rem.erase seed) (maskEmpty.insert seed) [seed]).2) ↔
            z ∈ rem
          rw [floodStep_union]
          simp only [Std.TreeSet.mem_insert,Std.TreeSet.mem_erase,beq_iff_eq,mem_maskEmpty,or_false]
          have hseed : seed ∈ rem := hcont
          by_cases heq : z = seed
          · subst heq; simp [hseed]
          · have hne : seed ≠ z := fun h => heq h.symm
            simp [heq,hne]
        · rw [if_neg hcont]
          by_cases hempty : rem.isEmpty = true
          · rw [if_pos hempty]
            funext z
            have hno : z ∉ rem := Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty z
            simp [PlanarIndex.layer,maskConfig_false_of_not_mem hno]
          · rw [if_neg hempty]
            funext z; simp [PlanarIndex.layer]
  exact loopEval s.size s

/-! ### Multi-cluster world state, decoupling, batch extraction, and scheduler -/

/-- Multi-cluster compositional world state: fast-forwardable symmetric period-4
    carriers plus a list of mutually decoupled sparse active clusters. -/
structure ClusterWorld where
  carriers : List SymPlaced
  clusters : List Mask

def ClusterWorld.eval (high : Bool) (w : ClusterWorld) : Config :=
  merge (PlanarIndex.layer w.clusters maskConfig)
        (PlanarIndex.layer w.carriers (fun c => c.eval high))

def ClusterWorld.toMask (high : Bool) (w : ClusterWorld) : Mask :=
  let mClusters := w.clusters.foldl maskUnion maskEmpty
  w.carriers.foldl (fun acc c => maskUnion acc (c.cells high)) mClusters

private theorem foldl_maskUnion_eval (ms : List Mask) (acc : Mask) :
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

theorem ClusterWorld.eval_toMask (high : Bool) (w : ClusterWorld) :
    maskConfig (w.toMask high) = w.eval high := by
  have foldCarriers (cs : List SymPlaced) (acc : Mask) :
      maskConfig (cs.foldl (fun a c => maskUnion a (c.cells high)) acc) =
        merge (maskConfig acc) (PlanarIndex.layer cs (fun c => c.eval high)) := by
    induction cs generalizing acc with
    | nil => funext p; simp [PlanarIndex.layer,merge]
    | cons c rest ih =>
      rw [List.foldl_cons,ih]
      funext p
      apply Bool.eq_iff_iff.mpr
      simp only [merge,maskConfig,PlanarIndex.layer,List.any_cons,Bool.or_eq_true]
      change (p ∈ maskUnion acc (c.cells high) ∨ PlanarIndex.layer rest (fun d => d.eval high) p = true) ↔
        (p ∈ acc ∨ (c.eval high p = true ∨ PlanarIndex.layer rest (fun d => d.eval high) p = true))
      rw [mem_maskUnion,SymPlaced.mem_cells]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
             fun h => by rcases h with h | (h | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
  unfold ClusterWorld.toMask ClusterWorld.eval
  rw [foldCarriers,foldl_maskUnion_eval]
  funext p
  simp [merge,maskConfig_false_of_not_mem (mem_maskEmpty (p := p))]

/-- All pairs of active clusters are certified decoupled for at least 1 cycle (4 ticks)
    by the 16-normal `PlanarSupport` directional horizon `maskSafeJump`. -/
def clustersPairSafe : List Mask → Bool
  | [] => true
  | m :: rest =>
    rest.all (fun r => decide (4 ≤ maskSafeJump m r)) && clustersPairSafe rest

theorem clusters_evolve_four (high : Bool) (ms : List Mask) (safe : clustersPairSafe ms = true)
    (t : Nat) (le : t ≤ 4) :
    evolve (rasterRule high) t (PlanarIndex.layer ms maskConfig) =
      PlanarIndex.layer ms (fun m => evolve (rasterRule high) t (maskConfig m)) := by
  induction ms generalizing t with
  | nil =>
    exact steady _ emptyConfig (step_empty _ (quiet high)) t
  | cons m rest ih =>
    simp only [clustersPairSafe,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at safe
    obtain ⟨hhead,hrest⟩ := safe
    change evolve (rasterRule high) t (merge (maskConfig m) (PlanarIndex.layer rest maskConfig)) =
      merge (evolve (rasterRule high) t (maskConfig m))
        (PlanarIndex.layer rest (fun r => evolve (rasterRule high) t (maskConfig r)))
    rw [merge_evolve _ (quiet high),ih hrest t le]
    intro s hs
    rw [ih hrest s (by omega)]
    intro p q hp hq
    obtain ⟨r,hr,hrp⟩ := (PlanarIndex.layer_iff ..).mp hq
    exact (maskSafeJump_sound (rasterRule high) (rasterRule_supported high) m r 4 (hhead r hr)).1 s (by omega) p q hp hrp

/-- Check whether `carriers` and `clusters` are completely safe for 1 full cycle:
    clusters pairwise `maskSafeJump ≥ 4`, each carrier safe against every cluster
    individually (per-cluster envelope), and carriers pairwise safe. -/
def allClustersSafeOneCycle (cs : List SymPlaced) (ms : List Mask) : Bool :=
  let envs := ms.map clusterEnvelope
  clustersPairSafe ms &&
    (cs.all fun c => envs.all fun env => !(envCarrierSafeCycles env c == some 0)) &&
    !(symAllPairsSafeCycles cs == some 0)

/-- Insert a mask `m` into a cluster list `ms`, merging `m` ONLY with clusters
    within `maskSafeJump < 4` and keeping all distant clusters separate. -/
def insertCluster (m : Mask) (ms : List Mask) : List Mask :=
  if m.isEmpty then ms
  else
    let (close, far) := ms.partition fun r => maskSafeJump m r < 4
    let merged := close.foldl maskUnion m
    merged :: far

private theorem insertCluster_eval (m : Mask) (ms : List Mask) :
    PlanarIndex.layer (insertCluster m ms) maskConfig =
      merge (maskConfig m) (PlanarIndex.layer ms maskConfig) := by
  unfold insertCluster
  by_cases hempty : m.isEmpty = true
  · rw [if_pos hempty]
    funext p
    have hno : p ∉ m := Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty p
    simp [merge,maskConfig_false_of_not_mem hno]
  · rw [if_neg hempty]
    dsimp only
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [PlanarIndex.layer_iff,merge,Bool.or_eq_true,List.mem_cons]
    have hfold := congrFun (foldl_maskUnion_eval (ms.partition fun r => maskSafeJump m r < 4).1 m) p
    have hpart : ∀ r, r ∈ ms ↔
        r ∈ (ms.partition fun r => maskSafeJump m r < 4).1 ∨
        r ∈ (ms.partition fun r => maskSafeJump m r < 4).2 := by
      intro r
      simp only [List.partition_eq_filter_filter,List.mem_filter]
      by_cases hb : decide (maskSafeJump m r < 4) = true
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
      · refine ⟨(ms.partition fun r => maskSafeJump m r < 4).1.foldl maskUnion m,Or.inl rfl,?_⟩
        rw [hfold]; simp [merge,hm]
      · rcases (hpart r).mp hr with h1 | h2
        · refine ⟨(ms.partition fun r => maskSafeJump m r < 4).1.foldl maskUnion m,Or.inl rfl,?_⟩
          rw [hfold]
          simp only [merge,Bool.or_eq_true,PlanarIndex.layer_iff]
          exact Or.inr ⟨r,h1,hp⟩
        · exact ⟨r,Or.inr h2,hp⟩

private def coalesceClusters : List Mask → List Mask
  | [] => []
  | m :: rest => insertCluster m (coalesceClusters rest)

private theorem coalesceClusters_eval (ms : List Mask) :
    PlanarIndex.layer (coalesceClusters ms) maskConfig = PlanarIndex.layer ms maskConfig := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    unfold coalesceClusters
    rw [insertCluster_eval,ih]
    rfl

private def peelCarriers (high : Bool) (allCs : List SymPlaced) (envs : List Envelope)
    (ms : List Mask) : Nat → List SymPlaced → List SymPlaced × List Mask
  | _, [] => ([], ms)
  | idx, c :: rest =>
    let hitsClust := envs.any fun env => envCarrierSafeCycles env c == some 0
    let hitsPeer := (List.finRange allCs.length).any fun j =>
      (j.val != idx) && (symPairSafeCycles c allCs[j] == some 0)
    if hitsClust || hitsPeer then
      peelCarriers high allCs envs (insertCluster (c.cells high) ms) (idx + 1) rest
    else
      let (kept, ms') := peelCarriers high allCs envs ms (idx + 1) rest
      (c :: kept, ms')

private theorem peelCarriers_eval (high : Bool) (allCs : List SymPlaced) (envs : List Envelope)
    (ms : List Mask) (idx : Nat) (cs : List SymPlaced) :
    let (kept, ms') := peelCarriers high allCs envs ms idx cs
    merge (PlanarIndex.layer ms' maskConfig) (PlanarIndex.layer kept (fun c => c.eval high)) =
      merge (PlanarIndex.layer ms maskConfig) (PlanarIndex.layer cs (fun c => c.eval high)) := by
  induction cs generalizing ms idx with
  | nil => rfl
  | cons c rest ih =>
    unfold peelCarriers
    dsimp only
    split
    · rw [ih,insertCluster_eval]
      funext p
      apply Bool.eq_iff_iff.mpr
      simp only [merge,maskConfig,PlanarIndex.layer,List.any_cons,Bool.or_eq_true]
      change ((p ∈ c.cells high ∨ PlanarIndex.layer ms maskConfig p = true) ∨
              PlanarIndex.layer rest (fun d => d.eval high) p = true) ↔
             (PlanarIndex.layer ms maskConfig p = true ∨
              (c.eval high p = true ∨ PlanarIndex.layer rest (fun d => d.eval high) p = true))
      rw [SymPlaced.mem_cells]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
             fun h => by rcases h with h | (h | h); exact Or.inl (Or.inr h); exact Or.inl (Or.inl h); exact Or.inr h⟩
    · have hrest := ih ms (idx + 1)
      funext p
      have hp := congrFun hrest p
      simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
      cases h1 : c.eval high p <;> simp [h1] at hp ⊢ <;> exact hp

private def clusterPartitionLoop (high : Bool) : Nat → List SymPlaced → List Mask → List SymPlaced × List Mask
  | 0, cs, ms =>
    let u := (ClusterWorld.toMask high ⟨cs, ms⟩)
    ([], if u.isEmpty then [] else [u])
  | fuel + 1, cs, ms =>
    if allClustersSafeOneCycle cs ms then (cs, ms)
    else
      let ms0 := coalesceClusters ms
      let envs := ms0.map clusterEnvelope
      let (cs1, ms1) := peelCarriers high cs envs ms0 0 cs
      clusterPartitionLoop high fuel cs1 ms1

/-- Partition a `ClusterWorld` so that all remaining clusters are pairwise
    `maskSafeJump ≥ 4`, every remaining carrier is safe for ≥ 1 cycle against
    every cluster individually, and all remaining carriers are pairwise safe. -/
def ClusterWorld.partitionSafe (high : Bool) (w : ClusterWorld) : List SymPlaced × List Mask :=
  clusterPartitionLoop high (w.carriers.length + w.clusters.length + 2) w.carriers w.clusters

theorem ClusterWorld.partitionSafe_spec (high : Bool) (w : ClusterWorld) :
    let (kept, ms) := w.partitionSafe high
    ClusterWorld.eval high ⟨kept, ms⟩ = w.eval high ∧
      clustersPairSafe ms = true ∧
      (∀ c ∈ kept, ∀ m ∈ ms, leOpt 1 (envCarrierSafeCycles (clusterEnvelope m) c)) ∧
      leOpt 1 (symAllPairsSafeCycles kept) := by
  have loopSpec (fuel : Nat) (cs : List SymPlaced) (ms : List Mask) :
      let (kept, ms') := clusterPartitionLoop high fuel cs ms
      ClusterWorld.eval high ⟨kept, ms'⟩ = ClusterWorld.eval high ⟨cs, ms⟩ ∧
        clustersPairSafe ms' = true ∧
        (∀ c ∈ kept, ∀ m ∈ ms', leOpt 1 (envCarrierSafeCycles (clusterEnvelope m) c)) ∧
        leOpt 1 (symAllPairsSafeCycles kept) := by
    induction fuel generalizing cs ms with
    | zero =>
      unfold clusterPartitionLoop
      dsimp only
      refine ⟨?_,?_,fun _ h => by simp at h,by simp [symAllPairsSafeCycles,leOpt]⟩
      · by_cases hempty : (ClusterWorld.toMask high ⟨cs, ms⟩).isEmpty = true
        · rw [if_pos hempty]
          funext p
          have hto := congrFun (ClusterWorld.eval_toMask high ⟨cs, ms⟩) p
          have hno : p ∉ ClusterWorld.toMask high ⟨cs, ms⟩ :=
            Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty p
          rw [← hto,maskConfig_false_of_not_mem hno]
          simp [ClusterWorld.eval,PlanarIndex.layer,merge]
        · rw [if_neg hempty]
          funext p
          have hto := congrFun (ClusterWorld.eval_toMask high ⟨cs, ms⟩) p
          simpa [ClusterWorld.eval,PlanarIndex.layer,merge] using hto
      · split <;> simp [clustersPairSafe]
    | succ fuel ih =>
      unfold clusterPartitionLoop
      by_cases hsafe : allClustersSafeOneCycle cs ms = true
      · rw [if_pos hsafe]
        simp only [allClustersSafeOneCycle,Bool.and_eq_true,List.all_eq_true,
          List.mem_map,Bool.not_eq_true'] at hsafe
        refine ⟨rfl,hsafe.1.1,?_,leOpt_one_of_ne_some_zero hsafe.2⟩
        intro c hc m hm
        exact leOpt_one_of_ne_some_zero (hsafe.1.2 c hc (clusterEnvelope m) ⟨m,hm,rfl⟩)
      · rw [if_neg hsafe]
        dsimp only
        have hpeel := peelCarriers_eval high cs ((coalesceClusters ms).map clusterEnvelope) (coalesceClusters ms) 0 cs
        have hcoal := coalesceClusters_eval ms
        obtain ⟨hev,hcp,hact,hp⟩ := ih
          (peelCarriers high cs ((coalesceClusters ms).map clusterEnvelope) (coalesceClusters ms) 0 cs).1
          (peelCarriers high cs ((coalesceClusters ms).map clusterEnvelope) (coalesceClusters ms) 0 cs).2
        refine ⟨?_,hcp,hact,hp⟩
        rw [hev]
        dsimp only [ClusterWorld.eval]
        dsimp only at hpeel
        rw [hpeel,hcoal]
  exact loopSpec (w.carriers.length + w.clusters.length + 2) w.carriers w.clusters

/-- Advance a `ClusterWorld` by 1 cycle (4 ticks): each active cluster evolves
    independently via `stepSparse4` (discarding dead empty clusters), while all
    safe carriers advance with 0 unit probes. -/
def ClusterWorld.stepCycle (high : Bool) (w : ClusterWorld) : ClusterWorld × Nat :=
  let (kept, ms) := w.partitionSafe high
  let (msNext, probes) := ms.foldl (fun (acc, p) m =>
    let (m4, pm) := stepSparse4 (rasterRule high) m
    let acc' := if m4.isEmpty then acc else m4 :: acc
    (acc', p + pm)) ([], 0)
  (⟨kept.map (·.jumpCycles 1), msNext⟩, probes)

private theorem foldl_stepSparse4_eval (high : Bool) (ms : List Mask) (acc : List Mask) (p0 : Nat) :
    PlanarIndex.layer (ms.foldl (fun (a, p) m =>
      let (m4, pm) := stepSparse4 (rasterRule high) m
      let a' := if m4.isEmpty then a else m4 :: a
      (a', p + pm)) (acc, p0)).1 maskConfig =
    merge (PlanarIndex.layer acc maskConfig)
      (PlanarIndex.layer ms (fun m => evolve (rasterRule high) 4 (maskConfig m))) := by
  induction ms generalizing acc p0 with
  | nil =>
    funext z; simp [PlanarIndex.layer,merge]
  | cons m rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    funext z
    apply Bool.eq_iff_iff.mpr
    have hstep := congrFun (stepSparse4_exact (rasterRule high) (quiet high) m) z
    by_cases hempty : (stepSparse4 (rasterRule high) m).1.isEmpty = true
    · rw [if_pos hempty]
      have hfalse : evolve (rasterRule high) 4 (maskConfig m) z = false := by
        rw [← hstep]
        exact Bool.eq_false_iff.mpr (Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty z)
      simp [merge,PlanarIndex.layer,List.any_cons,hfalse]
    · rw [if_neg hempty]
      simp only [merge,PlanarIndex.layer,List.any_cons,Bool.or_eq_true]
      rw [hstep]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
             fun h => by rcases h with h | (h | h); exact Or.inl (Or.inr h); exact Or.inl (Or.inl h); exact Or.inr h⟩

theorem ClusterWorld.stepCycle_exact (high : Bool) (w : ClusterWorld) :
    ClusterWorld.eval high (w.stepCycle high).1 = evolve (rasterRule high) 4 (w.eval high) := by
  obtain ⟨hpart,hcp,hact,hpairs⟩ := w.partitionSafe_spec high
  let kept := (w.partitionSafe high).1
  let ms := (w.partitionSafe high).2
  change merge (PlanarIndex.layer (ms.foldl _ ([], 0)).1 maskConfig)
      (PlanarIndex.layer (kept.map (·.jumpCycles 1)) (fun c => c.eval high)) =
    evolve (rasterRule high) 4 (w.eval high)
  rw [← hpart]
  change merge (PlanarIndex.layer (ms.foldl _ ([], 0)).1 maskConfig)
      (PlanarIndex.layer (kept.map (·.jumpCycles 1)) (fun c => c.eval high)) =
    evolve (rasterRule high) 4 (merge (PlanarIndex.layer ms maskConfig)
      (PlanarIndex.layer kept (fun c => c.eval high)))
  rw [foldl_stepSparse4_eval]
  have hmergeEmpty : merge (PlanarIndex.layer ([] : List Mask) maskConfig)
      (PlanarIndex.layer ms (fun m => evolve (rasterRule high) 4 (maskConfig m))) =
      PlanarIndex.layer ms (fun m => evolve (rasterRule high) 4 (maskConfig m)) := by
    funext z; simp [PlanarIndex.layer,merge]
  rw [hmergeEmpty,← clusters_evolve_four high ms hcp 4 (Nat.le_refl 4),
      ← symAllPairs_jump_exact high kept 1 hpairs,Nat.mul_one]
  symm
  apply merge_evolve _ (quiet high)
  intro s hs
  rw [clusters_evolve_four high ms hcp s (by omega),symAllPairs_evolve high kept 1 hpairs s (by omega)]
  intro p q hp hq
  obtain ⟨m,hm,hmp⟩ := (PlanarIndex.layer_iff ..).mp hp
  obtain ⟨c,hc,hcp'⟩ := (PlanarIndex.layer_iff ..).mp hq
  exact envCarrierSafeCycles_sound high m c 1 (hact c hc m hm) s (by omega) p q hmp hcp'

/-- Macro-jump `Q` cycles (4*Q ticks) when `clusters` is empty and all carriers
    are certified safe for `Q` cycles. Costs 0 unit probes. -/
def ClusterWorld.macroJump (w : ClusterWorld) (Q : Nat) : ClusterWorld :=
  ⟨w.carriers.map (·.jumpCycles Q), []⟩

theorem ClusterWorld.macroJump_exact (high : Bool) (w : ClusterWorld) (Q : Nat)
    (empty : w.clusters = [])
    (safe : leOpt Q (symAllPairsSafeCycles w.carriers)) :
    ClusterWorld.eval high (w.macroJump Q) = evolve (rasterRule high) (4 * Q) (w.eval high) := by
  have mergeNil (X : Config) : merge (PlanarIndex.layer ([] : List Mask) maskConfig) X = X := by
    funext p; simp [PlanarIndex.layer,merge]
  rw [ClusterWorld.eval,ClusterWorld.eval,ClusterWorld.macroJump,empty,mergeNil,mergeNil]
  exact (symAllPairs_jump_exact high w.carriers Q safe).symm

/-! ### Simultaneous batch component extraction (breaks convex-hull barrier) -/

private def matchAllComps (high : Bool) (tbl : ShapeTable) :
    List Mask → List SymPlaced × List Mask
  | [] => ([], [])
  | comp :: rest =>
    let (cs, us) := matchAllComps high tbl rest
    if comp.isEmpty then (cs, us)
    else
      match matchComponent high tbl comp with
      | some c => (c :: cs, us)
      | none => (cs, comp :: us)

private theorem matchAllComps_eval (high : Bool) (tbl : ShapeTable) (comps : List Mask) :
    let (cs, us) := matchAllComps high tbl comps
    merge (PlanarIndex.layer us maskConfig) (PlanarIndex.layer cs (fun c => c.eval high)) =
      PlanarIndex.layer comps maskConfig := by
  induction comps with
  | nil =>
    funext p; simp [matchAllComps,PlanarIndex.layer,merge]
  | cons comp rest ih =>
    unfold matchAllComps
    dsimp only
    by_cases hempty : comp.isEmpty = true
    · rw [if_pos hempty]
      rw [ih]
      funext p
      have hno : p ∉ comp := Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty p
      simp [PlanarIndex.layer,List.any_cons,maskConfig_false_of_not_mem hno]
    · rw [if_neg hempty]
      cases hhit : matchComponent high tbl comp with
      | none =>
        dsimp only
        funext p
        have hp := congrFun ih p
        simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
        cases h1 : maskConfig comp p <;> simp [h1] at hp ⊢ <;> exact hp
      | some c =>
        dsimp only
        have hsound := matchComponent_sound high tbl comp c hhit
        funext p
        have hp := congrFun ih p
        have hcp := congrFun hsound p
        simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
        rw [hcp]
        cases h1 : maskConfig comp p <;> simp [h1] at hp ⊢ <;> exact hp

private def filterSafeCandidates (high : Bool) (existing : List SymPlaced)
    (allCands : List SymPlaced) (uEnvs : List Envelope) :
    Nat → List SymPlaced → List SymPlaced × List Mask
  | _, [] => ([], [])
  | idx, c :: rest =>
    let (acc, bounced) := filterSafeCandidates high existing allCands uEnvs (idx + 1) rest
    let okUnmatched := uEnvs.all fun env => !(envCarrierSafeCycles env c == some 0)
    let okExisting := existing.all fun e => !(symPairSafeCycles c e == some 0)
    let okPeers := (List.finRange allCands.length).all fun j =>
      (j.val == idx) || !(symPairSafeCycles c allCands[j] == some 0)
    if okUnmatched && okExisting && okPeers then
      (c :: acc, bounced)
    else
      (acc, c.cells high :: bounced)

private theorem filterSafeCandidates_eval (high : Bool) (existing allCands : List SymPlaced)
    (uEnvs : List Envelope) (idx : Nat) (cs : List SymPlaced) :
    let (acc, bounced) := filterSafeCandidates high existing allCands uEnvs idx cs
    merge (PlanarIndex.layer bounced maskConfig) (PlanarIndex.layer acc (fun c => c.eval high)) =
      PlanarIndex.layer cs (fun c => c.eval high) := by
  induction cs generalizing idx with
  | nil => funext p; simp [filterSafeCandidates,PlanarIndex.layer,merge]
  | cons c rest ih =>
    unfold filterSafeCandidates
    dsimp only
    split
    · dsimp only
      funext p
      have hp := congrFun (ih (idx + 1)) p
      simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
      cases h1 : c.eval high p <;> simp [h1] at hp ⊢ <;> exact hp
    · dsimp only
      funext p
      have hp := congrFun (ih (idx + 1)) p
      have hcell : maskConfig (c.cells high) p = c.eval high p :=
        Bool.eq_iff_iff.mpr (SymPlaced.mem_cells high c p)
      simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
      rw [hcell]
      cases h1 : c.eval high p <;> simp [h1] at hp ⊢ <;> exact hp

/-- Split every active cluster into Chebyshev-2 connected components, match all
    recognized $D_4 \times \text{phase}$ carriers simultaneously, and move every
    safe recognized carrier into `w.carriers` (breaking convex-hull blocking and
    allowing complete ash extraction in one pass). Always preserves `eval`. -/
def ClusterWorld.extractAll (high : Bool) (tbl : ShapeTable) (w : ClusterWorld) :
    ClusterWorld × Nat :=
  if w.clusters.isEmpty then (w, 0)
  else
    let allComps := w.clusters.flatMap splitComponents
    let (cands, unmatched) := matchAllComps high tbl allComps
    let uEnvs := unmatched.map clusterEnvelope
    let (accepted, bounced) := filterSafeCandidates high w.carriers cands uEnvs 0 cands
    let nextClusters := coalesceClusters (unmatched ++ bounced)
    (⟨accepted ++ w.carriers, nextClusters⟩, accepted.length)

private theorem layer_flatMap_split (ms : List Mask) :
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

private theorem layer_append {α : Type} (xs ys : List α) (F : α → Config) :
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

theorem ClusterWorld.extractAll_eval (high : Bool) (tbl : ShapeTable) (w : ClusterWorld) :
    ClusterWorld.eval high (w.extractAll high tbl).1 = w.eval high := by
  unfold ClusterWorld.extractAll
  by_cases hempty : w.clusters.isEmpty = true
  · rw [if_pos hempty]
  · rw [if_neg hempty]
    dsimp only
    unfold ClusterWorld.eval
    rw [coalesceClusters_eval,layer_append,layer_append]
    have hflt := filterSafeCandidates_eval high w.carriers (matchAllComps high tbl (w.clusters.flatMap splitComponents)).1
      ((matchAllComps high tbl (w.clusters.flatMap splitComponents)).2.map clusterEnvelope)
      0 (matchAllComps high tbl (w.clusters.flatMap splitComponents)).1
    have hmat := matchAllComps_eval high tbl (w.clusters.flatMap splitComponents)
    have hspl := layer_flatMap_split w.clusters
    funext p
    have hp1 := congrFun hflt p
    have hp2 := congrFun hmat p
    have hp3 := congrFun hspl p
    simp only [merge] at hp1 hp2 ⊢
    rw [← hp3,← hp2,← hp1]
    cases PlanarIndex.layer (matchAllComps high tbl (w.clusters.flatMap splitComponents)).2 maskConfig p <;>
    cases PlanarIndex.layer (filterSafeCandidates high w.carriers (matchAllComps high tbl (w.clusters.flatMap splitComponents)).1 ((matchAllComps high tbl (w.clusters.flatMap splitComponents)).2.map clusterEnvelope) 0 (matchAllComps high tbl (w.clusters.flatMap splitComponents)).1).2 maskConfig p <;>
    cases PlanarIndex.layer (filterSafeCandidates high w.carriers (matchAllComps high tbl (w.clusters.flatMap splitComponents)).1 ((matchAllComps high tbl (w.clusters.flatMap splitComponents)).2.map clusterEnvelope) 0 (matchAllComps high tbl (w.clusters.flatMap splitComponents)).1).1 (fun c => c.eval high) p <;>
    cases PlanarIndex.layer w.carriers (fun c => c.eval high) p <;> rfl

/-! ### End-to-end adaptive multi-cluster scheduler & forever-stability theorems -/

/-- Run statistics tracked across an adaptive multi-cluster scheduled evolution. -/
structure ClusterStats where
  unitProbes : Nat
  macroJumps : Nat
  cyclesSkipped : Nat
  extractions : Nat
  peakClusters : Nat
  deriving Repr

/-- End-to-end adaptive multi-cluster cycle scheduler:
    - extracts recognized $D_4 \times \text{phase}$ carriers in batch from
      Chebyshev-2 connected components,
    - macro-jumps with 0 unit probes whenever `clusters = []` and carriers are
      certified safe,
    - evolves mutually decoupled active clusters independently when collisions
      or chaotic debris are present. -/
def ClusterWorld.runCycles (high : Bool) (tbl : ShapeTable) :
    Nat → ClusterWorld → ClusterWorld × ClusterStats
  | 0, w => (w, ⟨0, 0, 0, 0, w.clusters.length⟩)
  | cycles + 1, w =>
    let (w0, ext0) := w.extractAll high tbl
    let curC := w0.clusters.length
    if w0.clusters.isEmpty then
      let avail := clampOpt (cycles + 1) (symAllPairsSafeCycles w0.carriers)
      if 0 < avail then
        let jumped := w0.macroJump avail
        let (wEnd, rest) := ClusterWorld.runCycles high tbl (cycles + 1 - avail) jumped
        (wEnd, ⟨rest.unitProbes, rest.macroJumps + 1, rest.cyclesSkipped + avail,
                rest.extractions + ext0, max curC rest.peakClusters⟩)
      else
        let (wNext, probes) := w0.stepCycle high
        let (wEnd, rest) := ClusterWorld.runCycles high tbl cycles wNext
        (wEnd, ⟨rest.unitProbes + probes, rest.macroJumps, rest.cyclesSkipped,
                rest.extractions + ext0, max (max curC wNext.clusters.length) rest.peakClusters⟩)
    else
      let (wNext, probes) := w0.stepCycle high
      let (wEnd, rest) := ClusterWorld.runCycles high tbl cycles wNext
      (wEnd, ⟨rest.unitProbes + probes, rest.macroJumps, rest.cyclesSkipped,
              rest.extractions + ext0, max (max curC wNext.clusters.length) rest.peakClusters⟩)
termination_by c _ => c

/-- End-to-end whole-plane exactness of the multi-cluster adaptive cycle scheduler. -/
theorem ClusterWorld.runCycles_exact (high : Bool) (tbl : ShapeTable)
    (cycles : Nat) (w : ClusterWorld) :
    ClusterWorld.eval high (ClusterWorld.runCycles high tbl cycles w).1 =
      evolve (rasterRule high) (4 * cycles) (w.eval high) := by
  induction cycles using Nat.strongRecOn generalizing w with
  | ind cycles ih =>
    cases cycles with
    | zero =>
      simp [ClusterWorld.runCycles,evolve]
    | succ cycles =>
      rw [ClusterWorld.runCycles]
      dsimp only
      have hext : (w.extractAll high tbl).1.eval high = w.eval high := w.extractAll_eval high tbl
      split
      · rename_i hempty
        have hnil : (w.extractAll high tbl).1.clusters = [] := List.isEmpty_iff.mp hempty
        split
        · rename_i hpos
          dsimp only
          have hle : clampOpt (cycles + 1) (symAllPairsSafeCycles (w.extractAll high tbl).1.carriers) ≤ cycles + 1 :=
            clampOpt_le_cap (cycles + 1) _
          have hsub := ih (cycles + 1 - clampOpt (cycles + 1) (symAllPairsSafeCycles (w.extractAll high tbl).1.carriers))
            (by omega) ((w.extractAll high tbl).1.macroJump (clampOpt (cycles + 1) (symAllPairsSafeCycles (w.extractAll high tbl).1.carriers)))
          have hjump := (w.extractAll high tbl).1.macroJump_exact high
            (clampOpt (cycles + 1) (symAllPairsSafeCycles (w.extractAll high tbl).1.carriers)) hnil
            (clampOpt_leOpt (cycles + 1) _)
          have hsum : 4 * clampOpt (cycles + 1) (symAllPairsSafeCycles (w.extractAll high tbl).1.carriers) +
              4 * (cycles + 1 - clampOpt (cycles + 1) (symAllPairsSafeCycles (w.extractAll high tbl).1.carriers)) =
              4 * (cycles + 1) := by omega
          rw [hsub,hjump,← evolve_add,hext,hsum]
        · dsimp only
          have hsub := ih cycles (by omega) ((w.extractAll high tbl).1.stepCycle high).1
          have hstep := (w.extractAll high tbl).1.stepCycle_exact high
          have hsum : 4 + 4 * cycles = 4 * (cycles + 1) := by omega
          rw [hsub,hstep,← evolve_add,hext,hsum]
      · dsimp only
        have hsub := ih cycles (by omega) ((w.extractAll high tbl).1.stepCycle high).1
        have hstep := (w.extractAll high tbl).1.stepCycle_exact high
        have hsum : 4 + 4 * cycles = 4 * (cycles + 1) := by omega
        rw [hsub,hstep,← evolve_add,hext,hsum]

/-- Zero-probe macro-jump guarantee for quiet `ClusterWorld`s. -/
theorem ClusterWorld.runCycles_quiet_zero_probes (high : Bool) (tbl : ShapeTable)
    (cycles : Nat) (w : ClusterWorld)
    (empty : w.clusters = [])
    (safe : leOpt cycles (symAllPairsSafeCycles w.carriers)) :
    (ClusterWorld.runCycles high tbl cycles w).2.unitProbes = 0 ∧
      (ClusterWorld.runCycles high tbl cycles w).2.macroJumps ≤ 1 := by
  cases cycles with
  | zero => simp [ClusterWorld.runCycles]
  | succ cycles =>
    have hempty : w.clusters.isEmpty = true := by simp [empty]
    have extId : w.extractAll high tbl = (w, 0) := by
      simp [ClusterWorld.extractAll,hempty]
    have havail : clampOpt (cycles + 1) (symAllPairsSafeCycles w.carriers) = cycles + 1 := by
      cases h : symAllPairsSafeCycles w.carriers with
      | none => rfl
      | some n =>
        rw [h] at safe
        simp only [leOpt] at safe
        simp only [clampOpt]
        omega
    rw [ClusterWorld.runCycles]
    simp only [extId,hempty,ite_true,havail,Nat.succ_pos,Nat.sub_self,ClusterWorld.runCycles]
    exact ⟨trivial,Nat.le_refl 1⟩

/-- Infinite-horizon asymptotic fate certificate: once `runCycles high tbl N w`
    stabilizes to an empty cluster list whose carriers satisfy
    `symAllPairsSafeCycles = none`, we obtain an exact closed-form whole-plane
    evolution law for EVERY future cycle `Q ∈ ℕ` to infinity (and 0 unit probes
    for every subsequent horizon). -/
theorem ClusterWorld.settled_forever (high : Bool) (tbl : ShapeTable)
    (N : Nat) (w : ClusterWorld)
    (hEmpty : (ClusterWorld.runCycles high tbl N w).1.clusters = [])
    (hForever : symAllPairsSafeCycles (ClusterWorld.runCycles high tbl N w).1.carriers = none) :
    ∀ Q : Nat,
      evolve (rasterRule high) (4 * (N + Q)) (w.eval high) =
        PlanarIndex.layer ((ClusterWorld.runCycles high tbl N w).1.carriers.map (·.jumpCycles Q))
          (fun c => c.eval high) := by
  intro Q
  let wN := (ClusterWorld.runCycles high tbl N w).1
  have hN : wN.eval high = evolve (rasterRule high) (4 * N) (w.eval high) :=
    ClusterWorld.runCycles_exact high tbl N w
  have hsafe : leOpt Q (symAllPairsSafeCycles wN.carriers) := by
    rw [hForever]; trivial
  have hjump := wN.macroJump_exact high Q hEmpty hsafe
  have hmergeNil (X : Config) : merge (PlanarIndex.layer ([] : List Mask) maskConfig) X = X := by
    funext p; simp [PlanarIndex.layer,merge]
  rw [ClusterWorld.eval,ClusterWorld.macroJump,hmergeNil] at hjump
  rw [show 4 * (N + Q) = 4 * N + 4 * Q by omega,evolve_add,← hN,← hjump]

/-- Bridge to `PlanarResidual`: any stabilized `ClusterWorld` yields a zero-defect
    `CertifiedTile` on EVERY post-settlement adaptive `Mesh` whose step durations
    are multiples of 4 ticks. -/
def ClusterWorld.settledCertifiedTile (high : Bool) (tbl : ShapeTable)
    (N : Nat) (w : ClusterWorld)
    (hEmpty : (ClusterWorld.runCycles high tbl N w).1.clusters = [])
    (hForever : symAllPairsSafeCycles (ClusterWorld.runCycles high tbl N w).1.carriers = none)
    (cycleStep : Nat → Nat) :
    CertifiedTile ⟨rasterRule high, fun n => 4 * cycleStep n⟩ where
  trace := fun z =>
    let Q := ((Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time z.1) / 4
    PlanarIndex.layer ((ClusterWorld.runCycles high tbl N w).1.carriers.map (·.jumpCycles Q))
      (fun c => c.eval high) z.2
  defects := fun _ => maskEmpty
  exact := by
    have htime4 (k : Nat) :
        4 * (((Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time k) / 4) =
          (Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time k := by
      induction k with
      | zero => simp [Mesh.time]
      | succ k ih =>
        change 4 * (((Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time k + 4 * cycleStep k) / 4) =
          (Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time k + 4 * cycleStep k
        omega
    have hlayer (k : Nat) :
        CVLab.layer (fun z =>
          let Q := ((Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time z.1) / 4
          PlanarIndex.layer ((ClusterWorld.runCycles high tbl N w).1.carriers.map (·.jumpCycles Q))
            (fun c => c.eval high) z.2) k =
        evolve (rasterRule high) (4 * N + (Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time k) (w.eval high) := by
      have hf := ClusterWorld.settled_forever high tbl N w hEmpty hForever
        (((Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time k) / 4)
      have hsum : 4 * (N + ((Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time k) / 4) =
          4 * N + (Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time k := by
        have ht := htime4 k; omega
      rw [hsum] at hf
      exact hf.symm
    intro n p
    have hfire : (Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).fire n
        (CVLab.layer (fun z =>
          let Q := ((Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time z.1) / 4
          PlanarIndex.layer ((ClusterWorld.runCycles high tbl N w).1.carriers.map (·.jumpCycles Q))
            (fun c => c.eval high) z.2) n) p =
        CVLab.layer (fun z =>
          let Q := ((Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time z.1) / 4
          PlanarIndex.layer ((ClusterWorld.runCycles high tbl N w).1.carriers.map (·.jumpCycles Q))
            (fun c => c.eval high) z.2) (n + 1) p := by
      rw [hlayer n,hlayer (n + 1),Mesh.fire,← evolve_add]
      have hsum : 4 * N + (Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time n + 4 * cycleStep n =
          4 * N + (Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time (n + 1) := by
        change 4 * N + (Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time n + 4 * cycleStep n =
          4 * N + ((Mesh.mk (rasterRule high) (fun n => 4 * cycleStep n)).time n + 4 * cycleStep n)
        omega
      rw [hsum]
    simp [mem_maskEmpty,defect,hfire,CVLab.layer]

/-- Advance a `ClusterWorld` by an arbitrary target generation `T`. -/
def ClusterWorld.run (high : Bool) (tbl : ShapeTable) (T : Nat) (w : ClusterWorld) :
    Mask × ClusterStats :=
  let (wMid, stats) := ClusterWorld.runCycles high tbl (T / 4) w
  let rem := T % 4
  if rem == 0 then
    (wMid.toMask high, stats)
  else
    let rec finish (m : Mask) (probes : Nat) : Nat → Mask × Nat
      | 0 => (m, probes)
      | k + 1 => finish (stepSparse (rasterRule high) m) (probes + (expand 1 m).size) k
    let (mFinal, remProbes) := finish (wMid.toMask high) 0 rem
    (mFinal, ⟨stats.unitProbes + remProbes, stats.macroJumps, stats.cyclesSkipped,
              stats.extractions, stats.peakClusters⟩)

theorem ClusterWorld.run_exact (high : Bool) (tbl : ShapeTable) (T : Nat) (w : ClusterWorld) :
    maskConfig (ClusterWorld.run high tbl T w).1 = evolve (rasterRule high) T (w.eval high) := by
  have finishExact (m : Mask) (probes k : Nat) :
      maskConfig (ClusterWorld.run.finish high m probes k).1 = evolve (rasterRule high) k (maskConfig m) := by
    induction k generalizing m probes with
    | zero => rfl
    | succ k ih =>
      rw [ClusterWorld.run.finish,ih,stepSparse_exact _ (quiet high)]
      have h := evolve_add (rasterRule high) 1 k (maskConfig m)
      simpa only [show 1 + k = k + 1 by omega] using h.symm
  unfold ClusterWorld.run
  dsimp only
  split
  · rename_i hrem
    have h0 : T % 4 = 0 := beq_iff_eq.mp hrem
    rw [ClusterWorld.eval_toMask,ClusterWorld.runCycles_exact,show 4 * (T / 4) = T by omega]
  · rw [finishExact,ClusterWorld.eval_toMask,ClusterWorld.runCycles_exact,← evolve_add,
      show 4 * (T / 4) + T % 4 = T by omega]

/-- Embed any Round 2 `World` directly into `ClusterWorld`. -/
def World.toClusterWorld (w : World) : ClusterWorld :=
  ⟨w.carriers.map fun c => ⟨c.kind.toSym, c.origin⟩,
   if w.active.isEmpty then [] else [w.active]⟩

theorem World.toClusterWorld_eval (high : Bool) (w : World) :
    w.toClusterWorld.eval high = w.eval high := by
  unfold World.toClusterWorld ClusterWorld.eval World.eval
  funext p
  apply Bool.eq_iff_iff.mpr
  have hcarriers :
      PlanarIndex.layer (w.carriers.map fun c => (⟨c.kind.toSym, c.origin⟩ : SymPlaced))
        (fun c => c.eval high) p = true ↔
      PlanarIndex.layer w.carriers (fun c => c.eval high) p = true := by
    simp only [PlanarIndex.layer_iff,List.mem_map]
    constructor
    · rintro ⟨_,⟨c,hc,rfl⟩,hit⟩
      refine ⟨c,hc,?_⟩
      simpa only [SymPlaced.eval,Placed.eval,Kind.toSym_eval] using hit
    · rintro ⟨c,hc,hit⟩
      refine ⟨⟨c.kind.toSym, c.origin⟩,⟨c,hc,rfl⟩,?_⟩
      simpa only [SymPlaced.eval,Placed.eval,Kind.toSym_eval] using hit
  by_cases hempty : w.active.isEmpty = true
  · rw [if_pos hempty]
    have hno : p ∉ w.active := Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty p
    have hfalse : maskConfig w.active p = false := Bool.eq_false_iff.mpr hno
    simp only [merge,Bool.or_eq_true,PlanarIndex.layer,List.any_nil,Bool.false_eq_true,
      false_or,hfalse]
    exact hcarriers
  · rw [if_neg hempty]
    simp only [merge,Bool.or_eq_true,PlanarIndex.layer,List.any_cons,List.any_nil,Bool.or_false]
    exact ⟨fun h => h.elim Or.inl (fun hr => Or.inr (hcarriers.mp hr)),
           fun h => h.elim Or.inl (fun hr => Or.inr (hcarriers.mpr hr))⟩

end CVLab.PlanarSchedule
