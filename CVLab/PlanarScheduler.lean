import CVLab.PlanarEscape
import CVLab.PlanarIndexGrid

namespace CVLab.PlanarSchedule

open PlanarSupport PlanarRaster PlanarIndex PlanarResidual

/-! ### Certified end-to-end adaptive event scheduler

Combines:
- registered period-4 translating/still-life carriers (`carriers : List Placed`)
  fast-forwarded in O(1) per cycle with zero rule probes,
- a sparse active collision set (`active : Mask`) evolved by exact 1-step
  sparse updates (`stepSparse`),
- automatic safe-horizon computation via exact pairwise carrier kinematics
  and `PlanarSupport` directional bounds (`activeCarrierSafeCycles`),
- automatic post-collision carrier extraction and fleeing-carrier registration
  (`extractCarriers`),
- end-to-end whole-plane soundness (`World.run_exact`) for arbitrary horizons
  in both Life and HighLife.
-/

inductive Kind where
  | gliderSE
  | data
  | clock
  | block
  | latch
  | settledOff
  | settledOn
  deriving DecidableEq, Repr

def Kind.carrier (high : Bool) : Kind → Carrier (rasterRule high)
  | .gliderSE   => gliderSECarrier high
  | .data       => dataCarrier high
  | .clock      => clockCarrier high
  | .block      => blockCarrier high
  | .latch      => latchCarrier high
  | .settledOff => settledCarrier high false
  | .settledOn  => settledCarrier high true

theorem Kind.period_eq_four (high : Bool) (k : Kind) : (k.carrier high).period = 4 := by
  cases k <;> rfl

structure Placed where
  kind : Kind
  origin : Point
  deriving DecidableEq, Repr

def Placed.eval (high : Bool) (c : Placed) : Config :=
  (c.kind.carrier high).place c.origin

def Placed.jumpCycles (high : Bool) (c : Placed) (q : Nat) : Placed :=
  let v := (c.kind.carrier high).vel
  ⟨c.kind, add c.origin ((q : Int) * v.1, (q : Int) * v.2)⟩

def Placed.cells (high : Bool) (c : Placed) : Mask :=
  Std.TreeSet.ofList ((c.kind.carrier high).seed.map fun p => add p c.origin)

theorem Placed.mem_cells (high : Bool) (c : Placed) (p : Point) :
    p ∈ c.cells high ↔ c.eval high p = true := by
  simp only [Placed.cells,Placed.eval,Carrier.place,shift,finitePattern,
    Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    have eq : sub (add q c.origin) c.origin = q := by apply Prod.ext <;> simp [add,sub] <;> omega
    rw [eq]
    exact hq
  · intro hp
    refine ⟨sub p c.origin,hp,?_⟩
    apply Prod.ext <;> simp [add,sub] <;> omega

theorem Placed.eval_jumpCycles (high : Bool) (c : Placed) (q : Nat) :
    evolve (rasterRule high) (4 * q) (c.eval high) = (c.jumpCycles high q).eval high := by
  rw [Placed.eval,(c.kind.carrier high).flight c.origin (4 * q),Kind.period_eq_four]
  have hd : 4 * q / 4 = q := by omega
  have hm : 4 * q % 4 = 0 := by omega
  rw [hd,hm]
  rfl

/-! ### Extended cycle horizons (`none` = safe forever) -/

def minOpt : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

def maxOpt : Option Nat → Option Nat → Option Nat
  | none, _ => none
  | _, none => none
  | some a, some b => some (max a b)

def leOpt (q : Nat) : Option Nat → Prop
  | none => True
  | some n => q ≤ n

def ltOpt (q : Nat) : Option Nat → Prop
  | none => True
  | some n => q < n

def clampOpt (cap : Nat) : Option Nat → Nat
  | none => cap
  | some n => min cap n

theorem clampOpt_le_cap (cap : Nat) (h : Option Nat) : clampOpt cap h ≤ cap := by
  cases h <;> simp [clampOpt]; omega

theorem clampOpt_leOpt (cap : Nat) (h : Option Nat) : leOpt (clampOpt cap h) h := by
  cases h <;> simp [clampOpt,leOpt]; omega

theorem leOpt_minOpt_iff {q : Nat} {a b : Option Nat} :
    leOpt q (minOpt a b) ↔ leOpt q a ∧ leOpt q b := by
  cases a <;> cases b <;> simp [minOpt,leOpt]; omega

theorem ltOpt_of_lt_leOpt {q Q : Nat} {h : Option Nat} (lt : q < Q) (le : leOpt Q h) :
    ltOpt q h := by
  cases h with
  | none => trivial
  | some n => simp [leOpt] at le; simp [ltOpt]; omega

theorem ltOpt_maxOpt_iff {q : Nat} {a b : Option Nat} :
    ltOpt q (maxOpt a b) ↔ ltOpt q a ∨ ltOpt q b := by
  cases a <;> cases b <;> simp [maxOpt,ltOpt]; omega

theorem leOpt_one_of_ne_some_zero {h : Option Nat} (ne : (h == some 0) = false) :
    leOpt 1 h := by
  cases h with
  | none => trivial
  | some n =>
    have hne : n ≠ 0 := by intro h; subst h; simp at ne
    simp only [leOpt]
    omega

/-- Largest cycle horizon guaranteeing `0 < g0 + q * dv` for all `q < H`.
    Returns `none` when `0 < g0` and `0 ≤ dv` (safe forever). -/
def marginSafeCycles (g0 dv : Int) : Option Nat :=
  if g0 ≤ 0 then some 0
  else if 0 ≤ dv then none
  else some (((g0 - 1) / (-dv)).toNat + 1)

theorem marginSafeCycles_sound (g0 dv : Int) (q : Nat)
    (ok : ltOpt q (marginSafeCycles g0 dv)) : 0 < g0 + (q : Int) * dv := by
  unfold marginSafeCycles at ok
  split at ok
  · simp [ltOpt] at ok
  · rename_i posG
    split at ok
    · rename_i nonnegD
      have h : 0 ≤ (q : Int) * dv := Int.mul_nonneg (Int.ofNat_nonneg q) nonnegD
      omega
    · rename_i negD
      simp only [ltOpt] at ok
      have mPos : 0 < -dv := by omega
      have hdiv : 0 ≤ (g0 - 1) / (-dv) := Int.ediv_nonneg (by omega) (by omega)
      have hq : (q : Int) ≤ (g0 - 1) / (-dv) := by
        have hcast : (((g0 - 1) / (-dv)).toNat : Int) = (g0 - 1) / (-dv) :=
          Int.toNat_of_nonneg hdiv
        omega
      have hmul : (q : Int) * (-dv) ≤ ((g0 - 1) / (-dv)) * (-dv) :=
        Int.mul_le_mul_of_nonneg_right hq (by omega)
      have hrem : 0 ≤ (g0 - 1) % (-dv) := Int.emod_nonneg (g0 - 1) (by omega)
      have hdm : (-dv) * ((g0 - 1) / (-dv)) + (g0 - 1) % (-dv) = g0 - 1 :=
        Int.ediv_add_emod (g0 - 1) (-dv)
      rw [Int.mul_comm] at hdm
      rw [Int.mul_neg] at hmul
      omega

/-- Exact pairwise safe cycle horizon between two period-4 carriers
    computed from their bounding boxes and velocities along both axes. -/
def pairSafeCycles (high : Bool) (a b : Placed) : Option Nat :=
  let ca := a.kind.carrier high
  let cb := b.kind.carrier high
  let xr := marginSafeCycles ((b.origin.1 + cb.boxMin.1) - (a.origin.1 + ca.boxMax.1) - 2) (cb.vel.1 - ca.vel.1)
  let xl := marginSafeCycles ((a.origin.1 + ca.boxMin.1) - (b.origin.1 + cb.boxMax.1) - 2) (ca.vel.1 - cb.vel.1)
  let ya := marginSafeCycles ((b.origin.2 + cb.boxMin.2) - (a.origin.2 + ca.boxMax.2) - 2) (cb.vel.2 - ca.vel.2)
  let yb := marginSafeCycles ((a.origin.2 + ca.boxMin.2) - (b.origin.2 + cb.boxMax.2) - 2) (ca.vel.2 - cb.vel.2)
  maxOpt (maxOpt xr xl) (maxOpt ya yb)

theorem pairSafeCycles_sound (high : Bool) (a b : Placed) (Q : Nat)
    (safe : leOpt Q (pairSafeCycles high a b)) (t : Nat) (lt : t < 4 * Q) :
    Apart (evolve (rasterRule high) t (a.eval high))
      (evolve (rasterRule high) t (b.eval high)) := by
  have hlt : ltOpt (t / 4) (pairSafeCycles high a b) :=
    ltOpt_of_lt_leOpt (by omega) safe
  unfold pairSafeCycles at hlt
  simp only [ltOpt_maxOpt_iff] at hlt
  intro p q hp hq near
  have ha := (a.kind.carrier high).box_bound a.origin t p hp
  have hb := (b.kind.carrier high).box_bound b.origin t q hq
  rw [Kind.period_eq_four] at ha hb
  rcases hlt with (h | h) | (h | h)
  · have hm := marginSafeCycles_sound _ _ _ h
    rw [Int.mul_sub] at hm; omega
  · have hm := marginSafeCycles_sound _ _ _ h
    rw [Int.mul_sub] at hm; omega
  · have hm := marginSafeCycles_sound _ _ _ h
    rw [Int.mul_sub] at hm; omega
  · have hm := marginSafeCycles_sound _ _ _ h
    rw [Int.mul_sub] at hm; omega

/-- Safe cycle horizon between an arbitrary sparse active mask and a placed
    carrier along a single signed normal `(u, v)`, using `PlanarSupport`.
    Returns `none` whenever the carrier permanently escapes `active`. -/
def activeCarrierDirCycles (high : Bool) (u v : Int) (act : Mask) (c : Placed) : Option Nat :=
  match maxPotList u v act.toList with
  | none => none
  | some a =>
    let C := c.kind.carrier high
    let b0 := u * c.origin.1 + v * c.origin.2 + Carrier.minCorner u v C.boxMin C.boxMax
    let g0 := b0 - a - dirBudget u v 3 - 2 * (dirP u v + dirQ u v)
    let dv := (u * C.vel.1 + v * C.vel.2) - 2 * two (dirP u v) (dirQ u v)
    marginSafeCycles g0 dv

theorem activeCarrierDirCycles_sound (high : Bool) (u v : Int) (act : Mask) (c : Placed) (Q : Nat)
    (safe : leOpt Q (activeCarrierDirCycles high u v act c)) (t : Nat) (lt : t < 4 * Q) :
    Apart (evolve (rasterRule high) t (maskConfig act))
      (evolve (rasterRule high) t (c.eval high)) := by
  unfold activeCarrierDirCycles at safe
  cases hA : maxPotList u v act.toList with
  | none =>
    have emptyAct : maskConfig act = emptyConfig := by
      funext p
      apply Bool.eq_false_iff.mpr
      intro hp
      have mem := Std.TreeSet.mem_toList.mpr hp
      cases hlist : act.toList with
      | nil => rw [hlist] at mem; simp at mem
      | cons hd tl =>
        rw [hlist] at hA
        simp only [maxPotList] at hA
        split at hA <;> contradiction
    rw [emptyAct,steady _ emptyConfig (step_empty _ (quiet high))]
    intro p q hp _
    simp [emptyConfig] at hp
  | some a =>
    simp only [hA] at safe
    have sA : SignedBelow u v a (maskConfig act) := fun p hp =>
      maxPotList_sound u v act.toList a hA p (Std.TreeSet.mem_toList.mpr hp)
    have hlt := ltOpt_of_lt_leOpt (show t / 4 < Q by omega) safe
    have hm := marginSafeCycles_sound _ _ (t / 4) hlt
    have hsplit : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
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
    rw [Kind.period_eq_four] at hC
    rw [Int.mul_sub] at hm
    exact directional_apart
      (signed_below_bound (rasterRule high) (rasterRule_supported high) u v a (maskConfig act) sA t)
      hC (by omega)

/-- Best safe cycle horizon between `act` and `c` across all 16 canonical directions. -/
def activeCarrierSafeCycles (high : Bool) (act : Mask) (c : Placed) : Option Nat :=
  if act.isEmpty then none
  else canonicalNormals.foldl (fun best d => maxOpt best (activeCarrierDirCycles high d.1 d.2 act c)) (some 0)

theorem activeCarrierSafeCycles_sound (high : Bool) (act : Mask) (c : Placed) (Q : Nat)
    (safe : leOpt Q (activeCarrierSafeCycles high act c)) (t : Nat) (lt : t < 4 * Q) :
    Apart (evolve (rasterRule high) t (maskConfig act))
      (evolve (rasterRule high) t (c.eval high)) := by
  unfold activeCarrierSafeCycles at safe
  by_cases hempty : act.isEmpty = true
  · rw [if_pos hempty] at safe
    have emptyAct : maskConfig act = emptyConfig := by
      funext p
      apply Bool.eq_false_iff.mpr
      intro hp
      exact Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty p hp
    rw [emptyAct,steady _ emptyConfig (step_empty _ (quiet high))]
    intro p q hp _
    simp [emptyConfig] at hp
  · rw [if_neg hempty] at safe
    have hlt := ltOpt_of_lt_leOpt (show t / 4 < Q by omega) safe
    have foldMem : ∀ (ns : List Point) (acc : Option Nat),
        ltOpt (t / 4) (ns.foldl (fun best d => maxOpt best (activeCarrierDirCycles high d.1 d.2 act c)) acc) →
        ltOpt (t / 4) acc ∨ ∃ d ∈ ns, ltOpt (t / 4) (activeCarrierDirCycles high d.1 d.2 act c) := by
      intro ns
      induction ns with
      | nil => intro acc h; exact Or.inl h
      | cons d rest ih =>
        intro acc h
        rcases ih (maxOpt acc (activeCarrierDirCycles high d.1 d.2 act c)) h with h1 | ⟨d',hd',h2⟩
        · rcases ltOpt_maxOpt_iff.mp h1 with ha | hd
          · exact Or.inl ha
          · exact Or.inr ⟨d,List.mem_cons_self,hd⟩
        · exact Or.inr ⟨d',List.mem_cons_of_mem _ hd',h2⟩
    rcases foldMem canonicalNormals (some 0) hlt with h0 | ⟨d,_,hd⟩
    · simp [ltOpt] at h0
    · have le1 : leOpt (t / 4 + 1) (activeCarrierDirCycles high d.1 d.2 act c) := by
        cases hval : activeCarrierDirCycles high d.1 d.2 act c with
        | none => trivial
        | some n => rw [hval] at hd; simp [ltOpt] at hd; simp [leOpt]; omega
      exact activeCarrierDirCycles_sound high d.1 d.2 act c (t / 4 + 1) le1 t (by omega)

/-- Pairwise safe cycle horizon across an entire list of placed carriers
    (no `Nodup` side condition needed). -/
def allPairsSafeCycles (high : Bool) : List Placed → Option Nat
  | [] => none
  | c :: rest =>
    minOpt (rest.foldl (fun acc d => minOpt acc (pairSafeCycles high c d)) none)
           (allPairsSafeCycles high rest)

private theorem foldl_minOpt_leOpt {α : Type} (xs : List α) (f : α → Option Nat)
    (Q : Nat) (acc : Option Nat) :
    leOpt Q (xs.foldl (fun a x => minOpt a (f x)) acc) ↔
      leOpt Q acc ∧ ∀ x ∈ xs, leOpt Q (f x) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons,ih,leOpt_minOpt_iff,List.mem_cons,forall_eq_or_imp]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩, fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem allPairs_evolve (high : Bool) (cs : List Placed) (Q : Nat)
    (safe : leOpt Q (allPairsSafeCycles high cs)) (t : Nat) (le : t ≤ 4 * Q) :
    evolve (rasterRule high) t (PlanarIndex.layer cs (fun c => c.eval high)) =
      PlanarIndex.layer cs (fun c => evolve (rasterRule high) t (c.eval high)) := by
  induction cs generalizing t with
  | nil =>
    exact steady _ emptyConfig (step_empty _ (quiet high)) t
  | cons c rest ih =>
    simp only [allPairsSafeCycles,leOpt_minOpt_iff,foldl_minOpt_leOpt] at safe
    obtain ⟨⟨_,hpairs⟩,hrest⟩ := safe
    change evolve (rasterRule high) t (merge (c.eval high) (PlanarIndex.layer rest (fun d => d.eval high))) =
      merge (evolve (rasterRule high) t (c.eval high))
        (PlanarIndex.layer rest (fun d => evolve (rasterRule high) t (d.eval high)))
    rw [merge_evolve _ (quiet high),ih hrest t le]
    intro s hs
    rw [ih hrest s (by omega)]
    intro p q hp hq
    obtain ⟨d,hd,hdp⟩ := (PlanarIndex.layer_iff ..).mp hq
    exact pairSafeCycles_sound high c d Q (hpairs d hd) s (by omega) p q hp hdp

theorem allPairs_jump_exact (high : Bool) (cs : List Placed) (Q : Nat)
    (safe : leOpt Q (allPairsSafeCycles high cs)) :
    evolve (rasterRule high) (4 * Q) (PlanarIndex.layer cs (fun c => c.eval high)) =
      PlanarIndex.layer (cs.map (Placed.jumpCycles high · Q)) (fun c => c.eval high) := by
  rw [allPairs_evolve high cs Q safe (4 * Q) (Nat.le_refl _)]
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [PlanarIndex.layer_iff,List.mem_map]
  constructor
  · rintro ⟨c,hc,hit⟩
    rw [Placed.eval_jumpCycles] at hit
    exact ⟨c.jumpCycles high Q,⟨c,hc,rfl⟩,hit⟩
  · rintro ⟨_,⟨c,hc,rfl⟩,hit⟩
    rw [← Placed.eval_jumpCycles] at hit
    exact ⟨c,hc,hit⟩

/-! ### Sparse active step, safe partition, extraction, and adaptive scheduler -/

@[nospecialize] def stepSparse (r : Rule) (s : Mask) : Mask :=
  maskFilter (expand 1 s) fun p => step r (maskConfig s) p

theorem stepSparse_exact (r : Rule) (q : r false 0 = false) (s : Mask) :
    maskConfig (stepSparse r s) = step r (maskConfig s) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  change p ∈ stepSparse r s ↔ step r (maskConfig s) p = true
  rw [stepSparse,mem_maskFilter]
  constructor
  · exact And.right
  · intro lit
    refine ⟨?_,lit⟩
    by_cases near : ∃ u ∈ s, within 1 p u
    · obtain ⟨u,hu,du⟩ := near
      exact mem_expand.mpr ⟨u,hu,by omega⟩
    · exfalso
      have dark : ∀ u, within 1 p u → maskConfig s u = false := fun u du =>
        Bool.eq_false_iff.mpr fun hu => near ⟨u,hu,du⟩
      rw [vacuum r q p (maskConfig s) dark] at lit
      contradiction

@[nospecialize] def stepSparse4 (r : Rule) (s : Mask) : Mask × Nat :=
  let w0 := (expand 1 s).size
  let s1 := stepSparse r s
  let w1 := (expand 1 s1).size
  let s2 := stepSparse r s1
  let w2 := (expand 1 s2).size
  let s3 := stepSparse r s2
  let w3 := (expand 1 s3).size
  let s4 := stepSparse r s3
  (s4, w0 + w1 + w2 + w3)

theorem stepSparse4_exact (r : Rule) (q : r false 0 = false) (s : Mask) :
    maskConfig (stepSparse4 r s).1 = evolve r 4 (maskConfig s) := by
  simp only [stepSparse4,evolve,stepSparse_exact r q]

/-- Compositional world state: fast-forwardable period-4 carriers plus
    a sparse active set for local collisions and unclassified debris. -/
structure World where
  carriers : List Placed
  active : Mask

def World.eval (high : Bool) (w : World) : Config :=
  merge (maskConfig w.active) (PlanarIndex.layer w.carriers (fun c => c.eval high))

/-- Run statistics tracked across an adaptive scheduled evolution. -/
structure RunStats where
  unitProbes : Nat
  macroJumps : Nat
  cyclesSkipped : Nat
  extractions : Nat
  deriving Repr

/-- Materialize an entire `World` into a single finite `Mask` (used only
    for the final 0..3 remainder ticks or inspection). -/
def World.toMask (high : Bool) (w : World) : Mask :=
  w.carriers.foldl (fun acc c => maskUnion acc (c.cells high)) w.active

theorem World.eval_toMask (high : Bool) (w : World) :
    maskConfig (w.toMask high) = w.eval high := by
  have foldEq (cs : List Placed) (acc : Mask) :
      maskConfig (cs.foldl (fun a c => maskUnion a (c.cells high)) acc) =
        merge (maskConfig acc) (PlanarIndex.layer cs (fun c => c.eval high)) := by
    induction cs generalizing acc with
    | nil =>
      funext p
      simp [PlanarIndex.layer,merge]
    | cons c rest ih =>
      rw [List.foldl_cons,ih]
      funext p
      apply Bool.eq_iff_iff.mpr
      simp only [merge,maskConfig,PlanarIndex.layer,List.any_cons,Bool.or_eq_true]
      change (p ∈ maskUnion acc (c.cells high) ∨ PlanarIndex.layer rest (fun d => d.eval high) p = true) ↔
        (p ∈ acc ∨ (c.eval high p = true ∨ PlanarIndex.layer rest (fun d => d.eval high) p = true))
      rw [mem_maskUnion,Placed.mem_cells]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
             fun h => by rcases h with h | (h | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
  exact foldEq w.carriers w.active

/-- Check whether all carriers in `cs` are provably decoupled from `act`
    and from each other for at least 1 full cycle (4 ticks). -/
def allSafeOneCycle (high : Bool) (cs : List Placed) (act : Mask) : Bool :=
  (cs.all fun c => !(activeCarrierSafeCycles high act c == some 0)) &&
    !(allPairsSafeCycles high cs == some 0)

private def peelPass (high : Bool) (allCs : List Placed) (act : Mask) :
    Nat → List Placed → List Placed × Mask
  | _, [] => ([], act)
  | idx, c :: rest =>
    let hitsAct := activeCarrierSafeCycles high act c == some 0
    let hitsPeer := (List.finRange allCs.length).any fun j =>
      (j.val != idx) && (pairSafeCycles high c allCs[j] == some 0)
    if hitsAct || hitsPeer then
      peelPass high allCs (maskUnion act (c.cells high)) (idx + 1) rest
    else
      let (kept, act') := peelPass high allCs act (idx + 1) rest
      (c :: kept, act')

private theorem peelPass_eval (high : Bool) (allCs : List Placed) (act : Mask)
    (idx : Nat) (cs : List Placed) :
    let (kept, act') := peelPass high allCs act idx cs
    merge (maskConfig act') (PlanarIndex.layer kept (fun c => c.eval high)) =
      merge (maskConfig act) (PlanarIndex.layer cs (fun c => c.eval high)) := by
  induction cs generalizing act idx with
  | nil => rfl
  | cons c rest ih =>
    unfold peelPass
    dsimp only
    split
    · rw [ih]
      funext p
      apply Bool.eq_iff_iff.mpr
      simp only [merge,maskConfig,PlanarIndex.layer,List.any_cons,Bool.or_eq_true]
      change (p ∈ maskUnion act (c.cells high) ∨ PlanarIndex.layer rest (fun d => d.eval high) p = true) ↔
        (p ∈ act ∨ (c.eval high p = true ∨ PlanarIndex.layer rest (fun d => d.eval high) p = true))
      rw [mem_maskUnion,Placed.mem_cells]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
             fun h => by rcases h with h | (h | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩
    · have hrest := ih act (idx + 1)
      funext p
      have hp := congrFun hrest p
      simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
      cases h1 : c.eval high p <;> simp [h1] at hp ⊢ <;> exact hp

private def partitionLoop (high : Bool) : Nat → List Placed → Mask → List Placed × Mask
  | 0, cs, act => ([], cs.foldl (fun a c => maskUnion a (c.cells high)) act)
  | fuel + 1, cs, act =>
    if allSafeOneCycle high cs act then (cs, act)
    else
      let (cs', act') := peelPass high cs act 0 cs
      partitionLoop high fuel cs' act'

/-- Pull colliding carriers into `active` until every remaining carrier
    is certified safe for at least 1 cycle against `active` and all peers. -/
def World.partitionSafe (high : Bool) (w : World) : List Placed × Mask :=
  partitionLoop high (w.carriers.length + 1) w.carriers w.active

theorem World.partitionSafe_spec (high : Bool) (w : World) :
    let (kept, act) := w.partitionSafe high
    World.eval high ⟨kept, act⟩ = w.eval high ∧
      (∀ c ∈ kept, leOpt 1 (activeCarrierSafeCycles high act c)) ∧
      leOpt 1 (allPairsSafeCycles high kept) := by
  have loopSpec (fuel : Nat) (cs : List Placed) (act : Mask) :
      let (kept, act') := partitionLoop high fuel cs act
      World.eval high ⟨kept, act'⟩ = World.eval high ⟨cs, act⟩ ∧
        (∀ c ∈ kept, leOpt 1 (activeCarrierSafeCycles high act' c)) ∧
        leOpt 1 (allPairsSafeCycles high kept) := by
    induction fuel generalizing cs act with
    | zero =>
      refine ⟨?_,fun _ h => by simp at h,by simp [allPairsSafeCycles,leOpt]⟩
      funext p
      have hp := congrFun (World.eval_toMask high ⟨cs, act⟩) p
      simpa [partitionLoop,World.eval,World.toMask,PlanarIndex.layer,merge] using hp
    | succ fuel ih =>
      unfold partitionLoop
      by_cases hsafe : allSafeOneCycle high cs act = true
      · rw [if_pos hsafe]
        simp only [allSafeOneCycle,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at hsafe
        exact ⟨rfl,
          fun c hc => leOpt_one_of_ne_some_zero (hsafe.1 c hc),
          leOpt_one_of_ne_some_zero hsafe.2⟩
      · rw [if_neg hsafe]
        dsimp only
        have hpeel := peelPass_eval high cs act 0 cs
        obtain ⟨hev,ha,hp⟩ := ih (peelPass high cs act 0 cs).1 (peelPass high cs act 0 cs).2
        exact ⟨hev.trans hpeel,ha,hp⟩
  exact loopSpec (w.carriers.length + 1) w.carriers w.active

/-- Advance `World` by 1 cycle (4 ticks): pull only colliding carriers into
    `active`, evolve `active` by 4 exact sparse steps, and fast-forward all
    remaining carriers by 1 cycle with 0 unit probes. -/
def World.stepCycle (high : Bool) (w : World) : World × Nat :=
  let (kept, act) := w.partitionSafe high
  let (act4, probes) := stepSparse4 (rasterRule high) act
  (⟨kept.map (Placed.jumpCycles high · 1), act4⟩, probes)

theorem World.stepCycle_exact (high : Bool) (w : World) :
    World.eval high (w.stepCycle high).1 = evolve (rasterRule high) 4 (w.eval high) := by
  obtain ⟨hpart,hact,hpairs⟩ := w.partitionSafe_spec high
  let kept := (w.partitionSafe high).1
  let act := (w.partitionSafe high).2
  change merge (maskConfig (stepSparse4 (rasterRule high) act).1)
      (PlanarIndex.layer (kept.map (Placed.jumpCycles high · 1)) (fun c => c.eval high)) =
    evolve (rasterRule high) 4 (w.eval high)
  rw [← hpart]
  change merge (maskConfig (stepSparse4 (rasterRule high) act).1)
      (PlanarIndex.layer (kept.map (Placed.jumpCycles high · 1)) (fun c => c.eval high)) =
    evolve (rasterRule high) 4 (merge (maskConfig act) (PlanarIndex.layer kept (fun c => c.eval high)))
  rw [stepSparse4_exact _ (quiet high),← allPairs_jump_exact high kept 1 hpairs,Nat.mul_one]
  symm
  apply merge_evolve _ (quiet high)
  intro s hs
  rw [allPairs_evolve high kept 1 hpairs s (by omega)]
  intro p q hp hq
  obtain ⟨c,hc,hcp⟩ := (PlanarIndex.layer_iff ..).mp hq
  exact activeCarrierSafeCycles_sound high act c 1 (hact c hc) s (by omega) p q hp hcp

/-- Macro-jump `Q` cycles (4*Q ticks) when `active` is empty and all carriers
    are certified safe for `Q` cycles. Costs 0 unit probes. -/
def World.macroJump (high : Bool) (w : World) (Q : Nat) : World :=
  ⟨w.carriers.map (Placed.jumpCycles high · Q), maskEmpty⟩

theorem World.macroJump_exact (high : Bool) (w : World) (Q : Nat)
    (empty : w.active.isEmpty = true)
    (safe : leOpt Q (allPairsSafeCycles high w.carriers)) :
    World.eval high (w.macroJump high Q) = evolve (rasterRule high) (4 * Q) (w.eval high) := by
  have actEmpty : maskConfig w.active = emptyConfig := by
    funext p
    apply Bool.eq_false_iff.mpr
    intro hp
    exact Std.TreeSet.isEmpty_iff_forall_not_mem.mp empty p hp
  have meEmpty : maskConfig maskEmpty = emptyConfig := by
    funext p
    apply Bool.eq_false_iff.mpr
    exact mem_maskEmpty
  have mergeEmpty (X : Config) : merge emptyConfig X = X := by
    funext p; simp [merge,emptyConfig]
  rw [World.eval,World.eval,World.macroJump,meEmpty,actEmpty,mergeEmpty,mergeEmpty]
  exact (allPairs_jump_exact high w.carriers Q safe).symm

/-! ### Automatic carrier recognition and fleeing-carrier extraction -/

/-- Candidate carrier templates ordered from settled outputs and still lifes
    to moving ships. -/
def extractKinds : List Kind :=
  [.settledOn, .settledOff, .block, .latch, .gliderSE, .data, .clock]

private def tryExtractOne (high : Bool) (w : World) : Option World :=
  extractKinds.findSome? fun k =>
    match (k.carrier high).seed with
    | [] => none
    | anchor :: _ =>
      w.active.toList.findSome? fun p =>
        let origin := sub p anchor
        let c : Placed := ⟨k, origin⟩
        let sc := c.cells high
        if sc.toList.all (fun z => w.active.contains z) then
          let rem := maskFilter w.active fun z => !sc.contains z
          if !(activeCarrierSafeCycles high rem c == some 0) then
            some ⟨c :: w.carriers, rem⟩
          else none
        else none

private theorem tryExtractOne_eval (high : Bool) (w w' : World)
    (hit : tryExtractOne high w = some w') :
    World.eval high w' = World.eval high w := by
  unfold tryExtractOne at hit
  obtain ⟨_,k,_,_,hk,_⟩ := List.findSome?_eq_some_iff.mp hit
  cases hseed : (k.carrier high).seed with
  | nil => rw [hseed] at hk; simp at hk
  | cons anchor rest =>
    rw [hseed] at hk
    obtain ⟨_,p,_,_,hp,_⟩ := List.findSome?_eq_some_iff.mp hk
    dsimp only at hp
    split at hp
    · rename_i hsub
      split at hp
      · injection hp with hw'
        subst hw'
        let origin := sub p anchor
        let c : Placed := ⟨k, origin⟩
        have subMem : ∀ z, c.eval high z = true → z ∈ w.active := by
          intro z hz
          have mz : z ∈ c.cells high := (Placed.mem_cells high c z).mpr hz
          exact List.all_eq_true.mp hsub z (Std.TreeSet.mem_toList.mpr mz)
        funext z
        apply Bool.eq_iff_iff.mpr
        simp only [World.eval,merge,maskConfig,PlanarIndex.layer,List.any_cons,Bool.or_eq_true]
        change ((z ∈ maskFilter w.active fun u => !(c.cells high).contains u) ∨
            (c.eval high z = true ∨ PlanarIndex.layer w.carriers (fun d => d.eval high) z = true)) ↔
          (z ∈ w.active ∨ PlanarIndex.layer w.carriers (fun d => d.eval high) z = true)
        rw [mem_maskFilter,Bool.not_eq_true']
        change ((z ∈ w.active ∧ (c.cells high).contains z = false) ∨ _) ↔ _
        by_cases hc : c.eval high z = true
        · have hzA := subMem z hc
          simp [hc,hzA]
        · have hzC : (c.cells high).contains z = false :=
            Bool.eq_false_iff.mpr fun h => hc ((Placed.mem_cells high c z).mp h)
          simp [hc,hzC]
      · simp at hp
    · simp at hp

private def extractLoop (high : Bool) : Nat → World → Nat → World × Nat
  | 0, w, count => (w, count)
  | fuel + 1, w, count =>
    match tryExtractOne high w with
    | none => (w, count)
    | some w' => extractLoop high fuel w' (count + 1)

/-- Repeatedly extract recognized settled or fleeing carriers from `w.active`
    into `w.carriers`. Always preserves `World.eval` identically. -/
def World.extractCarriers (high : Bool) (w : World) : World × Nat :=
  extractLoop high w.active.size w 0

theorem World.extractCarriers_eval (high : Bool) (w : World) :
    World.eval high (w.extractCarriers high).1 = w.eval high := by
  have loopEval (fuel : Nat) (cur : World) (cnt : Nat) :
      World.eval high (extractLoop high fuel cur cnt).1 = cur.eval high := by
    induction fuel generalizing cur cnt with
    | zero => rfl
    | succ fuel ih =>
      unfold extractLoop
      cases h : tryExtractOne high cur with
      | none => rfl
      | some w' => exact (ih w' (cnt + 1)).trans (tryExtractOne_eval high cur w' h)
  exact loopEval w.active.size w 0

/-- End-to-end adaptive cycle scheduler: automatically extracts settled or
    escaping carriers, performs 0-probe macro jumps when `active` is empty,
    and steps colliding components locally by 1 cycle when needed. -/
def World.runCycles (high : Bool) : Nat → World → World × RunStats
  | 0, w => (w, ⟨0, 0, 0, 0⟩)
  | cycles + 1, w =>
    let (w0, ext0) := w.extractCarriers high
    if w0.active.isEmpty then
      let avail := clampOpt (cycles + 1) (allPairsSafeCycles high w0.carriers)
      if 0 < avail then
        let jumped := w0.macroJump high avail
        let (wEnd, rest) := World.runCycles high (cycles + 1 - avail) jumped
        (wEnd, ⟨rest.unitProbes, rest.macroJumps + 1, rest.cyclesSkipped + avail, rest.extractions + ext0⟩)
      else
        let (wNext, probes) := w0.stepCycle high
        let (wEnd, rest) := World.runCycles high cycles wNext
        (wEnd, ⟨rest.unitProbes + probes, rest.macroJumps, rest.cyclesSkipped, rest.extractions + ext0⟩)
    else
      let (wNext, probes) := w0.stepCycle high
      let (wEnd, rest) := World.runCycles high cycles wNext
      (wEnd, ⟨rest.unitProbes + probes, rest.macroJumps, rest.cyclesSkipped, rest.extractions + ext0⟩)
termination_by c _ => c

/-- End-to-end whole-plane exactness of the adaptive cycle scheduler. -/
theorem World.runCycles_exact (high : Bool) (cycles : Nat) (w : World) :
    World.eval high (World.runCycles high cycles w).1 =
      evolve (rasterRule high) (4 * cycles) (w.eval high) := by
  induction cycles using Nat.strongRecOn generalizing w with
  | ind cycles ih =>
    cases cycles with
    | zero =>
      simp [World.runCycles,evolve]
    | succ cycles =>
      rw [World.runCycles]
      dsimp only
      have hext : (w.extractCarriers high).1.eval high = w.eval high := w.extractCarriers_eval high
      split
      · rename_i hempty
        split
        · rename_i hpos
          dsimp only
          have hle : clampOpt (cycles + 1) (allPairsSafeCycles high (w.extractCarriers high).1.carriers) ≤ cycles + 1 :=
            clampOpt_le_cap (cycles + 1) _
          have hsub := ih (cycles + 1 - clampOpt (cycles + 1) (allPairsSafeCycles high (w.extractCarriers high).1.carriers))
            (by omega) ((w.extractCarriers high).1.macroJump high (clampOpt (cycles + 1) (allPairsSafeCycles high (w.extractCarriers high).1.carriers)))
          have hjump := (w.extractCarriers high).1.macroJump_exact high
            (clampOpt (cycles + 1) (allPairsSafeCycles high (w.extractCarriers high).1.carriers)) hempty
            (clampOpt_leOpt (cycles + 1) _)
          have hsum : 4 * clampOpt (cycles + 1) (allPairsSafeCycles high (w.extractCarriers high).1.carriers) +
              4 * (cycles + 1 - clampOpt (cycles + 1) (allPairsSafeCycles high (w.extractCarriers high).1.carriers)) =
              4 * (cycles + 1) := by omega
          rw [hsub,hjump,← evolve_add,hext,hsum]
        · dsimp only
          have hsub := ih cycles (by omega) ((w.extractCarriers high).1.stepCycle high).1
          have hstep := (w.extractCarriers high).1.stepCycle_exact high
          have hsum : 4 + 4 * cycles = 4 * (cycles + 1) := by omega
          rw [hsub,hstep,← evolve_add,hext,hsum]
      · dsimp only
        have hsub := ih cycles (by omega) ((w.extractCarriers high).1.stepCycle high).1
        have hstep := (w.extractCarriers high).1.stepCycle_exact high
        have hsum : 4 + 4 * cycles = 4 * (cycles + 1) := by omega
        rw [hsub,hstep,← evolve_add,hext,hsum]

/-- Zero-probe macro-jump guarantee: any quiet world whose carriers stay
    separated for `cycles` cycles completes in at most 1 macro jump and
    0 unit probes, regardless of how large `cycles` is (e.g., `10^100`). -/
theorem World.runCycles_quiet_zero_probes (high : Bool) (cycles : Nat) (w : World)
    (empty : w.active.isEmpty = true)
    (safe : leOpt cycles (allPairsSafeCycles high w.carriers)) :
    (World.runCycles high cycles w).2.unitProbes = 0 ∧
      (World.runCycles high cycles w).2.macroJumps ≤ 1 := by
  cases cycles with
  | zero => simp [World.runCycles]
  | succ cycles =>
    have szZero : w.active.size = 0 := mask_isEmpty_iff_size_zero.mp empty
    have extId : w.extractCarriers high = (w, 0) := by
      simp [World.extractCarriers,szZero,extractLoop]
    have havail : clampOpt (cycles + 1) (allPairsSafeCycles high w.carriers) = cycles + 1 := by
      cases h : allPairsSafeCycles high w.carriers with
      | none => rfl
      | some n =>
        rw [h] at safe
        simp only [leOpt] at safe
        simp only [clampOpt]
        omega
    rw [World.runCycles]
    simp only [extId,empty,ite_true,havail,Nat.succ_pos,Nat.sub_self,World.runCycles]
    exact ⟨trivial,Nat.le_refl 1⟩

/-- Advance by an arbitrary number of ticks `T` (not necessarily a multiple
    of 4): runs `T / 4` adaptive cycles, then evolves the final `T % 4`
    remainder ticks sparsely. -/
def World.run (high : Bool) (T : Nat) (w : World) : Mask × RunStats :=
  let (wMid, stats) := World.runCycles high (T / 4) w
  let rem := T % 4
  if rem == 0 then
    (wMid.toMask high, stats)
  else
    let rec finish (m : Mask) (probes : Nat) : Nat → Mask × Nat
      | 0 => (m, probes)
      | k + 1 => finish (stepSparse (rasterRule high) m) (probes + (expand 1 m).size) k
    let (mFinal, remProbes) := finish (wMid.toMask high) 0 rem
    (mFinal, ⟨stats.unitProbes + remProbes, stats.macroJumps, stats.cyclesSkipped, stats.extractions⟩)

/-- End-to-end whole-plane exactness of `World.run` for any target generation `T`. -/
theorem World.run_exact (high : Bool) (T : Nat) (w : World) :
    maskConfig (World.run high T w).1 = evolve (rasterRule high) T (w.eval high) := by
  have finishExact (m : Mask) (probes k : Nat) :
      maskConfig (World.run.finish high m probes k).1 = evolve (rasterRule high) k (maskConfig m) := by
    induction k generalizing m probes with
    | zero => rfl
    | succ k ih =>
      rw [World.run.finish,ih,stepSparse_exact _ (quiet high)]
      have h := evolve_add (rasterRule high) 1 k (maskConfig m)
      simpa only [show 1 + k = k + 1 by omega] using h.symm
  unfold World.run
  dsimp only
  split
  · rename_i hrem
    have h0 : T % 4 = 0 := beq_iff_eq.mp hrem
    rw [World.eval_toMask,World.runCycles_exact,show 4 * (T / 4) = T by omega]
  · rw [finishExact,World.eval_toMask,World.runCycles_exact,← evolve_add,
      show 4 * (T / 4) + T % 4 = T by omega]

/-- Build a `World` directly from any `H × K` `PlanarIndex` grid and sparse
    right-hand probe `(j, k)` with zero hand-coded schedule parameters. -/
def indexWorld (H K : Nat) (bits : Fin H → Fin K → Bool) (j : Fin H) (k : Fin K) : World :=
  let packets : List Placed :=
    (List.finRange H).flatMap fun j' =>
      (List.finRange K).flatMap fun k' =>
        if bits j' k' then [⟨.data, (-24 * (k'.val : Int), 16 * (j'.val : Int))⟩] else []
  let rightProbe : List Placed :=
    [⟨.latch, (0, 16 * (j.val : Int))⟩, ⟨.clock, (24 * (k.val : Int), 16 * (j.val : Int))⟩]
  ⟨rightProbe ++ packets, maskEmpty⟩

theorem indexWorld_eval (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) :
    (indexWorld H K bits j k).eval high =
      joinCols 0 (grid high H K bits) (probe high j k) := by
  rw [grid_probe_joinCols]
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [World.eval,indexWorld,maskConfig,merge,PlanarIndex.layer_iff,Bool.or_eq_true,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap,
    grid,lane,probe,selector,timer,packet,Placed.eval,Kind.carrier,Carrier.place,
    dataCarrier,clockCarrier,latchCarrier,shift,sub,Prod.fst,Prod.snd]
  have noEmpty : p ∉ maskEmpty := mem_maskEmpty
  change (p ∈ maskEmpty ∨ _) ↔ _
  simp only [noEmpty,false_or]
  constructor
  · rintro ⟨c,hc,hit⟩
    rcases hc with (rfl | rfl) | ⟨j',hj',k',hk',hc'⟩
    · right
      left
      exact hit
    · right
      right
      rw [show p.1 - 0 - 24 * (k.val : Int) = p.1 - 24 * (k.val : Int) by omega,
          show p.2 - 16 * (j.val : Int) - 0 = p.2 - 16 * (j.val : Int) by omega]
      exact hit
    · cases hbit : bits j' k'
      · simp [hbit] at hc'
      · simp only [hbit,ite_true,List.mem_singleton] at hc'
        subst hc'
        left
        refine ⟨j',hj',k',hk',?_⟩
        simp only [hbit,PlanarIndex.optional,ite_true,shift,sub,Prod.fst,Prod.snd] at hit ⊢
        rw [show p.1 - 0 - -24 * (k'.val : Int) = p.1 - -24 * (k'.val : Int) by omega,
            show p.2 - 16 * (j'.val : Int) - 0 = p.2 - 16 * (j'.val : Int) by omega]
        exact hit
  · rintro (⟨j',hj',k',hk',hit⟩ | (hl | hc))
    · cases hbit : bits j' k'
      · simp [hbit,PlanarIndex.optional,emptyConfig] at hit
      · simp only [hbit,PlanarIndex.optional,ite_true,shift,sub,Prod.fst,Prod.snd] at hit
        refine ⟨⟨.data,(-24 * (k'.val : Int), 16 * (j'.val : Int))⟩,
          Or.inr ⟨j',hj',k',hk',by simp [hbit]⟩,?_⟩
        rw [show p.1 - 0 - -24 * (k'.val : Int) = p.1 - -24 * (k'.val : Int) by omega,
            show p.2 - 16 * (j'.val : Int) - 0 = p.2 - 16 * (j'.val : Int) by omega] at hit
        exact hit
    · exact ⟨⟨.latch,(0,16 * (j.val : Int))⟩,Or.inl (Or.inl rfl),hl⟩
    · refine ⟨⟨.clock,(24 * (k.val : Int),16 * (j.val : Int))⟩,Or.inl (Or.inr rfl),?_⟩
      rw [show p.1 - 0 - 24 * (k.val : Int) = p.1 - 24 * (k.val : Int) by omega,
          show p.2 - 16 * (j.val : Int) - 0 = p.2 - 16 * (j.val : Int) by omega] at hc
      exact hc

end CVLab.PlanarSchedule
