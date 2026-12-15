import CVLab.PlanarAsync

namespace CVLab.PlanarSchedule

open PlanarSupport PlanarRaster PlanarIndex PlanarResidual

/-! ### Zero-template self-learning $D_4 \times \text{phase}$ memoization & async scheduler

Extends Round 4 (`PlanarDynamic` + `PlanarAsync`) with an initially-empty,
proof-carrying runtime memoization engine (`MemoState.empty` — ZERO pre-coded
shape templates!):

- `DynCarrier.transform (f : Frame)`: lifts any arbitrary-period `DynCarrier`
  across all 8 $D_4$ planar symmetries with 0 rule probes.
- `detectCarrierTrace`: records the exact phase trajectory `[m_0, ..., m_{P-1}]`
  already computed during periodicity search (0 extra `stepSparse` steps).
- `MemoTable`: whenever `detectCarrierTrace` certifies a new `DynCarrier` of
  period `P` online, `MemoTable.insertOrbit` immediately populates all up to
  `8 * P` symmetry-phase variants into the session table with 0 additional rule
  probes and erased per-entry soundness proofs (`MemoEntry.exact`). Every
  subsequent occurrence of any orientation or phase is recognized via pure
  `TreeMap` lookup + `maskEq` at **0 rule probes**.
- `NegSet`: $D_4$-closed negative cache of normalized non-periodic spark shapes
  that already failed `detectCarrierTrace` at `maxP ≤ 4` or full `maxP`,
  preventing repeated probing of recurring chaotic debris while preserving
  exactness trivially (non-detected components stay in `clusters`).
- `DynWorld.runMemoTicks`: threads `MemoState` across recursive asynchronous
  sub-universe splits so discoveries made in one sub-universe immediately
  accelerate all sibling sub-universes at 0 probes, proved exact for every
  `T : Nat` (`runMemoTicks_exact`, `runMemoMask_exact`, `memo_settled_forever`,
  `memo_settledCertifiedTile`).
-/

/-! ### $D_4$ dihedral group closure for arbitrary-period `DynCarrier` -/

/-- Apply planar symmetry `f : Frame` to every point of a finite `Mask`. -/
def maskTransform (f : Frame) (m : Mask) : Mask :=
  Std.TreeSet.ofList (m.toList.map f.place)

theorem maskTransform_eval (f : Frame) (m : Mask) :
    maskConfig (maskTransform f m) = maskConfig m ∘ f.read := by
  funext p
  apply Bool.eq_iff_iff.mpr
  change p ∈ Std.TreeSet.ofList (m.toList.map f.place) ↔ f.read p ∈ m
  rw [Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [Frame.read_place]
    exact Std.TreeSet.mem_toList.mp hq
  · intro hp
    exact ⟨f.read p,Std.TreeSet.mem_toList.mpr hp,Frame.place_read f p⟩

/-- Lift any arbitrary-period `DynCarrier` across any $D_4$ symmetry `f : Frame`
    with 0 rule probes. -/
def DynCarrier.transform {r : Rule} (f : Frame) (C : DynCarrier r) : DynCarrier r where
  seed := maskTransform f C.seed
  period := C.period
  pos := C.pos
  vel := f.place C.vel
  cycle := by
    rw [maskTransform_eval,evolve_reindex r f.read (frameRead_add f) (frameRead_moore f),C.cycle]
    funext p
    simp only [shift,Function.comp_apply,frameRead_sub,Frame.read_place]
  boxMin := frameBoxMin f C.boxMin C.boxMax
  boxMax := frameBoxMax f C.boxMin C.boxMax
  sweep := by
    intro s lt p hit
    rw [maskTransform_eval,evolve_reindex r f.read (frameRead_add f) (frameRead_moore f)] at hit
    have hb := C.sweep s lt (f.read p) hit
    exact frameBox_bound f C.boxMin C.boxMax p hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

/-! ### Trajectory-preserving online carrier detection (`detectCarrierTrace`) -/

/-- A proof-carrying phase snapshot recorded during `detectCarrierTrace`. -/
structure PhaseSnap (r : Rule) (seed : Mask) (bound : Nat) where
  step : Nat
  lt : step < bound
  mask : Mask
  exact : maskConfig mask = evolve r step (maskConfig seed)

private def liftSnaps {r : Rule} {seed : Mask} {b : Nat}
    (snaps : List (PhaseSnap r seed b)) : List (PhaseSnap r seed (b + 1)) :=
  snaps.map fun sn => ⟨sn.step, Nat.lt_succ_of_lt sn.lt, sn.mask, sn.exact⟩

private def detectLoopTrace (high : Bool) (seed : Mask) (lo0 : Point) (maxCells : Nat) :
    (fuel s probes : Nat) → (cur : Mask) → (lo hi : Point) →
    (hcur : maskConfig cur = evolve (rasterRule high) s (maskConfig seed)) →
    (hsweep : ∀ k ≤ s, ∀ p, evolve (rasterRule high) k (maskConfig seed) p = true →
      lo.1 ≤ p.1 ∧ p.1 ≤ hi.1 ∧ lo.2 ≤ p.2 ∧ p.2 ≤ hi.2) →
    (snaps : List (PhaseSnap (rasterRule high) seed (s + 1))) →
    Option (Σ C : DynCarrier (rasterRule high),
      PLift (C.seed = seed) × List (PhaseSnap (rasterRule high) seed C.period)) × Nat
  | 0, _, probes, _, _, _, _, _, _ => (none, probes)
  | fuel + 1, s, probes, cur, lo, hi, hcur, hsweep, snaps =>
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
          (some ⟨C, ⟨rfl⟩, snaps⟩, probes')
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
            let snaps' : List (PhaseSnap (rasterRule high) seed (s + 2)) :=
              ⟨s + 1, Nat.lt_succ_self (s + 1), next, hnext⟩ :: liftSnaps snaps
            detectLoopTrace high seed lo0 maxCells fuel (s + 1) probes' next b'.1 b'.2 hnext hsweep' snaps'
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
          let snaps' : List (PhaseSnap (rasterRule high) seed (s + 2)) :=
            ⟨s + 1, Nat.lt_succ_self (s + 1), next, hnext⟩ :: liftSnaps snaps
          detectLoopTrace high seed lo0 maxCells fuel (s + 1) probes' next b'.1 b'.2 hnext hsweep' snaps'

/-- Zero-template online certifier returning both the certified `DynCarrier` and
    its already-computed phase trajectory `[m_0, ..., m_{P-1}]` (0 extra probes). -/
def detectCarrierTrace (high : Bool) (maxP : Nat) (seed : Mask) :
    Option (Σ C : DynCarrier (rasterRule high),
      PLift (C.seed = seed) × List (PhaseSnap (rasterRule high) seed C.period)) × Nat :=
  match hb : maskBounds seed with
  | none => (none, 0)
  | some (lo0, hi0) =>
    let maxCells := if maxP ≤ 4 then 2 * seed.size + 4 else min 112 (2 * seed.size + 28)
    let initSnaps : List (PhaseSnap (rasterRule high) seed 1) := [⟨0, Nat.zero_lt_one, seed, rfl⟩]
    detectLoopTrace high seed lo0 maxCells maxP 0 0 seed lo0 hi0 rfl
      (fun k hk p hp => by
        have hk0 : k = 0 := by omega
        subst hk0
        exact maskBounds_sound seed lo0 hi0 hb p hp)
      initSnaps

/-! ### Self-learning proof-carrying $D_4 \times \text{phase}$ memoization tables -/

/-- A proof-carrying normalized carrier entry stored in the runtime `MemoTable`.
    The `exact` field is a `Prop` erased at runtime, guaranteeing every lookup
    hit is 100% sound at 0 rule probes. -/
structure MemoEntry (r : Rule) where
  carrier : DynCarrier r
  phase : Nat
  base : Point
  normMask : Mask
  exact : maskConfig normMask =
    shift (-base.1, -base.2) (evolve r (phase % carrier.period) (maskConfig carrier.seed))

abbrev MemoTable (r : Rule) := Std.TreeMap (List Point) (MemoEntry r) comparePointList
abbrev NegSet := Std.TreeSet (List Point) comparePointList

/-- Session learning state: starts completely empty (`MemoState.empty`),
    accumulating certified $D_4 \times \text{phase}$ positive carrier orbits and
    $D_4$-closed negative spark signatures during a run. -/
structure MemoState (high : Bool) where
  pos : MemoTable (rasterRule high)
  negFast : NegSet
  negDeep : NegSet
  learned : Nat

def MemoState.empty (high : Bool) : MemoState high :=
  ⟨Std.TreeMap.empty, Std.TreeSet.empty, Std.TreeSet.empty, 0⟩

/-- Canonical bounding-box normalized key for a finite mask. -/
def normKeyOf (m : Mask) (base : Point) : List Point :=
  m.toList.map fun p => sub p base

/-- Insert the full $D_4 \times \text{phase}$ orbit (up to `8 * C.period`
    normalized shapes) of a newly discovered `DynCarrier` into `MemoTable`,
    consuming 0 additional rule probes. -/
def MemoTable.insertOrbit {high : Bool} (tbl : MemoTable (rasterRule high))
    (seed : Mask) (C : DynCarrier (rasterRule high)) (hseed : C.seed = seed)
    (snaps : List (PhaseSnap (rasterRule high) seed C.period)) :
    MemoTable (rasterRule high) :=
  snaps.foldl (fun t (sn : PhaseSnap (rasterRule high) seed C.period) =>
    frames.foldl (fun t' f =>
      let mTrans := maskTransform f sn.mask
      match maskBounds mTrans with
      | none => t'
      | some (base, _) =>
        let key := normKeyOf mTrans base
        if t'.contains key then t'
        else
          let nMask := maskShift (-base.1, -base.2) mTrans
          let C' := C.transform f
          have hex : maskConfig nMask =
              shift (-base.1, -base.2) (evolve (rasterRule high) (sn.step % C'.period) (maskConfig C'.seed)) := by
            have hmod : sn.step % C'.period = sn.step := Nat.mod_eq_of_lt sn.lt
            rw [hmod]
            change maskConfig (maskShift (-base.1, -base.2) (maskTransform f sn.mask)) =
              shift (-base.1, -base.2) (evolve (rasterRule high) sn.step (maskConfig (maskTransform f C.seed)))
            rw [maskShift_eval,maskTransform_eval,maskTransform_eval,
                evolve_reindex (rasterRule high) f.read (frameRead_add f) (frameRead_moore f),
                sn.exact,hseed]
          t'.insert key ⟨C', sn.step, base, nMask, hex⟩) t) tbl

/-- Insert all 8 $D_4$ orientations of a non-periodic spark into a `NegSet`. -/
def NegSet.insertD4 (ns : NegSet) (m : Mask) : NegSet :=
  frames.foldl (fun acc f =>
    let mTrans := maskTransform f m
    match maskBounds mTrans with
    | none => acc
    | some (base, _) => acc.insert (normKeyOf mTrans base)) ns

/-- O(log |tbl|) zero-probe lookup of a component `comp` in `MemoTable`,
    verified cell-for-cell by `maskEq`. -/
def MemoTable.lookup {high : Bool} (tbl : MemoTable (rasterRule high)) (comp : Mask) :
    Option (DynPlaced (rasterRule high)) :=
  match maskBounds comp with
  | none => none
  | some (compMin, _) =>
    let key := normKeyOf comp compMin
    match tbl.get? key with
    | none => none
    | some entry =>
      if maskEq (maskShift (-compMin.1, -compMin.2) comp) entry.normMask then
        some ⟨entry.carrier, sub compMin entry.base, entry.phase⟩
      else
        none

theorem MemoTable.lookup_sound {high : Bool} (tbl : MemoTable (rasterRule high))
    (comp : Mask) (c : DynPlaced (rasterRule high)) (h : tbl.lookup comp = some c) :
    c.eval = maskConfig comp := by
  unfold MemoTable.lookup at h
  cases hb : maskBounds comp with
  | none => rw [hb] at h; simp at h
  | some p0 =>
    rcases p0 with ⟨compMin,hi⟩
    rw [hb] at h
    dsimp only at h
    cases hg : tbl.get? (normKeyOf comp compMin) with
    | none => rw [hg] at h; simp at h
    | some entry =>
      rw [hg] at h
      dsimp only at h
      cases heq : maskEq (maskShift (-compMin.1, -compMin.2) comp) entry.normMask with
      | false => rw [heq] at h; simp at h
      | true =>
        rw [heq] at h
        simp only [ite_true,Option.some.injEq] at h
        subst h
        have hmeq : maskConfig (maskShift (-compMin.1, -compMin.2) comp) = maskConfig entry.normMask :=
          maskEq_sound _ _ heq
        rw [maskShift_eval,entry.exact] at hmeq
        unfold DynPlaced.eval DynCarrier.place
        rw [evolve_shift]
        funext p
        have hp := congrFun hmeq (sub p compMin)
        simp only [shift] at hp ⊢
        have h1 : sub (sub p compMin) (-compMin.1, -compMin.2) = p := by
          apply Prod.ext <;> simp [sub] <;> omega
        have h2 : sub (sub p compMin) (-entry.base.1, -entry.base.2) =
            sub p (sub compMin entry.base) := by
          apply Prod.ext <;> simp [sub] <;> omega
        rw [h1,h2] at hp
        exact hp.symm

/-! ### Self-learning memoized discovery (`discoverMemo`) -/

private def detectCompsMemo (high : Bool) (maxP : Nat) (doLearn deep : Bool)
    (memo : MemoState high) :
    List Mask → List (DynPlaced (rasterRule high)) × List Mask × MemoState high × Nat × Nat
  | [] => ([], [], memo, 0, 0)
  | comp :: rest =>
    let (cs, us, memo1, hits1, probes1) := detectCompsMemo high maxP doLearn deep memo rest
    if comp.isEmpty then (cs, us, memo1, hits1, probes1)
    else
      match memo1.pos.lookup comp with
      | some c => (c :: cs, us, memo1, hits1 + 1, probes1)
      | none =>
        if !doLearn then (cs, comp :: us, memo1, hits1, probes1)
        else
          let pCap :=
            if deep then (if comp.size ≤ 56 then maxP else 0)
            else (if comp.size ≤ 14 then min maxP 4 else 0)
          if pCap == 0 then (cs, comp :: us, memo1, hits1, probes1)
          else
            match maskBounds comp with
            | none => (cs, comp :: us, memo1, hits1, probes1)
            | some (base, _) =>
              let key := normKeyOf comp base
              let skipNeg := if deep then memo1.negDeep.contains key
                else (memo1.negFast.contains key || memo1.negDeep.contains key)
              if skipNeg then (cs, comp :: us, memo1, hits1, probes1)
              else
                let normSeed := maskShift (-base.1, -base.2) comp
                let det := detectCarrierTrace high pCap normSeed
                match det.1 with
                | some ⟨C, ⟨hseed⟩, snaps⟩ =>
                  let pos' := memo1.pos.insertOrbit normSeed C hseed snaps
                  let memo2 : MemoState high := ⟨pos', memo1.negFast, memo1.negDeep, memo1.learned + 1⟩
                  let c : DynPlaced (rasterRule high) := ⟨C, base, 0⟩
                  (c :: cs, us, memo2, hits1, det.2 + probes1)
                | none =>
                  let memo2 : MemoState high :=
                    if deep then ⟨memo1.pos, memo1.negFast, memo1.negDeep.insertD4 normSeed, memo1.learned⟩
                    else ⟨memo1.pos, memo1.negFast.insertD4 normSeed, memo1.negDeep, memo1.learned⟩
                  (cs, comp :: us, memo2, hits1, det.2 + probes1)

private theorem detectCompsMemo_eval (high : Bool) (maxP : Nat) (doLearn deep : Bool)
    (memo : MemoState high) (comps : List Mask) :
    let r := detectCompsMemo high maxP doLearn deep memo comps
    merge (PlanarIndex.layer r.2.1 maskConfig) (PlanarIndex.layer r.1 (fun c => c.eval)) =
      PlanarIndex.layer comps maskConfig := by
  induction comps with
  | nil =>
    funext p; simp [detectCompsMemo,PlanarIndex.layer,merge]
  | cons comp rest ih =>
    unfold detectCompsMemo
    dsimp only
    let memo1 := (detectCompsMemo high maxP doLearn deep memo rest).2.2.1
    by_cases hempty : comp.isEmpty = true
    · rw [if_pos hempty,ih]
      funext p
      have hfalse : maskConfig comp p = false :=
        Bool.eq_false_iff.mpr (Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty p)
      simp [PlanarIndex.layer,List.any_cons,hfalse]
    · rw [if_neg hempty]
      cases hlook : memo1.pos.lookup comp with
      | some c =>
        have hsound := MemoTable.lookup_sound memo1.pos comp c hlook
        funext p
        have hp := congrFun ih p
        have hcp := congrFun hsound p
        simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
        rw [hcp]
        cases h1 : maskConfig comp p <;> simp [h1] at hp ⊢ <;> exact hp
      | none =>
        by_cases hlearn : (!doLearn) = true
        · rw [if_pos hlearn]
          funext p
          have hp := congrFun ih p
          simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
          cases h1 : maskConfig comp p <;> simp [h1] at hp ⊢ <;> exact hp
        · rw [if_neg hlearn]
          let pCap := if deep then (if comp.size ≤ 56 then maxP else 0)
            else (if comp.size ≤ 14 then min maxP 4 else 0)
          by_cases hp0 : (pCap == 0) = true
          · rw [if_pos hp0]
            funext p
            have hp := congrFun ih p
            simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
            cases h1 : maskConfig comp p <;> simp [h1] at hp ⊢ <;> exact hp
          · rw [if_neg hp0]
            cases hb : maskBounds comp with
            | none =>
              funext p
              have hp := congrFun ih p
              simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
              cases h1 : maskConfig comp p <;> simp [h1] at hp ⊢ <;> exact hp
            | some bpair =>
              rcases bpair with ⟨base,hi⟩
              dsimp only
              let skipNeg := if deep then memo1.negDeep.contains (normKeyOf comp base)
                else (memo1.negFast.contains (normKeyOf comp base) || memo1.negDeep.contains (normKeyOf comp base))
              by_cases hskip : skipNeg = true
              · rw [if_pos hskip]
                funext p
                have hp := congrFun ih p
                simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
                cases h1 : maskConfig comp p <;> simp [h1] at hp ⊢ <;> exact hp
              · rw [if_neg hskip]
                cases hdet : (detectCarrierTrace high pCap (maskShift (-base.1, -base.2) comp)).1 with
                | none =>
                  dsimp only
                  funext p
                  have hp := congrFun ih p
                  simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
                  cases h1 : maskConfig comp p <;> simp [h1] at hp ⊢ <;> exact hp
                | some res =>
                  rcases res with ⟨C,⟨hseed⟩,snaps⟩
                  dsimp only
                  have hsound : (⟨C, base, 0⟩ : DynPlaced (rasterRule high)).eval = maskConfig comp := by
                    unfold DynPlaced.eval DynCarrier.place
                    simp only [Nat.zero_mod,evolve]
                    rw [hseed,maskShift_eval,← shift_add]
                    have hzero : add base (-base.1, -base.2) = (0, 0) := by
                      apply Prod.ext <;> simp [add] <;> omega
                    rw [hzero]
                    funext p; simp [shift,sub]
                  funext p
                  have hp := congrFun ih p
                  have hcp := congrFun hsound p
                  simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
                  rw [hcp]
                  cases h1 : maskConfig comp p <;> simp [h1] at hp ⊢ <;> exact hp

private def detectWholeMemo (high : Bool) (maxP : Nat) (memo : MemoState high) :
    List Mask → List (DynPlaced (rasterRule high)) × List Mask × MemoState high × Nat × Nat
  | [] => ([], [], memo, 0, 0)
  | bm :: rest =>
    let (cs, us, memo1, hits1, probes1) := detectWholeMemo high maxP memo rest
    if bm.isEmpty then (cs, us, memo1, hits1, probes1)
    else
      match memo1.pos.lookup bm with
      | some c => (c :: cs, us, memo1, hits1 + 1, probes1)
      | none =>
        if bm.size > 56 then (cs, bm :: us, memo1, hits1, probes1)
        else
          match maskBounds bm with
          | none => (cs, bm :: us, memo1, hits1, probes1)
          | some (base, _) =>
            let normSeed := maskShift (-base.1, -base.2) bm
            let det := detectCarrierTrace high maxP normSeed
            match det.1 with
            | some ⟨C, ⟨hseed⟩, snaps⟩ =>
              let pos' := memo1.pos.insertOrbit normSeed C hseed snaps
              let memo2 : MemoState high := ⟨pos', memo1.negFast, memo1.negDeep, memo1.learned + 1⟩
              (⟨C, base, 0⟩ :: cs, us, memo2, hits1, det.2 + probes1)
            | none =>
              (cs, bm :: us, memo1, hits1, det.2 + probes1)

private theorem detectWholeMemo_eval (high : Bool) (maxP : Nat) (memo : MemoState high)
    (ms : List Mask) :
    let r := detectWholeMemo high maxP memo ms
    merge (PlanarIndex.layer r.2.1 maskConfig) (PlanarIndex.layer r.1 (fun c => c.eval)) =
      PlanarIndex.layer ms maskConfig := by
  induction ms with
  | nil => funext p; simp [detectWholeMemo,PlanarIndex.layer,merge]
  | cons bm rest ih =>
    unfold detectWholeMemo
    dsimp only
    let memo1 := (detectWholeMemo high maxP memo rest).2.2.1
    by_cases hempty : bm.isEmpty = true
    · rw [if_pos hempty,ih]
      funext p
      have hfalse : maskConfig bm p = false :=
        Bool.eq_false_iff.mpr (Std.TreeSet.isEmpty_iff_forall_not_mem.mp hempty p)
      simp [PlanarIndex.layer,List.any_cons,hfalse]
    · rw [if_neg hempty]
      cases hlook : memo1.pos.lookup bm with
      | some c =>
        have hsound := MemoTable.lookup_sound memo1.pos bm c hlook
        funext p
        have hp := congrFun ih p
        have hcp := congrFun hsound p
        simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
        rw [hcp]
        cases h1 : maskConfig bm p <;> simp [h1] at hp ⊢ <;> exact hp
      | none =>
        by_cases hbig : bm.size > 56
        · rw [if_pos hbig]
          funext p
          have hp := congrFun ih p
          simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
          cases h1 : maskConfig bm p <;> simp [h1] at hp ⊢ <;> exact hp
        · rw [if_neg hbig]
          cases hb : maskBounds bm with
          | none =>
            funext p
            have hp := congrFun ih p
            simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
            cases h1 : maskConfig bm p <;> simp [h1] at hp ⊢ <;> exact hp
          | some bpair =>
            rcases bpair with ⟨base,hi⟩
            dsimp only
            cases hdet : (detectCarrierTrace high maxP (maskShift (-base.1, -base.2) bm)).1 with
            | none =>
              dsimp only
              funext p
              have hp := congrFun ih p
              simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
              cases h1 : maskConfig bm p <;> simp [h1] at hp ⊢ <;> exact hp
            | some res =>
              rcases res with ⟨C,⟨hseed⟩,snaps⟩
              dsimp only
              have hsound : (⟨C, base, 0⟩ : DynPlaced (rasterRule high)).eval = maskConfig bm := by
                unfold DynPlaced.eval DynCarrier.place
                simp only [Nat.zero_mod,evolve]
                rw [hseed,maskShift_eval,← shift_add]
                have hzero : add base (-base.1, -base.2) = (0, 0) := by
                  apply Prod.ext <;> simp [add] <;> omega
                rw [hzero]
                funext p; simp [shift,sub]
              funext p
              have hp := congrFun ih p
              have hcp := congrFun hsound p
              simp only [merge,PlanarIndex.layer,List.any_cons] at hp ⊢
              rw [hcp]
              cases h1 : maskConfig bm p <;> simp [h1] at hp ⊢ <;> exact hp

private def filterSafeMemo (high : Bool)
    (existing allCands : List (DynPlaced (rasterRule high))) (uEnvs : List Envelope) :
    Nat → List (DynPlaced (rasterRule high)) →
    List (DynPlaced (rasterRule high)) × List Mask
  | _, [] => ([], [])
  | idx, c :: rest =>
    let (acc, bounced) := filterSafeMemo high existing allCands uEnvs (idx + 1) rest
    let okUnmatched := uEnvs.all fun env => leOptB 1 (dynEnvSafeTicks env c)
    let okExisting := existing.all fun e => leOptB 1 (dynPairSafeTicks c e)
    let okPeers := (List.finRange allCands.length).all fun j =>
      (j.val == idx) || leOptB 1 (dynPairSafeTicks c allCands[j])
    if okUnmatched && okExisting && okPeers then
      (c :: acc, bounced)
    else
      (acc, c.cells :: bounced)

private theorem filterSafeMemo_eval (high : Bool)
    (existing allCands : List (DynPlaced (rasterRule high))) (uEnvs : List Envelope)
    (idx : Nat) (cs : List (DynPlaced (rasterRule high))) :
    let (acc, bounced) := filterSafeMemo high existing allCands uEnvs idx cs
    merge (PlanarIndex.layer bounced maskConfig) (PlanarIndex.layer acc (fun c => c.eval)) =
      PlanarIndex.layer cs (fun c => c.eval) := by
  induction cs generalizing idx with
  | nil => funext p; simp [filterSafeMemo,PlanarIndex.layer,merge]
  | cons c rest ih =>
    unfold filterSafeMemo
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

private theorem layer_flatMap_split_memo (ms : List Mask) :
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

private theorem layer_append_memo {α : Type} (xs ys : List α) (F : α → Config) :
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

/-- Self-learning memoized discovery pass:
    - Always runs zero-probe `MemoTable.lookup` across all Chebyshev-2
      components so already-learned carriers (in any $D_4$ orientation or
      temporal phase) are peeled immediately on every cycle.
    - When `doLearn = true`, runs `detectCarrierTrace` on unknown components
      not in `negFast`/`negDeep`, inserting full $D_4 \times \text{phase}$
      orbits on hit and $D_4$ signatures on miss.
    - Includes memoized composite-bounce fallback for tight-box ash.
    Returns `(w', memo', discoveredCount, memoHits, detectProbes)`. -/
def DynWorld.discoverMemo {high : Bool} (maxP : Nat) (doLearn deep : Bool)
    (memo : MemoState high) (w : DynWorld high) :
    DynWorld high × MemoState high × Nat × Nat × Nat :=
  if w.clusters.isEmpty then (w, memo, 0, 0, 0)
  else
    let allComps := w.clusters.flatMap splitComponents
    let det1 := detectCompsMemo high maxP doLearn deep memo allComps
    let cands := det1.1
    let unmatched := det1.2.1
    let memo1 := det1.2.2.1
    let hits1 := det1.2.2.2.1
    let p1 := det1.2.2.2.2
    let uEnvs := unmatched.map clusterEnvelope
    let (accepted, bounced) := filterSafeMemo high w.carriers cands uEnvs 0 cands
    if bounced.isEmpty then
      let nextClusters := coalesceClustersK 4 unmatched
      (⟨accepted ++ w.carriers, nextClusters⟩, memo1, accepted.length, hits1, p1)
    else
      let bClusters := coalesceClustersK 4 bounced
      let compMaxP := if deep then maxP else min maxP 2
      let det2 := detectWholeMemo high compMaxP memo1 bClusters
      let compCands := det2.1
      let compUnmatched := det2.2.1
      let memo2 := det2.2.2.1
      let hits2 := det2.2.2.2.1
      let p2 := det2.2.2.2.2
      let uAll := unmatched ++ compUnmatched
      let uAllEnvs := uAll.map clusterEnvelope
      let kept1 := accepted ++ w.carriers
      let (accepted2, bounced2) := filterSafeMemo high kept1 compCands uAllEnvs 0 compCands
      let nextClusters := coalesceClustersK 4 (uAll ++ bounced2)
      (⟨accepted2 ++ kept1, nextClusters⟩, memo2, accepted.length + accepted2.length, hits1 + hits2, p1 + p2)

theorem DynWorld.discoverMemo_eval {high : Bool} (maxP : Nat) (doLearn deep : Bool)
    (memo : MemoState high) (w : DynWorld high) :
    (w.discoverMemo maxP doLearn deep memo).1.eval = w.eval := by
  unfold DynWorld.discoverMemo
  by_cases hempty : w.clusters.isEmpty = true
  · rw [if_pos hempty]
  · rw [if_neg hempty]
    dsimp only
    let allComps := w.clusters.flatMap splitComponents
    let det1 := detectCompsMemo high maxP doLearn deep memo allComps
    let flt1 := filterSafeMemo high w.carriers det1.1 (det1.2.1.map clusterEnvelope) 0 det1.1
    have hspl := layer_flatMap_split_memo w.clusters
    have hdet1 := detectCompsMemo_eval high maxP doLearn deep memo allComps
    have hflt1 := filterSafeMemo_eval high w.carriers det1.1 (det1.2.1.map clusterEnvelope) 0 det1.1
    by_cases hbEmpty : flt1.2.isEmpty = true
    · rw [if_pos hbEmpty]
      have hbnil : flt1.2 = [] := List.isEmpty_iff.mp hbEmpty
      unfold DynWorld.eval
      rw [coalesceClustersK_eval,layer_append_memo]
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
      let det2 := detectWholeMemo high compMaxP det1.2.2.1 bClusters
      let uAll := det1.2.1 ++ det2.2.1
      let kept1 := flt1.1 ++ w.carriers
      let flt2 := filterSafeMemo high kept1 det2.1 (uAll.map clusterEnvelope) 0 det2.1
      have hcoalB := coalesceClustersK_eval 4 flt1.2
      have hdet2 := detectWholeMemo_eval high compMaxP det1.2.2.1 bClusters
      have hflt2 := filterSafeMemo_eval high kept1 det2.1 (uAll.map clusterEnvelope) 0 det2.1
      unfold DynWorld.eval
      rw [coalesceClustersK_eval,layer_append_memo,layer_append_memo,layer_append_memo,layer_append_memo]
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

/-! ### Self-learning recursive asynchronous scheduler (`runMemoTicks`) -/

/-- Detailed statistics for self-learning memoized asynchronous runs. -/
structure MemoStats where
  evolveProbes : Nat
  detectProbes : Nat
  memoHits : Nat
  macroJumps : Nat
  ticksSkipped : Nat
  discoveries : Nat
  asyncSplits : Nat
  peakClusters : Nat
  deriving Repr

set_option linter.unusedVariables false in
/-- Self-learning recursive asynchronous divide-and-conquer tick scheduler:
    - Starts from any `MemoState` (typically `MemoState.empty` — ZERO templates!).
    - Splits decoupled sub-universes BEFORE discovery and threads the learned
      `MemoState` sequentially from `w₁` to `w₂` to `wMerged`, so every carrier
      orbit learned in one sub-universe accelerates all sibling sub-universes at
      0 rule probes.
    - On every active step (with `rem + 1 ≥ 4` or `stepIdx == 0`), runs
      zero-probe `MemoTable.lookup`; invokes online `detectCarrierTrace` only on
      unknown non-negative-cached components on even cycles (fast `≤ 14` cells)
      and every 16 cycles / `stepIdx == 0` (deep `≤ 56` cells). -/
def DynWorld.runMemoTicks (high : Bool) (maxP : Nat) :
    (rem : Nat) → Nat → MemoState high → DynWorld high →
    DynWorld high × MemoState high × MemoStats
  | 0, _, memo, w => (w, memo, ⟨0, 0, 0, 0, 0, 0, 0, w.clusters.length⟩)
  | rem + 1, stepIdx, memo, w =>
    match splitSubUniverse w with
    | some (w₁, w₂, H) =>
      if hlen : w₁.clusters.length < w.clusters.length ∧ w₂.clusters.length < w.clusters.length then
        let dt := min (rem + 1) H
        if hdt : 8 ≤ dt then
          let (w₁', memo₁, st₁) := DynWorld.runMemoTicks high maxP dt 0 memo w₁
          let (w₂', memo₂, st₂) := DynWorld.runMemoTicks high maxP dt 0 memo₁ w₂
          let wMerged := w₁'.union w₂'
          let (wEnd, memoEnd, stRest) := DynWorld.runMemoTicks high maxP (rem + 1 - dt) 0 memo₂ wMerged
          (wEnd, memoEnd,
            ⟨st₁.evolveProbes + st₂.evolveProbes + stRest.evolveProbes,
             st₁.detectProbes + st₂.detectProbes + stRest.detectProbes,
             st₁.memoHits + st₂.memoHits + stRest.memoHits,
             st₁.macroJumps + st₂.macroJumps + stRest.macroJumps,
             st₁.ticksSkipped + st₂.ticksSkipped + stRest.ticksSkipped,
             st₁.discoveries + st₂.discoveries + stRest.discoveries,
             1 + st₁.asyncSplits + st₂.asyncSplits + stRest.asyncSplits,
             max w.clusters.length (max (st₁.peakClusters + st₂.peakClusters) stRest.peakClusters)⟩)
        else
          let doScan := !w.clusters.isEmpty && (stepIdx == 0 || 4 ≤ rem + 1)
          let doLearn := (stepIdx % 2 == 0)
          let deep := (stepIdx % 16 == 0)
          let disc := if doScan then w.discoverMemo maxP doLearn deep memo else (w, memo, 0, 0, 0)
          let w0 := disc.1
          let memo0 := disc.2.1
          let discCount := disc.2.2.1
          let hits0 := disc.2.2.2.1
          let dProbes := disc.2.2.2.2
          let curC := w0.clusters.length
          if w0.clusters.isEmpty then
            let avail := clampOpt (rem + 1) (dynAllPairsSafeTicks w0.carriers)
            if hpos : 0 < avail then
              let jumped := w0.macroJump avail
              let (wEnd, memoEnd, rest) := DynWorld.runMemoTicks high maxP (rem + 1 - avail) 0 memo0 jumped
              (wEnd, memoEnd,
                ⟨rest.evolveProbes, dProbes + rest.detectProbes,
                 hits0 + rest.memoHits, rest.macroJumps + 1,
                 rest.ticksSkipped + avail, discCount + rest.discoveries,
                 rest.asyncSplits, max curC rest.peakClusters⟩)
            else
              let k := min (rem + 1) 4
              let (wNext, eProbes) := w0.stepTicks k
              let (wEnd, memoEnd, rest) := DynWorld.runMemoTicks high maxP (rem + 1 - k) (stepIdx + 1) memo0 wNext
              (wEnd, memoEnd,
                ⟨eProbes + rest.evolveProbes, dProbes + rest.detectProbes,
                 hits0 + rest.memoHits, rest.macroJumps, rest.ticksSkipped,
                 discCount + rest.discoveries, rest.asyncSplits,
                 max (max curC wNext.clusters.length) rest.peakClusters⟩)
          else
            let k := min (rem + 1) 4
            let (wNext, eProbes) := w0.stepTicks k
            let (wEnd, memoEnd, rest) := DynWorld.runMemoTicks high maxP (rem + 1 - k) (stepIdx + 1) memo0 wNext
            (wEnd, memoEnd,
              ⟨eProbes + rest.evolveProbes, dProbes + rest.detectProbes,
               hits0 + rest.memoHits, rest.macroJumps, rest.ticksSkipped,
               discCount + rest.discoveries, rest.asyncSplits,
               max (max curC wNext.clusters.length) rest.peakClusters⟩)
      else
        let k := min (rem + 1) 4
        let (wNext, eProbes) := w.stepTicks k
        let (wEnd, memoEnd, rest) := DynWorld.runMemoTicks high maxP (rem + 1 - k) (stepIdx + 1) memo wNext
        (wEnd, memoEnd,
          ⟨eProbes + rest.evolveProbes, rest.detectProbes,
           rest.memoHits, rest.macroJumps, rest.ticksSkipped,
           rest.discoveries, rest.asyncSplits,
           max (max w.clusters.length wNext.clusters.length) rest.peakClusters⟩)
    | none =>
      let doScan := !w.clusters.isEmpty && (stepIdx == 0 || 4 ≤ rem + 1)
      let doLearn := (stepIdx % 2 == 0)
      let deep := (stepIdx % 16 == 0)
      let disc := if doScan then w.discoverMemo maxP doLearn deep memo else (w, memo, 0, 0, 0)
      let w0 := disc.1
      let memo0 := disc.2.1
      let discCount := disc.2.2.1
      let hits0 := disc.2.2.2.1
      let dProbes := disc.2.2.2.2
      let curC := w0.clusters.length
      if w0.clusters.isEmpty then
        let avail := clampOpt (rem + 1) (dynAllPairsSafeTicks w0.carriers)
        if hpos : 0 < avail then
          let jumped := w0.macroJump avail
          let (wEnd, memoEnd, rest) := DynWorld.runMemoTicks high maxP (rem + 1 - avail) 0 memo0 jumped
          (wEnd, memoEnd,
            ⟨rest.evolveProbes, dProbes + rest.detectProbes,
             hits0 + rest.memoHits, rest.macroJumps + 1,
             rest.ticksSkipped + avail, discCount + rest.discoveries,
             rest.asyncSplits, max curC rest.peakClusters⟩)
        else
          let k := min (rem + 1) 4
          let (wNext, eProbes) := w0.stepTicks k
          let (wEnd, memoEnd, rest) := DynWorld.runMemoTicks high maxP (rem + 1 - k) (stepIdx + 1) memo0 wNext
          (wEnd, memoEnd,
            ⟨eProbes + rest.evolveProbes, dProbes + rest.detectProbes,
             hits0 + rest.memoHits, rest.macroJumps, rest.ticksSkipped,
             discCount + rest.discoveries, rest.asyncSplits,
             max (max curC wNext.clusters.length) rest.peakClusters⟩)
      else
        let k := min (rem + 1) 4
        let (wNext, eProbes) := w0.stepTicks k
        let (wEnd, memoEnd, rest) := DynWorld.runMemoTicks high maxP (rem + 1 - k) (stepIdx + 1) memo0 wNext
        (wEnd, memoEnd,
          ⟨eProbes + rest.evolveProbes, dProbes + rest.detectProbes,
           hits0 + rest.memoHits, rest.macroJumps, rest.ticksSkipped,
           discCount + rest.discoveries, rest.asyncSplits,
           max (max curC wNext.clusters.length) rest.peakClusters⟩)
termination_by rem _ _ w => (rem, w.clusters.length)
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

/-- End-to-end whole-plane exactness of the self-learning memoized asynchronous
    scheduler for EVERY target generation `rem : Nat` and ANY `MemoState`. -/
theorem DynWorld.runMemoTicks_exact (high : Bool) (maxP rem stepIdx : Nat)
    (memo : MemoState high) (w : DynWorld high) :
    (DynWorld.runMemoTicks high maxP rem stepIdx memo w).1.eval =
      evolve (rasterRule high) rem w.eval := by
  induction rem using Nat.strongRecOn generalizing stepIdx memo w with
  | ind rem ihRem =>
    have go : ∀ n, ∀ (stepIdx : Nat) (memo : MemoState high) (w : DynWorld high),
        w.clusters.length = n →
        (DynWorld.runMemoTicks high maxP rem stepIdx memo w).1.eval =
          evolve (rasterRule high) rem w.eval := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ihLen =>
        intro stepIdx memo w hlen
        cases rem with
        | zero =>
          simp [DynWorld.runMemoTicks,evolve]
        | succ rem =>
          have discEval (doScan doLearn deep : Bool) :
              (if doScan then w.discoverMemo maxP doLearn deep memo else (w, memo, 0, 0, 0)).1.eval =
                w.eval := by
            cases doScan
            · rfl
            · exact w.discoverMemo_eval maxP doLearn deep memo
          rw [DynWorld.runMemoTicks]
          cases hsplit : splitSubUniverse w with
          | none =>
            dsimp only
            let doScan := !w.clusters.isEmpty && (stepIdx == 0 || 4 ≤ rem + 1)
            let doLearn := (stepIdx % 2 == 0)
            let deep := (stepIdx % 16 == 0)
            let disc := if doScan then w.discoverMemo maxP doLearn deep memo else (w, memo, 0, 0, 0)
            let w0 := disc.1
            let memo0 := disc.2.1
            have hdisc : w0.eval = w.eval := discEval doScan doLearn deep
            by_cases hempty : w0.clusters.isEmpty = true
            · rw [if_pos hempty]
              have hnil : w0.clusters = [] := List.isEmpty_iff.mp hempty
              let avail := clampOpt (rem + 1) (dynAllPairsSafeTicks w0.carriers)
              by_cases hpos : 0 < avail
              · rw [dif_pos hpos]
                dsimp only
                have hle : avail ≤ rem + 1 := clampOpt_le_cap (rem + 1) _
                have hsub := ihRem (rem + 1 - avail) (by omega) 0 memo0 (w0.macroJump avail)
                have hjump := w0.macroJump_exact avail hnil (clampOpt_leOpt (rem + 1) _)
                have hsum : avail + (rem + 1 - avail) = rem + 1 := by omega
                rw [hsub,hjump,← evolve_add,hdisc,hsum]
              · rw [dif_neg hpos]
                dsimp only
                let k := min (rem + 1) 4
                have hsub := ihRem (rem + 1 - k) (by omega) (stepIdx + 1) memo0 (w0.stepTicks k).1
                have hstep := w0.stepTicks_exact k
                have hsum : k + (rem + 1 - k) = rem + 1 := by omega
                rw [hsub,hstep,← evolve_add,hdisc,hsum]
            · rw [if_neg hempty]
              dsimp only
              let k := min (rem + 1) 4
              have hsub := ihRem (rem + 1 - k) (by omega) (stepIdx + 1) memo0 (w0.stepTicks k).1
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
                have h1 : (DynWorld.runMemoTicks high maxP dt 0 memo w₁).1.eval =
                    evolve (rasterRule high) dt w₁.eval := by
                  by_cases hlt : dt < rem + 1
                  · exact ihRem dt hlt 0 memo w₁
                  · have heq : dt = rem + 1 := by omega
                    rw [heq]
                    exact ihLen w₁.clusters.length (by omega) 0 memo w₁ rfl
                have h2 : (DynWorld.runMemoTicks high maxP dt 0 (DynWorld.runMemoTicks high maxP dt 0 memo w₁).2.1 w₂).1.eval =
                    evolve (rasterRule high) dt w₂.eval := by
                  by_cases hlt : dt < rem + 1
                  · exact ihRem dt hlt 0 (DynWorld.runMemoTicks high maxP dt 0 memo w₁).2.1 w₂
                  · have heq : dt = rem + 1 := by omega
                    rw [heq]
                    exact ihLen w₂.clusters.length (by omega) 0 (DynWorld.runMemoTicks high maxP (rem + 1) 0 memo w₁).2.1 w₂ rfl
                have hrest := ihRem (rem + 1 - dt) (by omega) 0
                  (DynWorld.runMemoTicks high maxP dt 0 (DynWorld.runMemoTicks high maxP dt 0 memo w₁).2.1 w₂).2.1
                  ((DynWorld.runMemoTicks high maxP dt 0 memo w₁).1.union
                    (DynWorld.runMemoTicks high maxP dt 0 (DynWorld.runMemoTicks high maxP dt 0 memo w₁).2.1 w₂).1)
                have hunion := DynWorld.union_eval
                  (DynWorld.runMemoTicks high maxP dt 0 memo w₁).1
                  (DynWorld.runMemoTicks high maxP dt 0 (DynWorld.runMemoTicks high maxP dt 0 memo w₁).2.1 w₂).1
                have hdtH : dt ≤ H := Nat.min_le_right _ _
                have hsum : dt + (rem + 1 - dt) = rem + 1 := by omega
                rw [hrest,hunion,h1,h2,← hdec dt hdtH,hmerge,← evolve_add,hsum]
              · rw [dif_neg hdt]
                let doScan := !w.clusters.isEmpty && (stepIdx == 0 || 4 ≤ rem + 1)
                let doLearn := (stepIdx % 2 == 0)
                let deep := (stepIdx % 16 == 0)
                let disc := if doScan then w.discoverMemo maxP doLearn deep memo else (w, memo, 0, 0, 0)
                let w0 := disc.1
                let memo0 := disc.2.1
                have hdisc : w0.eval = w.eval := discEval doScan doLearn deep
                by_cases hempty : w0.clusters.isEmpty = true
                · rw [if_pos hempty]
                  have hnil : w0.clusters = [] := List.isEmpty_iff.mp hempty
                  let avail := clampOpt (rem + 1) (dynAllPairsSafeTicks w0.carriers)
                  by_cases hpos : 0 < avail
                  · rw [dif_pos hpos]
                    dsimp only
                    have hle : avail ≤ rem + 1 := clampOpt_le_cap (rem + 1) _
                    have hsub := ihRem (rem + 1 - avail) (by omega) 0 memo0 (w0.macroJump avail)
                    have hjump := w0.macroJump_exact avail hnil (clampOpt_leOpt (rem + 1) _)
                    have hsum : avail + (rem + 1 - avail) = rem + 1 := by omega
                    rw [hsub,hjump,← evolve_add,hdisc,hsum]
                  · rw [dif_neg hpos]
                    dsimp only
                    let k := min (rem + 1) 4
                    have hsub := ihRem (rem + 1 - k) (by omega) (stepIdx + 1) memo0 (w0.stepTicks k).1
                    have hstep := w0.stepTicks_exact k
                    have hsum : k + (rem + 1 - k) = rem + 1 := by omega
                    rw [hsub,hstep,← evolve_add,hdisc,hsum]
                · rw [if_neg hempty]
                  dsimp only
                  let k := min (rem + 1) 4
                  have hsub := ihRem (rem + 1 - k) (by omega) (stepIdx + 1) memo0 (w0.stepTicks k).1
                  have hstep := w0.stepTicks_exact k
                  have hsum : k + (rem + 1 - k) = rem + 1 := by omega
                  rw [hsub,hstep,← evolve_add,hdisc,hsum]
            · rw [dif_neg hclen]
              dsimp only
              let k := min (rem + 1) 4
              have hsub := ihRem (rem + 1 - k) (by omega) (stepIdx + 1) memo (w.stepTicks k).1
              have hstep := w.stepTicks_exact k
              have hsum : k + (rem + 1 - k) = rem + 1 := by omega
              rw [hsub,hstep,← evolve_add,hsum]
    exact go w.clusters.length stepIdx memo w rfl

/-- Zero-probe (0 evolve probes AND 0 detect probes) guarantee for quiet worlds. -/
theorem DynWorld.runMemoTicks_quiet_zero_probes (high : Bool) (maxP T stepIdx : Nat)
    (memo : MemoState high) (w : DynWorld high)
    (empty : w.clusters = [])
    (safe : leOpt T (dynAllPairsSafeTicks w.carriers)) :
    (DynWorld.runMemoTicks high maxP T stepIdx memo w).2.2.evolveProbes = 0 ∧
      (DynWorld.runMemoTicks high maxP T stepIdx memo w).2.2.detectProbes = 0 ∧
      (DynWorld.runMemoTicks high maxP T stepIdx memo w).2.2.macroJumps ≤ 1 := by
  cases T with
  | zero => simp [DynWorld.runMemoTicks]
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
    rw [DynWorld.runMemoTicks]
    simp only [hsplitNone,hempty,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,
      ite_true,havail,Nat.succ_pos,dif_pos,Nat.sub_self,DynWorld.runMemoTicks]
    exact ⟨trivial,trivial,Nat.le_refl 1⟩

/-- Zero-template entry point: start from a raw `Mask` and `MemoState.empty`. -/
def DynWorld.runMemoMask (high : Bool) (maxP T : Nat) (m : Mask) :
    DynWorld high × MemoState high × MemoStats :=
  DynWorld.runMemoTicks high maxP T 0 (MemoState.empty high) (DynWorld.fromMask high m)

theorem DynWorld.runMemoMask_exact (high : Bool) (maxP T : Nat) (m : Mask) :
    maskConfig (DynWorld.runMemoMask high maxP T m).1.toMask =
      evolve (rasterRule high) T (maskConfig m) := by
  unfold DynWorld.runMemoMask
  rw [DynWorld.eval_toMask,DynWorld.runMemoTicks_exact,DynWorld.eval_fromMask]

/-- Infinite-horizon asymptotic fate certificate for any self-learning memoized run. -/
theorem DynWorld.memo_settled_forever (high : Bool) (maxP N : Nat) (w : DynWorld high)
    (hEmpty : (DynWorld.runMemoTicks high maxP N 0 (MemoState.empty high) w).1.clusters = [])
    (hForever : dynAllPairsSafeTicks (DynWorld.runMemoTicks high maxP N 0 (MemoState.empty high) w).1.carriers = none) :
    ∀ dt : Nat,
      evolve (rasterRule high) (N + dt) w.eval =
        PlanarIndex.layer ((DynWorld.runMemoTicks high maxP N 0 (MemoState.empty high) w).1.carriers.map (·.jumpTicks dt))
          (fun c => c.eval) := by
  intro dt
  let wN := (DynWorld.runMemoTicks high maxP N 0 (MemoState.empty high) w).1
  have hN : wN.eval = evolve (rasterRule high) N w.eval :=
    DynWorld.runMemoTicks_exact high maxP N 0 (MemoState.empty high) w
  have hsafe : leOpt dt (dynAllPairsSafeTicks wN.carriers) := by
    rw [hForever]; trivial
  have hjump := wN.macroJump_exact dt hEmpty hsafe
  have hmergeNil (X : Config) : merge (PlanarIndex.layer ([] : List Mask) maskConfig) X = X := by
    funext p; simp [PlanarIndex.layer,merge]
  rw [DynWorld.eval,DynWorld.macroJump,hmergeNil] at hjump
  rw [evolve_add,← hN,← hjump]

/-- Universal zero-defect `PlanarResidual.CertifiedTile` bridge on EVERY adaptive
    `Mesh` with arbitrary step durations `stepDur : Nat → Nat`. -/
def DynWorld.memo_settledCertifiedTile (high : Bool) (maxP N : Nat) (w : DynWorld high)
    (hEmpty : (DynWorld.runMemoTicks high maxP N 0 (MemoState.empty high) w).1.clusters = [])
    (hForever : dynAllPairsSafeTicks (DynWorld.runMemoTicks high maxP N 0 (MemoState.empty high) w).1.carriers = none)
    (stepDur : Nat → Nat) :
    CertifiedTile ⟨rasterRule high, stepDur⟩ where
  trace := fun z =>
    let dt := (Mesh.mk (rasterRule high) stepDur).time z.1
    PlanarIndex.layer ((DynWorld.runMemoTicks high maxP N 0 (MemoState.empty high) w).1.carriers.map (·.jumpTicks dt))
      (fun c => c.eval) z.2
  defects := fun _ => maskEmpty
  exact := by
    have hlayer (k : Nat) :
        CVLab.layer (fun z =>
          let dt := (Mesh.mk (rasterRule high) stepDur).time z.1
          PlanarIndex.layer ((DynWorld.runMemoTicks high maxP N 0 (MemoState.empty high) w).1.carriers.map (·.jumpTicks dt))
            (fun c => c.eval) z.2) k =
        evolve (rasterRule high) (N + (Mesh.mk (rasterRule high) stepDur).time k) w.eval :=
      (DynWorld.memo_settled_forever high maxP N w hEmpty hForever
        ((Mesh.mk (rasterRule high) stepDur).time k)).symm
    intro n p
    have hfire : (Mesh.mk (rasterRule high) stepDur).fire n
        (CVLab.layer (fun z =>
          let dt := (Mesh.mk (rasterRule high) stepDur).time z.1
          PlanarIndex.layer ((DynWorld.runMemoTicks high maxP N 0 (MemoState.empty high) w).1.carriers.map (·.jumpTicks dt))
            (fun c => c.eval) z.2) n) p =
        CVLab.layer (fun z =>
          let dt := (Mesh.mk (rasterRule high) stepDur).time z.1
          PlanarIndex.layer ((DynWorld.runMemoTicks high maxP N 0 (MemoState.empty high) w).1.carriers.map (·.jumpTicks dt))
            (fun c => c.eval) z.2) (n + 1) p := by
      rw [hlayer n,hlayer (n + 1),Mesh.fire,← evolve_add]
      have hsum : N + (Mesh.mk (rasterRule high) stepDur).time n + stepDur n =
          N + (Mesh.mk (rasterRule high) stepDur).time (n + 1) := by
        change N + (Mesh.mk (rasterRule high) stepDur).time n + stepDur n =
          N + ((Mesh.mk (rasterRule high) stepDur).time n + stepDur n)
        omega
      rw [hsum]
    simp [mem_maskEmpty,defect,hfire,CVLab.layer]

end CVLab.PlanarSchedule
