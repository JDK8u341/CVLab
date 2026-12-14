import CVLab.PlanarIndexGrid
import CVLab.PlanarResidualSparse

namespace CVLab.PlanarIndex

open PlanarRaster PlanarResidual

/-! ### Bridging context-independent lower bounds and sparse residual repair

On the exact same H×K planar family where `PlanarIndexLower` proves any
static context-independent summary needs at least H×K bits, an adaptive
`Mesh` with `PlanarResidual` sparse repair tracks the exact whole-plane
evolution in:
- 0 probes during the initial flight jump [0, 48*k],
- a fixed O(1) number of unit-step probes during the 26-tick local collision
  (independent of H, K, j, k, extra, and all other H×K - 1 bits),
- 0 probes during the post-settlement jump [48*k+26, 48*k+26+extra].
-/

/-- Three-phase adaptive checkpoint mesh for reading slot k and jumping
    an arbitrary `extra` generations after settlement. -/
def indexMesh (high : Bool) (k extra : Nat) : Mesh where
  rule := rasterRule high
  duration
    | 0 => 48*k
    | n+1 => if n < 26 then 1 else extra

theorem indexMesh_time_zero (high : Bool) (k extra : Nat) :
    (indexMesh high k extra).time 0 = 0 := rfl

theorem indexMesh_time_one (high : Bool) (k extra : Nat) :
    (indexMesh high k extra).time 1 = 48*k := by
  simp [Mesh.time,indexMesh]

theorem indexMesh_time_mid (high : Bool) (k extra s : Nat) (bound : s ≤ 26) :
    (indexMesh high k extra).time (1+s) = 48*k + s := by
  induction s with
  | zero => simp [Mesh.time,indexMesh]
  | succ s ih =>
    have hlt : s < 26 := by omega
    rw [show 1+(s+1) = (1+s)+1 by omega,Mesh.time,ih (by omega),show 1+s = s+1 by omega]
    simp [indexMesh,hlt]
    omega

theorem indexMesh_time_settle (high : Bool) (k extra : Nat) :
    (indexMesh high k extra).time 27 = 48*k + 26 :=
  indexMesh_time_mid high k extra 26 (by omega)

theorem indexMesh_time_end (high : Bool) (k extra : Nat) :
    (indexMesh high k extra).time 28 = 48*k + 26 + extra := by
  rw [Mesh.time,indexMesh_time_settle]
  simp [indexMesh]

/-- Shift every coordinate in a sparse mask by `d`. -/
@[nospecialize] def shiftMask (d : Point) (s : Mask) : Mask :=
  Std.TreeSet.ofList (s.toList.map fun p => add p d)

theorem mem_shiftMask {d : Point} {s : Mask} {p : Point} :
    p ∈ shiftMask d s ↔ sub p d ∈ s := by
  simp only [shiftMask,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_map,Std.TreeSet.mem_toList]
  constructor
  · rintro ⟨q,hq,rfl⟩
    have eq : sub (add q d) d = q := by apply Prod.ext <;> simp [add,sub] <;> omega
    rw [eq]
    exact hq
  · intro hp
    refine ⟨sub p d,hp,?_⟩
    apply Prod.ext <;> simp [add,sub] <;> omega

theorem shiftMask_size (d : Point) (s : Mask) : (shiftMask d s).size = s.size := by
  have sub1 : (shiftMask d s).size ≤ s.size := by
    apply Nat.le_trans Std.TreeSet.size_ofList_le
    simp [Std.TreeSet.length_toList]
  have sub2 : s.size ≤ (shiftMask d s).size := by
    have h : s.size ≤ (shiftMask (-d.1,-d.2) (shiftMask d s)).size := by
      apply mask_size_le_of_subset
      intro p hp
      rw [mem_shiftMask,mem_shiftMask]
      have eq : sub (sub p (-d.1,-d.2)) d = p := by apply Prod.ext <;> simp [sub] <;> omega
      rw [eq]
      exact hp
    have h2 : (shiftMask (-d.1,-d.2) (shiftMask d s)).size ≤ (shiftMask d s).size := by
      apply Nat.le_trans Std.TreeSet.size_ofList_le
      simp [Std.TreeSet.length_toList]
    omega
  omega

/-- Finite bounding mask covering [-8, 12] × [0, 12] (21 × 13 = 273 sites). -/
def collisionBoxMask : Mask :=
  Std.TreeSet.ofList
    ((List.finRange 21).flatMap fun x =>
      (List.finRange 13).map fun y => ((x.val : Int) - 8, (y.val : Int)))

theorem mem_collisionBoxMask {p : Point} :
    p ∈ collisionBoxMask ↔ -8 ≤ p.1 ∧ p.1 ≤ 12 ∧ 0 ≤ p.2 ∧ p.2 ≤ 12 := by
  simp only [collisionBoxMask,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,
    List.mem_map]
  constructor
  · rintro ⟨x,_,y,_,rfl⟩
    have hx := x.isLt
    have hy := y.isLt
    simp only [Prod.fst,Prod.snd]
    omega
  · rintro ⟨a,b,c,d⟩
    refine ⟨⟨(p.1+8).toNat,by omega⟩,List.mem_ofFn.mpr ⟨_,rfl⟩,
      ⟨p.2.toNat,by omega⟩,List.mem_ofFn.mpr ⟨_,rfl⟩,?_⟩
    apply Prod.ext <;> simp only [Prod.fst,Prod.snd] <;> omega

theorem collisionBoxMask_size_le : collisionBoxMask.size ≤ 273 := by
  apply Nat.le_trans Std.TreeSet.size_ofList_le
  simp [List.length_flatMap,List.map_const']

/-- Expanded 1-cell halo of the collision box: [-9, 13] × [-1, 13] (23 × 15 = 345 sites). -/
def collisionHaloMask : Mask :=
  Std.TreeSet.ofList
    ((List.finRange 23).flatMap fun x =>
      (List.finRange 15).map fun y => ((x.val : Int) - 9, (y.val : Int) - 1))

theorem mem_collisionHaloMask {p : Point} :
    p ∈ collisionHaloMask ↔ -9 ≤ p.1 ∧ p.1 ≤ 13 ∧ -1 ≤ p.2 ∧ p.2 ≤ 13 := by
  simp only [collisionHaloMask,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,
    List.mem_map]
  constructor
  · rintro ⟨x,_,y,_,rfl⟩
    have hx := x.isLt
    have hy := y.isLt
    simp only [Prod.fst,Prod.snd]
    omega
  · rintro ⟨a,b,c,d⟩
    refine ⟨⟨(p.1+9).toNat,by omega⟩,List.mem_ofFn.mpr ⟨_,rfl⟩,
      ⟨(p.2+1).toNat,by omega⟩,List.mem_ofFn.mpr ⟨_,rfl⟩,?_⟩
    apply Prod.ext <;> simp only [Prod.fst,Prod.snd] <;> omega

theorem collisionHaloMask_size_le : collisionHaloMask.size ≤ 345 := by
  apply Nat.le_trans Std.TreeSet.size_ofList_le
  simp [List.length_flatMap,List.map_const']

/-- Local reference trace for the single colliding channel:
    exact at checkpoint 0 and 1, settled still life from checkpoint 2 onward. -/
def localRef (high on : Bool) (k : Nat) : Trace
  | (0,p) => reader high on k p
  | (1,p) => finitePattern (tile high on) p
  | (_+2,p) => finitePattern (settled high on) p

/-- The single initial defect mask of `localRef` at transition 1 → 2. -/
@[nospecialize] def localInitialDefect (high on : Bool) : Mask :=
  maskFilter collisionBoxMask fun p =>
    Bool.xor (finitePattern (settled high on) p) (step (rasterRule high) (finitePattern (tile high on)) p)

/-- Certified local channel tile: defects vanish at n = 0 (macro flight jump)
    and at every n ≥ 2 (settled still life). Only n = 1 has a finite defect mask. -/
def localChannelTile (high on : Bool) (k extra : Nat) : CertifiedTile (indexMesh high k extra) where
  trace := localRef high on k
  defects
    | 0 => maskEmpty
    | 1 => localInitialDefect high on
    | _+2 => maskEmpty
  exact := by
    intro n p
    cases n with
    | zero =>
      have h : (indexMesh high k extra).fire 0 (CVLab.layer (localRef high on k) 0) p =
          finitePattern (tile high on) p := by
        change evolve (rasterRule high) (48*k) (reader high on k) p = _
        rw [rendezvous]
      simp [mem_maskEmpty,defect,localRef,h]
    | succ n =>
      cases n with
      | zero =>
        rw [localInitialDefect,mem_maskFilter,mem_collisionBoxMask]
        have hfire : (indexMesh high k extra).fire 1 (CVLab.layer (localRef high on k) 1) p =
            step (rasterRule high) (finitePattern (tile high on)) p := rfl
        have hdef : defect (indexMesh high k extra) (localRef high on k) 1 p =
            Bool.xor (finitePattern (settled high on) p)
              (step (rasterRule high) (finitePattern (tile high on)) p) := by
          simp [defect,localRef,hfire]
        rw [hdef]
        constructor
        · exact And.right
        · intro hx
          refine ⟨?_,hx⟩
          by_cases hs : finitePattern (settled high on) p = true
          · have hb := settled_bounds high on p hs
            omega
          · have hsF : finitePattern (settled high on) p = false := Bool.eq_false_iff.mpr hs
            rw [hsF,Bool.false_xor] at hx
            have ht : evolve (rasterRule high) 1 (finitePattern (tile high on)) p = true := hx
            exact tile_sweep high on 1 (by omega) p ht
      | succ n =>
        have hfire : (indexMesh high k extra).fire (n+2) (CVLab.layer (localRef high on k) (n+2)) p =
            finitePattern (settled high on) p := by
          change evolve (rasterRule high) ((indexMesh high k extra).duration (n+2))
            (finitePattern (settled high on)) p = _
          rw [steady _ _ (settled_fixed high on)]
        simp [mem_maskEmpty,defect,localRef,hfire]

/-- Pure unit-step local collision residual (completely independent of H, K, j, k, extra). -/
def unitLocalRef (high on : Bool) : Trace
  | (0,p) => finitePattern (tile high on) p
  | (_+1,p) => finitePattern (settled high on) p

def unitLocalTile (high on : Bool) : CertifiedTile (unitMesh (rasterRule high)) where
  trace := unitLocalRef high on
  defects
    | 0 => localInitialDefect high on
    | _+1 => maskEmpty
  exact := by
    intro n p
    cases n with
    | zero =>
      rw [localInitialDefect,mem_maskFilter,mem_collisionBoxMask]
      have hdef : defect (unitMesh (rasterRule high)) (unitLocalRef high on) 0 p =
          Bool.xor (finitePattern (settled high on) p)
            (step (rasterRule high) (finitePattern (tile high on)) p) := rfl
      rw [hdef]
      constructor
      · exact And.right
      · intro hx
        refine ⟨?_,hx⟩
        by_cases hs : finitePattern (settled high on) p = true
        · have hb := settled_bounds high on p hs
          omega
        · have hsF : finitePattern (settled high on) p = false := Bool.eq_false_iff.mpr hs
          rw [hsF,Bool.false_xor] at hx
          exact tile_sweep high on 1 (by omega) p hx
    | succ n =>
      have hfire : (unitMesh (rasterRule high)).fire (n+1) (CVLab.layer (unitLocalRef high on) (n+1)) p =
          finitePattern (settled high on) p := by
        change step (rasterRule high) (finitePattern (settled high on)) p = _
        rw [settled_fixed high on]
      simp [mem_maskEmpty,defect,unitLocalRef,hfire]

/-- The exact constant probe count for repairing one local 26-tick collision.
    Depends ONLY on `(high, on)`, not on H, K, j, k, extra, or any other grid bits. -/
def collisionProbes (high on : Bool) : Nat :=
  let t := unitLocalTile high on
  totalProbes (unitMesh (rasterRule high)) t.trace t.defects maskEmpty 26

theorem unitLocal_residual_box (high on : Bool) (s : Nat) (bound : s ≤ 26) (p : Point)
    (mem : p ∈ residual (unitMesh (rasterRule high)) (unitLocalTile high on).trace
      (unitLocalTile high on).defects maskEmpty s) :
    p ∈ collisionBoxMask := by
  have exact := applied_exact.mp (residual_exact_clean (unitMesh (rasterRule high)) (unitLocalTile high on) s) p
  have ne := exact.mp mem
  rw [unit_time] at ne
  cases s with
  | zero =>
    exact (ne rfl).elim
  | succ s =>
    rw [mem_collisionBoxMask]
    change finitePattern (settled high on) p ≠ evolve (rasterRule high) (s+1) (finitePattern (tile high on)) p at ne
    cases hs : finitePattern (settled high on) p
    · cases he : evolve (rasterRule high) (s+1) (finitePattern (tile high on)) p
      · exact (ne (hs.trans he.symm)).elim
      · exact tile_sweep high on (s+1) bound p he
    · have hb := settled_bounds high on p hs
      omega

theorem collisionProbes_le (high on : Bool) : collisionProbes high on ≤ 25 * 345 := by
  let t := unitLocalTile high on
  have stepBound (s : Nat) (hs : s < 26) :
      stepProbes (unitMesh (rasterRule high)) t.trace t.defects maskEmpty s ≤
        if s = 0 then 0 else 345 := by
    cases s with
    | zero =>
      simp only [ite_true]
      exact Nat.le_of_eq (stepProbes_zero_of_empty _ _ _ _ 0 maskEmpty_size)
    | succ s =>
      simp only [Nat.succ_ne_zero,ite_false]
      have sub : ∀ p ∈ expand 1 (residual (unitMesh (rasterRule high)) t.trace t.defects maskEmpty (s+1)),
          p ∈ collisionHaloMask := by
        intro p hp
        obtain ⟨q,hq,near⟩ := mem_expand.mp hp
        have qbox := mem_collisionBoxMask.mp (unitLocal_residual_box high on (s+1) (by omega) q hq)
        exact mem_collisionHaloMask.mpr (by omega)
      exact Nat.le_trans (mask_size_le_of_subset sub) collisionHaloMask_size_le
  have acc (n : Nat) (hn : n ≤ 26) :
      totalProbes (unitMesh (rasterRule high)) t.trace t.defects maskEmpty n ≤
        (n - 1) * 345 := by
    induction n with
    | zero => simp [totalProbes]
    | succ n ih =>
      have prev := ih (by omega)
      have cur := stepBound n (by omega)
      simp only [totalProbes]
      cases n with
      | zero =>
        simp only [ite_true] at cur
        omega
      | succ n =>
        simp only [Nat.succ_ne_zero,ite_false] at cur
        omega
  exact acc 26 (by omega)

/-- All H×K - 1 non-addressed packets in the H×K grid. -/
def backgroundConfig (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) : Config :=
  merge
    (shift (0,16*(j.val : Int))
      (layer ((List.finRange K).filter (· != k))
        (fun i => optional (bits j i) (packet high i.val))))
    (layer ((List.finRange H).filter (· != j))
      (fun j' => shift (0,16*(j'.val : Int)) (lane high K (bits j'))))

private theorem finRange_nodup' (n : Nat) : (List.finRange n).Nodup := by
  rw [List.Nodup,List.pairwise_iff_getElem]
  intro a b ha hb hlt eq
  have h := congrArg Fin.val eq
  simp [List.getElem_finRange] at h
  omega

private theorem background_evolve (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) (t : Nat) :
    evolve (rasterRule high) t (joinCols 0 (grid high H K bits) (probe high j k)) =
      merge
        (evolve (rasterRule high) t (backgroundConfig high H K bits j k))
        (shift (0,16*(j.val : Int)) (evolve (rasterRule high) t (reader high (bits j k) k.val))) ∧
    Apart (evolve (rasterRule high) t (backgroundConfig high H K bits j k))
      (shift (0,16*(j.val : Int)) (evolve (rasterRule high) t (reader high (bits j k) k.val))) ∧
    Apart (evolve (rasterRule high) t (backgroundConfig high H K bits j k))
      (shift (0,16*(j.val : Int)) (finitePattern (settled high (bits j k)))) := by
  let sameRest := layer ((List.finRange K).filter (· != k))
    (fun i => optional (bits j i) (packet high i.val))
  let otherLanes := layer ((List.finRange H).filter (· != j))
    (fun j' => shift (0,16*(j'.val : Int)) (lane high K (bits j')))
  have bgEv (s : Nat) :
      evolve (rasterRule high) s (backgroundConfig high H K bits j k) =
        merge
          (shift (0,16*(j.val : Int))
            (layer ((List.finRange K).filter (· != k))
              (fun i => optional (bits j i) (evolve (rasterRule high) s (packet high i.val)))))
          (layer ((List.finRange H).filter (· != j))
            (fun j' => shift (0,16*(j'.val : Int)) (evolve (rasterRule high) s (lane high K (bits j'))))) := by
    have restEv (u : Nat) : evolve (rasterRule high) u sameRest =
        layer ((List.finRange K).filter (· != k))
          (fun i => optional (bits j i) (evolve (rasterRule high) u (packet high i.val))) := by
      rw [layer_evolve _ (quiet high) _ ((finRange_nodup' K).filter _)]
      · funext p; apply Bool.eq_iff_iff.mpr; simp only [layer_iff,optional_evolve]
      · intro w _ a _ b _ ne
        rw [optional_evolve,optional_evolve]
        intro p q ha hb
        exact packet_apart high (fun eq => ne (Fin.ext eq)) w p q (optional_hit ha) (optional_hit hb)
    have otherEv (u : Nat) : evolve (rasterRule high) u otherLanes =
        layer ((List.finRange H).filter (· != j))
          (fun j' => shift (0,16*(j'.val : Int)) (evolve (rasterRule high) u (lane high K (bits j')))) := by
      rw [layer_evolve _ (quiet high) _ ((finRange_nodup' H).filter _)]
      · funext p; apply Bool.eq_iff_iff.mpr; simp only [layer_iff,evolve_shift]
      · intro w _ a _ b _ ne
        rw [evolve_shift,evolve_shift]
        intro p q ha hb near
        have h1 := lane_evolve_bounds high K (bits a) w _ ha
        have h2 := lane_evolve_bounds high K (bits b) w _ hb
        have hne : a.val ≠ b.val := fun eq => ne (Fin.ext eq)
        simp only [sub,Prod.snd] at h1 h2
        omega
    rw [backgroundConfig,merge_evolve _ (quiet high),evolve_shift,restEv,otherEv]
    intro u _
    rw [evolve_shift,restEv,otherEv]
    intro p q ha hb near
    obtain ⟨i,_,hi⟩ := (layer_iff ..).mp ha
    obtain ⟨j',hj',hjj⟩ := (layer_iff ..).mp hb
    have h1 := packet_bound high i.val u _ (optional_hit hi)
    have h2 := lane_evolve_bounds high K (bits j') u _ hjj
    have hne : j'.val ≠ j.val := fun eq =>
      (bne_iff_ne.mp (List.mem_filter.mp hj').2) (Fin.ext eq)
    simp only [sub,Prod.snd] at h1 h2
    omega
  refine ⟨?_,?_,?_⟩
  · rw [grid_probe_evolve,lane_selector_evolve,merge_shift,bgEv]
    funext p
    simp [merge,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]
  · rw [bgEv]
    intro p q ha hb near
    rcases Bool.or_eq_true_iff.mp ha with hsame | hother
    · obtain ⟨i,hi,hit⟩ := (layer_iff ..).mp hsame
      have ne : i.val ≠ k.val := fun eq =>
        (bne_iff_ne.mp (List.mem_filter.mp hi).2) (Fin.ext eq)
      exact reader_isolated high (bits j k) k.val i.val t ne _ _ (optional_hit hit) hb
        (by simp only [sub]; omega)
    · obtain ⟨j',hj',hit⟩ := (layer_iff ..).mp hother
      have ne : j'.val ≠ j.val := fun eq =>
        (bne_iff_ne.mp (List.mem_filter.mp hj').2) (Fin.ext eq)
      have h1 := lane_evolve_bounds high K (bits j') t _ hit
      have h2 := reader_bounds high (bits j k) k.val t _ hb
      simp only [sub,Prod.snd] at h1 h2
      omega
  · rw [bgEv]
    intro p q ha hb near
    have h2 := settled_bounds high (bits j k) _ hb
    rcases Bool.or_eq_true_iff.mp ha with hsame | hother
    · obtain ⟨i,_,hit⟩ := (layer_iff ..).mp hsame
      have h1 := packet_bound high i.val t _ (optional_hit hit)
      simp only [sub,Prod.snd] at h1 h2
      omega
    · obtain ⟨j',hj',hit⟩ := (layer_iff ..).mp hother
      have ne : j'.val ≠ j.val := fun eq =>
        (bne_iff_ne.mp (List.mem_filter.mp hj').2) (Fin.ext eq)
      have h1 := lane_evolve_bounds high K (bits j') t _ hit
      simp only [sub,Prod.snd] at h1 h2
      omega

/-- Whole-plane reference trace on `indexMesh`: exact fast-forwarded
    background merged with the shifted local channel reference. -/
def fullIndexRef (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) (extra : Nat) : Trace :=
  fun z => merge
    (evolve (rasterRule high) ((indexMesh high k.val extra).time z.1)
      (backgroundConfig high H K bits j k))
    (shift (0,16*(j.val : Int)) (CVLab.layer (localRef high (bits j k) k.val) z.1)) z.2

/-- Certified whole-plane tile for the H×K grid + probe on `indexMesh`.
    Only checkpoint transition 1 → 2 carries a defect mask, equal to the
    shifted local defect mask. -/
def fullIndexTile (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) (extra : Nat) : CertifiedTile (indexMesh high k.val extra) where
  trace := fullIndexRef high H K bits j k extra
  defects
    | 0 => maskEmpty
    | 1 => shiftMask (0,16*(j.val : Int)) (localInitialDefect high (bits j k))
    | _+2 => maskEmpty
  exact := by
    let m := indexMesh high k.val extra
    let bg := backgroundConfig high H K bits j k
    intro n p
    cases n with
    | zero =>
      have initEq : CVLab.layer (fullIndexRef high H K bits j k extra) 0 =
          joinCols 0 (grid high H K bits) (probe high j k) := by
        have h0 := (background_evolve high H K bits j k 0).1
        simpa [evolve,fullIndexRef,CVLab.layer,localRef,indexMesh_time_zero] using h0.symm
      have ev48 := (background_evolve high H K bits j k (48*k.val)).1
      rw [rendezvous] at ev48
      have fireEq : m.fire 0 (CVLab.layer (fullIndexRef high H K bits j k extra) 0) p =
          fullIndexRef high H K bits j k extra (1,p) := by
        change evolve (rasterRule high) (48*k.val) (CVLab.layer (fullIndexRef high H K bits j k extra) 0) p = _
        rw [initEq,ev48]
        simp only [fullIndexRef,indexMesh_time_one]
        rfl
      simp only [mem_maskEmpty,defect,false_iff]
      change Bool.xor (fullIndexRef high H K bits j k extra (1,p))
        (m.fire 0 (CVLab.layer (fullIndexRef high H K bits j k extra) 0) p) ≠ true
      rw [fireEq,Bool.xor_self]
      decide
    | succ n =>
      cases n with
      | zero =>
        rw [mem_shiftMask]
        have hbg := background_evolve high H K bits j k (48*k.val)
        have sep : Apart (evolve (rasterRule high) (48*k.val) bg)
            (shift (0,16*(j.val : Int)) (finitePattern (tile high (bits j k)))) := by
          have h := hbg.2.1
          rwa [rendezvous] at h
        have layer1 : CVLab.layer (fullIndexRef high H K bits j k extra) 1 =
            merge (evolve (rasterRule high) (48*k.val) bg)
              (shift (0,16*(j.val : Int)) (finitePattern (tile high (bits j k)))) := by
          funext q
          simp only [CVLab.layer,fullIndexRef,indexMesh_time_one]
          rfl
        have stepEq : m.fire 1 (CVLab.layer (fullIndexRef high H K bits j k extra) 1) =
            merge (evolve (rasterRule high) (48*k.val+1) bg)
              (shift (0,16*(j.val : Int)) (step (rasterRule high) (finitePattern (tile high (bits j k))))) := by
          rw [layer1]
          change step (rasterRule high) (merge (evolve (rasterRule high) (48*k.val) bg)
            (shift (0,16*(j.val : Int)) (finitePattern (tile high (bits j k))))) = _
          rw [merge_step _ (quiet high) _ _ sep,← evolve,step_shift]
        have bg1 := (background_evolve high H K bits j k (48*k.val+1))
        have disjSet : ∀ q, evolve (rasterRule high) (48*k.val+1) bg q = true →
            shift (0,16*(j.val : Int)) (finitePattern (settled high (bits j k))) q = false := by
          intro q hq
          apply Bool.eq_false_iff.mpr
          intro hs
          exact bg1.2.2 q q hq hs (by omega)
        have disjStep : ∀ q, evolve (rasterRule high) (48*k.val+1) bg q = true →
            shift (0,16*(j.val : Int)) (step (rasterRule high) (finitePattern (tile high (bits j k)))) q = false := by
          intro q hq
          apply Bool.eq_false_iff.mpr
          intro hs
          have hstep : shift (0,16*(j.val : Int))
              (evolve (rasterRule high) (48*k.val+1) (reader high (bits j k) k.val)) q = true := by
            rw [evolve_add,rendezvous]
            exact hs
          exact bg1.2.1 q q hq hstep (by omega)
        have defEq : defect m (fullIndexRef high H K bits j k extra) 1 p =
            defect m (localRef high (bits j k) k.val) 1 (sub p (0,16*(j.val : Int))) := by
          have t2 : m.time 2 = 48*k.val + 1 := indexMesh_time_mid high k.val extra 1 (by omega)
          change Bool.xor (merge (evolve (rasterRule high) (m.time 2) bg)
              (shift (0,16*(j.val : Int)) (finitePattern (settled high (bits j k)))) p)
              (m.fire 1 (CVLab.layer (fullIndexRef high H K bits j k extra) 1) p) = _
          rw [t2,stepEq]
          change Bool.xor (merge (evolve (rasterRule high) (48*k.val+1) bg)
              (shift (0,16*(j.val : Int)) (finitePattern (settled high (bits j k)))) p)
              (merge (evolve (rasterRule high) (48*k.val+1) bg)
              (shift (0,16*(j.val : Int)) (step (rasterRule high) (finitePattern (tile high (bits j k))))) p) = _
          by_cases hbgP : evolve (rasterRule high) (48*k.val+1) bg p = true
          · have h1 := disjSet p hbgP
            have h2 := disjStep p hbgP
            simp only [shift] at h1 h2
            simp [merge,hbgP,defect,localRef,m,Mesh.fire,indexMesh,CVLab.layer,h1]
            exact h2
          · have hbgF : evolve (rasterRule high) (48*k.val+1) bg p = false := Bool.eq_false_iff.mpr hbgP
            simp [merge,hbgF,defect,localRef,shift,m,Mesh.fire,indexMesh,CVLab.layer]
            rfl
        rw [defEq]
        exact (localChannelTile high (bits j k) k.val extra).exact 1 (sub p (0,16*(j.val : Int)))
      | succ n =>
        have sep : ∀ s < m.duration (n+2),
            Apart (evolve (rasterRule high) s (evolve (rasterRule high) (m.time (n+2)) bg))
              (evolve (rasterRule high) s (shift (0,16*(j.val : Int)) (finitePattern (settled high (bits j k))))) := by
          intro s _
          rw [← evolve_add,evolve_shift,steady _ _ (settled_fixed high (bits j k))]
          exact (background_evolve high H K bits j k (m.time (n+2)+s)).2.2
        have fireEq : m.fire (n+2) (CVLab.layer (fullIndexRef high H K bits j k extra) (n+2)) p =
            fullIndexRef high H K bits j k extra (n+3,p) := by
          change evolve (rasterRule high) (m.duration (n+2))
              (merge (evolve (rasterRule high) (m.time (n+2)) bg)
                (shift (0,16*(j.val : Int)) (finitePattern (settled high (bits j k))))) p = _
          rw [merge_evolve _ (quiet high) _ _ _ sep,← evolve_add,evolve_shift,
            steady _ _ (settled_fixed high (bits j k))]
          rfl
        simp only [mem_maskEmpty,defect,false_iff]
        have eqF : fullIndexRef high H K bits j k extra (n+3,p) =
            m.fire (n+2) (CVLab.layer (fullIndexRef high H K bits j k extra) (n+2)) p := fireEq.symm
        change Bool.xor (fullIndexRef high H K bits j k extra (n+3,p))
          (m.fire (n+2) (CVLab.layer (fullIndexRef high H K bits j k extra) (n+2)) p) ≠ true
        rw [eqF,Bool.xor_self]
        decide

/-- Exactness of the 3-phase sparse repair at the final checkpoint 28
    (physical time 48*k + 26 + extra): residual empties to zero, whole-plane
    evolution matches, and the seam readout equals bits j k. -/
theorem index_repair_exact (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) (extra : Nat) :
    let m := indexMesh high k.val extra
    let tile := fullIndexTile high H K bits j k extra
    let res := residual m tile.trace tile.defects maskEmpty
    applyBits (CVLab.layer tile.trace 28) (res 28) =
      evolve (rasterRule high) (48*k.val + 26 + extra)
        (joinCols 0 (grid high H K bits) (probe high j k)) ∧
    (res 27).size = 0 ∧
    (res 28).size = 0 ∧
    tile.trace (28,(0,16*(j.val : Int)+10)) = bits j k := by
  let m := indexMesh high k.val extra
  let tile := fullIndexTile high H K bits j k extra
  let res := residual m tile.trace tile.defects maskEmpty
  have initEq : CVLab.layer tile.trace 0 = joinCols 0 (grid high H K bits) (probe high j k) := by
    have h0 := (background_evolve high H K bits j k 0).1
    simpa [tile,fullIndexTile,fullIndexRef,CVLab.layer,localRef,indexMesh_time_zero,evolve] using h0.symm
  have ex27 : applyBits (CVLab.layer tile.trace 27) (res 27) =
      evolve (rasterRule high) (48*k.val + 26)
        (joinCols 0 (grid high H K bits) (probe high j k)) := by
    simpa only [m,indexMesh_time_settle,initEq] using residual_exact_clean m tile 27
  have ex28 : applyBits (CVLab.layer tile.trace 28) (res 28) =
      evolve (rasterRule high) (48*k.val + 26 + extra)
        (joinCols 0 (grid high H K bits) (probe high j k)) := by
    simpa only [m,indexMesh_time_end,initEq] using residual_exact_clean m tile 28
  have match27 : CVLab.layer tile.trace 27 =
      evolve (rasterRule high) (48*k.val + 26)
        (joinCols 0 (grid high H K bits) (probe high j k)) := by
    have h := (background_evolve high H K bits j k (48*k.val + 26)).1
    rw [reader_late high (bits j k) k.val (48*k.val + 26) (by omega)] at h
    funext p
    have hp := congrFun h.symm p
    simpa [tile,fullIndexTile,fullIndexRef,CVLab.layer,localRef,indexMesh_time_settle] using hp
  have res27Zero : (res 27).size = 0 := by
    apply mask_size_eq_zero_iff.mpr
    intro p hp
    have ne := (applied_exact.mp ex27 p).mp hp
    exact ne (congrFun match27 p)
  have res28Zero : (res 28).size = 0 := by
    have h := residual_step_empty_diff m tile.trace tile.defects maskEmpty 27 res27Zero
    simpa [tile,fullIndexTile,maskEmpty_size] using h
  have readBit : tile.trace (28,(0,16*(j.val : Int)+10)) = bits j k := by
    have h := congrFun (zero_size_bits res28Zero (CVLab.layer tile.trace 28)) (0,16*(j.val : Int)+10)
    have h2 := congrFun ex28 (0,16*(j.val : Int)+10)
    have hr := grid_readout high H K bits j k (48*k.val + 26 + extra) (by omega)
    exact (h.symm.trans h2).trans hr
  exact ⟨ex28,res27Zero,res28Zero,readBit⟩

/-- Total macro probes across the entire 3-phase adaptive schedule equal the
    fixed local constant `collisionProbes high (bits j k)` — completely
    independent of H, K, j, k, extra, and all other H×K - 1 grid bits! -/
theorem index_repair_probes_eq_local (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) (extra : Nat) :
    let m := indexMesh high k.val extra
    let tile := fullIndexTile high H K bits j k extra
    totalProbes m tile.trace tile.defects maskEmpty 28 = collisionProbes high (bits j k) := by
  let m := indexMesh high k.val extra
  let ft := fullIndexTile high H K bits j k extra
  let ut := unitLocalTile high (bits j k)
  let ures := residual (unitMesh (rasterRule high)) ut.trace ut.defects maskEmpty
  let fres := residual m ft.trace ft.defects maskEmpty
  have initEq : CVLab.layer ft.trace 0 = joinCols 0 (grid high H K bits) (probe high j k) := by
    have h0 := (background_evolve high H K bits j k 0).1
    simpa [ft,fullIndexTile,fullIndexRef,CVLab.layer,localRef,indexMesh_time_zero,evolve] using h0.symm
  have resShift (s : Nat) (bound : s ≤ 26) (p : Point) :
      p ∈ fres (1+s) ↔ sub p (0,16*(j.val : Int)) ∈ ures s := by
    have fex := applied_exact.mp (residual_exact_clean m ft (1+s)) p
    have uex := applied_exact.mp (residual_exact_clean (unitMesh (rasterRule high)) ut s)
      (sub p (0,16*(j.val : Int)))
    rw [fex,uex,indexMesh_time_mid high k.val extra s bound,initEq,unit_time]
    have ev := background_evolve high H K bits j k (48*k.val + s)
    have hrule : m.rule = rasterRule high := rfl
    have hurule : (unitMesh (rasterRule high)).rule = rasterRule high := rfl
    rw [hrule,hurule,ev.1]
    have rdr : evolve (rasterRule high) (48*k.val + s) (reader high (bits j k) k.val) =
        evolve (rasterRule high) s (finitePattern (tile high (bits j k))) := by
      rw [evolve_add,rendezvous]
    cases s with
    | zero =>
      simp only [Nat.add_zero] at rdr ⊢
      have hl : CVLab.layer ft.trace 1 p = merge (evolve (rasterRule high) (48*k.val) (backgroundConfig high H K bits j k))
          (shift (0,16*(j.val : Int)) (finitePattern (tile high (bits j k)))) p := by
        simp only [CVLab.layer,ft,fullIndexTile,fullIndexRef,indexMesh_time_one]
        rfl
      rw [hl,rdr]
      simp [ut,unitLocalTile,unitLocalRef,CVLab.layer,evolve]
    | succ s =>
      have tMid : m.time (s+2) = 48*k.val + (s+1) := by
        rw [show s+2 = 1+(s+1) by omega]
        exact indexMesh_time_mid high k.val extra (s+1) bound
      have bgDisj1 : ∀ q, evolve (rasterRule high) (48*k.val+(s+1)) (backgroundConfig high H K bits j k) q = true →
          shift (0,16*(j.val : Int)) (finitePattern (settled high (bits j k))) q = false := by
        intro q hq
        apply Bool.eq_false_iff.mpr fun hs => ev.2.2 q q hq hs (by omega)
      have bgDisj2 : ∀ q, evolve (rasterRule high) (48*k.val+(s+1)) (backgroundConfig high H K bits j k) q = true →
          shift (0,16*(j.val : Int)) (evolve (rasterRule high) (s+1) (finitePattern (tile high (bits j k)))) q = false := by
        intro q hq
        apply Bool.eq_false_iff.mpr fun hs =>
          ev.2.1 q q hq (by rw [rdr]; exact hs) (by omega)
      rw [show 1+(s+1) = s+2 by omega]
      change merge (evolve (rasterRule high) (m.time (s+2)) (backgroundConfig high H K bits j k))
          (shift (0,16*(j.val : Int)) (finitePattern (settled high (bits j k)))) p ≠
        merge (evolve (rasterRule high) (48*k.val+(s+1)) (backgroundConfig high H K bits j k))
          (shift (0,16*(j.val : Int)) (evolve (rasterRule high) (48*k.val+(s+1)) (reader high (bits j k) k.val))) p ↔
        finitePattern (settled high (bits j k)) (sub p (0,16*(j.val : Int))) ≠
          evolve (rasterRule high) (s+1) (finitePattern (tile high (bits j k))) (sub p (0,16*(j.val : Int)))
      rw [tMid,rdr]
      by_cases hbg : evolve (rasterRule high) (48*k.val+(s+1)) (backgroundConfig high H K bits j k) p = true
      · have d1 := bgDisj1 p hbg
        have d2 := bgDisj2 p hbg
        simp only [shift] at d1 d2
        simp [merge,hbg,d1,d2]
      · have hbgF : evolve (rasterRule high) (48*k.val+(s+1)) (backgroundConfig high H K bits j k) p = false :=
          Bool.eq_false_iff.mpr hbg
        simp [merge,hbgF,shift]
  have stepMatch (s : Nat) (bound : s < 26) :
      stepProbes m ft.trace ft.defects maskEmpty (1+s) =
        stepProbes (unitMesh (rasterRule high)) ut.trace ut.defects maskEmpty s := by
    have dur : m.duration (1+s) = 1 := by
      rw [show 1+s = s+1 by omega]
      change (if s < 26 then 1 else extra) = 1
      exact if_pos bound
    have memEq (p : Point) :
        p ∈ expand (m.duration (1+s)) (fres (1+s)) ↔
          p ∈ shiftMask (0,16*(j.val : Int)) (expand 1 (ures s)) := by
      rw [dur,mem_expand,mem_shiftMask,mem_expand]
      constructor
      · rintro ⟨q,hq,near⟩
        exact ⟨sub q (0,16*(j.val : Int)),(resShift s (by omega) q).mp hq,by simp [sub]; omega⟩
      · rintro ⟨q,hq,near⟩
        refine ⟨add q (0,16*(j.val : Int)),(resShift s (by omega) _).mpr ?_,by simp [add,sub] at near ⊢; omega⟩
        have eq : sub (add q (0,16*(j.val : Int))) (0,16*(j.val : Int)) = q := by
          apply Prod.ext <;> simp [add,sub] <;> omega
        rw [eq]
        exact hq
    have le1 : (expand (m.duration (1+s)) (fres (1+s))).size ≤
        (shiftMask (0,16*(j.val : Int)) (expand 1 (ures s))).size :=
      mask_size_le_of_subset fun p hp => (memEq p).mp hp
    have le2 : (shiftMask (0,16*(j.val : Int)) (expand 1 (ures s))).size ≤
        (expand (m.duration (1+s)) (fres (1+s))).size :=
      mask_size_le_of_subset fun p hp => (memEq p).mpr hp
    rw [shiftMask_size] at le1 le2
    exact Nat.le_antisymm le1 le2
  have step0 : stepProbes m ft.trace ft.defects maskEmpty 0 = 0 :=
    stepProbes_zero_of_empty m ft.trace ft.defects maskEmpty 0 maskEmpty_size
  have res27Zero : (fres 27).size = 0 := (index_repair_exact high H K bits j k extra).2.1
  have step27 : stepProbes m ft.trace ft.defects maskEmpty 27 = 0 :=
    stepProbes_zero_of_empty m ft.trace ft.defects maskEmpty 27 res27Zero
  have sumMatch (n : Nat) (hn : n ≤ 26) :
      totalProbes m ft.trace ft.defects maskEmpty (1+n) =
        totalProbes (unitMesh (rasterRule high)) ut.trace ut.defects maskEmpty n := by
    induction n with
    | zero =>
      simp [totalProbes,step0]
    | succ n ih =>
      rw [show 1+(n+1) = (1+n)+1 by omega,totalProbes,totalProbes,ih (by omega),
        stepMatch n (by omega)]
  change totalProbes m ft.trace ft.defects maskEmpty 27 +
    stepProbes m ft.trace ft.defects maskEmpty 27 = collisionProbes high (bits j k)
  rw [step27,Nat.add_zero]
  exact sumMatch 26 (by omega)

/-- Combined constant upper bound: at most 8,625 unit-step probes for ANY
    H, K, j, k, extra, and grid contents, in both Life and HighLife. -/
theorem index_repair_probes_le (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) (extra : Nat) :
    let m := indexMesh high k.val extra
    let tile := fullIndexTile high H K bits j k extra
    totalProbes m tile.trace tile.defects maskEmpty 28 ≤ 25 * 345 := by
  dsimp only
  rw [index_repair_probes_eq_local]
  exact collisionProbes_le high (bits j k)

end CVLab.PlanarIndex
