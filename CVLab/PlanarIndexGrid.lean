import CVLab.PlanarIndexReader

namespace CVLab.PlanarIndex

open PlanarRaster

private theorem finRange_mem {n : Nat} (i : Fin n) : i ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  rw [List.Nodup,List.pairwise_iff_getElem]
  intro a b ha hb hlt eq
  have h := congrArg Fin.val eq
  simp [List.getElem_finRange] at h
  omega

/-- Paste a left half-plane (x < cut) and a right half-plane (cut ≤ x)
    along the vertical seam x = cut. -/
def joinCols (cut : Int) (left right : Config) : Config :=
  fun p => if p.1 < cut then left p else right p

theorem joinCols_eq_merge {cut : Int} {left right : Config}
    (hl : ∀ p, left p = true → p.1 < cut)
    (hr : ∀ p, right p = true → cut ≤ p.1) :
    joinCols cut left right = merge left right := by
  funext p
  by_cases side : p.1 < cut
  · have rfalse : right p = false := Bool.eq_false_iff.mpr fun h => by have := hr p h; omega
    simp [joinCols,merge,side,rfalse]
  · have lfalse : left p = false := Bool.eq_false_iff.mpr fun h => by have := hl p h; omega
    simp [joinCols,merge,side,lfalse]

private theorem merge_comm (X Y : Config) : merge X Y = merge Y X := by
  funext p; exact Bool.or_comm (X p) (Y p)

private theorem merge_assoc (X Y Z : Config) : merge (merge X Y) Z = merge X (merge Y Z) := by
  funext p; exact Bool.or_assoc (X p) (Y p) (Z p)

private theorem apart_optional_left {on : Bool} {X Y : Config} (h : Apart X Y) :
    Apart (optional on X) Y :=
  fun p q a b => h p q (optional_hit a) b

private theorem apart_optional_right {on : Bool} {X Y : Config} (h : Apart X Y) :
    Apart X (optional on Y) :=
  fun p q a b => h p q a (optional_hit b)

private theorem layer_split {I : Type} [DecidableEq I] (xs : List I) (F : I → Config)
    (k : I) (mem : k ∈ xs) :
    layer xs F = merge (F k) (layer (xs.filter (· != k)) F) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [merge,Bool.or_eq_true,layer_iff,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨i,hi,hit⟩
    by_cases eq : i = k
    · subst eq; exact Or.inl hit
    · exact Or.inr ⟨i,⟨hi,eq⟩,hit⟩
  · rintro (hit | ⟨i,⟨hi,_⟩,hit⟩)
    · exact ⟨k,mem,hit⟩
    · exact ⟨i,hi,hit⟩

private theorem vertical_apart {X Y : Config} {j₁ j₂ : Nat} (ne : j₁ ≠ j₂)
    (hX : ∀ p, X p = true → 0 ≤ p.2 ∧ p.2 ≤ 12)
    (hY : ∀ p, Y p = true → 0 ≤ p.2 ∧ p.2 ≤ 12) :
    Apart (shift (0,16*(j₁ : Int)) X) (shift (0,16*(j₂ : Int)) Y) := by
  intro p q a b near
  have hx := hX _ a
  have hy := hY _ b
  simp only [sub,Prod.snd] at hx hy
  omega

/-- One horizontal lane of K optional data packets, all strictly in x < 0. -/
def lane (high : Bool) (K : Nat) (bits : Fin K → Bool) : Config :=
  layer (List.finRange K) (fun i => optional (bits i) (packet high i.val))

theorem packet_init_bounds (high : Bool) (i : Nat) (p : Point)
    (hit : packet high i p = true) :
    -24*(i : Int)-8 ≤ p.1 ∧ p.1 ≤ -24*(i : Int)-1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 4 := by
  unfold packet shift finitePattern at hit
  have mem := List.contains_iff_mem.mp hit
  have hb := data_init_bounds high _ mem
  simp only [sub,Prod.fst,Prod.snd] at hb
  omega

theorem lane_init_bounds (high : Bool) (K : Nat) (bits : Fin K → Bool) (p : Point)
    (hit : lane high K bits p = true) :
    -(24*(K : Int)) ≤ p.1 ∧ p.1 < 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ 4 := by
  obtain ⟨i,_,hi⟩ := (layer_iff ..).mp hit
  have hb := packet_init_bounds high i.val p (optional_hit hi)
  have hlt := i.isLt
  omega

theorem lane_evolve (high : Bool) (K : Nat) (bits : Fin K → Bool) (t : Nat) :
    evolve (rasterRule high) t (lane high K bits) =
      layer (List.finRange K) (fun i => optional (bits i) (evolve (rasterRule high) t (packet high i.val))) := by
  rw [lane,layer_evolve _ (quiet high) _ (finRange_nodup K)]
  · funext p
    apply Bool.eq_iff_iff.mpr
    simp only [layer_iff,optional_evolve]
  · intro s _ i _ j _ ne
    rw [optional_evolve,optional_evolve]
    exact apart_optional_left (apart_optional_right
      (packet_apart high (fun eq => ne (Fin.ext eq)) s))

theorem lane_evolve_bounds (high : Bool) (K : Nat) (bits : Fin K → Bool) (t : Nat) (p : Point)
    (hit : evolve (rasterRule high) t (lane high K bits) p = true) :
    1 ≤ p.2 ∧ p.2 ≤ 5 := by
  rw [lane_evolve] at hit
  obtain ⟨i,_,hi⟩ := (layer_iff ..).mp hit
  have hb := packet_bound high i.val t p (optional_hit hi)
  omega

theorem lane_selector_evolve (high : Bool) (K : Nat) (bits : Fin K → Bool) (k : Fin K) (t : Nat) :
    evolve (rasterRule high) t (merge (lane high K bits) (selector high k.val)) =
      merge (evolve (rasterRule high) t (reader high (bits k) k.val))
        (layer ((List.finRange K).filter (· != k))
          (fun i => optional (bits i) (evolve (rasterRule high) t (packet high i.val)))) := by
  let others := (List.finRange K).filter (· != k)
  let rest := layer others (fun i => optional (bits i) (packet high i.val))
  have splitCfg : merge (lane high K bits) (selector high k.val) =
      merge (reader high (bits k) k.val) rest := by
    rw [lane,layer_split (List.finRange K) _ k (finRange_mem k),
      merge_assoc,merge_comm rest,← merge_assoc]
    rfl
  have restEvolve (s : Nat) : evolve (rasterRule high) s rest =
      layer others (fun i => optional (bits i) (evolve (rasterRule high) s (packet high i.val))) := by
    rw [layer_evolve _ (quiet high) others ((finRange_nodup K).filter _)]
    · funext p
      apply Bool.eq_iff_iff.mpr
      simp only [layer_iff,optional_evolve]
    · intro u _ i _ j _ ne
      rw [optional_evolve,optional_evolve]
      exact apart_optional_left (apart_optional_right
        (packet_apart high (fun eq => ne (Fin.ext eq)) u))
  rw [splitCfg,merge_evolve _ (quiet high),restEvolve]
  intro s _
  rw [restEvolve]
  intro p q a b
  obtain ⟨i,hi,hit⟩ := (layer_iff ..).mp b
  have ne : i.val ≠ k.val := fun eq =>
    (bne_iff_ne.mp (List.mem_filter.mp hi).2) (Fin.ext eq)
  exact (reader_isolated high (bits k) k.val i.val s ne).flip p q a (optional_hit hit)

theorem lane_selector_bounds (high : Bool) (K : Nat) (bits : Fin K → Bool) (k : Fin K) (t : Nat)
    (p : Point) (hit : evolve (rasterRule high) t (merge (lane high K bits) (selector high k.val)) p = true) :
    0 ≤ p.2 ∧ p.2 ≤ 12 := by
  rw [lane_selector_evolve] at hit
  rcases Bool.or_eq_true_iff.mp hit with h | h
  · have := reader_bounds high (bits k) k.val t p h
    omega
  · obtain ⟨i,_,hi⟩ := (layer_iff ..).mp h
    have := packet_bound high i.val t p (optional_hit hi)
    omega

theorem lane_readout (high : Bool) (K : Nat) (bits : Fin K → Bool) (k : Fin K) (t : Nat)
    (late : 48*k.val+26 ≤ t) :
    evolve (rasterRule high) t (merge (lane high K bits) (selector high k.val)) (0,10) = bits k := by
  rw [lane_selector_evolve,merge,reader_late high (bits k) k.val t late,marker]
  have dark : layer ((List.finRange K).filter (· != k))
      (fun i => optional (bits i) (evolve (rasterRule high) t (packet high i.val))) (0,10) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨i,_,hi⟩ := (layer_iff ..).mp hit
    have := packet_bound high i.val t (0,10) (optional_hit hi)
    omega
  simp [dark]

/-- H independent horizontal lanes of K slots each, packed strictly in x < 0. -/
def grid (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool) : Config :=
  layer (List.finRange H) (fun j => shift (0,16*(j.val : Int)) (lane high K (bits j)))

/-- Right-half-plane address probe selecting lane j and slot k. -/
def probe (high : Bool) {H K : Nat} (j : Fin H) (k : Fin K) : Config :=
  shift (0,16*(j.val : Int)) (selector high k.val)

/-- Explicit finite cell list realizing the H×K left grid. -/
def gridPoints (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool) : List Point :=
  (List.finRange H).flatMap fun j =>
    (List.finRange K).flatMap fun k =>
      if bits j k then (data high).map (fun p => add p (-24*(k.val : Int),16*(j.val : Int))) else []

/-- Explicit finite cell list realizing the right probe (at most 19 live cells). -/
def probePoints (high : Bool) {H K : Nat} (j : Fin H) (k : Fin K) : List Point :=
  (latch high).map (fun p => add p (0,16*(j.val : Int))) ++
    (clock high).map (fun p => add p (24*(k.val : Int),16*(j.val : Int)))

theorem probePoints_exact (high : Bool) {H K : Nat} (j : Fin H) (k : Fin K) :
    finitePattern (probePoints high j k) = probe high j k := by
  unfold probePoints probe selector timer
  rw [← merge_lists,translate_finitePattern,translate_finitePattern,merge_shift,← shift_add]
  congr 1
  rw [show add (0,16*(j.val : Int)) (24*(k.val : Int),0) = (24*(k.val : Int),16*(j.val : Int))
    by apply Prod.ext <;> simp [add]]

theorem probePoints_length (high : Bool) {H K : Nat} (j : Fin H) (k : Fin K) :
    (probePoints high j k).length ≤ 19 := by
  simp only [probePoints,List.length_append,List.length_map]
  exact latch_clock_length high

theorem probePoints_right (high : Bool) {H K : Nat} (j : Fin H) (k : Fin K)
    (p : Point) (mem : p ∈ probePoints high j k) :
    0 ≤ p.1 ∧ p.1 ≤ 24*(k.val : Int)+12 ∧ 16*(j.val : Int)+8 ≤ p.2 ∧ p.2 ≤ 16*(j.val : Int)+12 := by
  simp only [probePoints,List.mem_append,List.mem_map] at mem
  rcases mem with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
  · have := latch_bounds high q (List.contains_iff_mem.mpr hq)
    simp only [add,Prod.fst,Prod.snd]; omega
  · have := clock_init_bounds high q hq
    simp only [add,Prod.fst,Prod.snd]; omega

theorem gridPoints_exact (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool) :
    finitePattern (gridPoints high H K bits) = grid high H K bits := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern,List.contains_iff_mem,gridPoints,List.mem_flatMap,finRange_mem,
    true_and,grid,lane,layer_iff,shift,packet]
  constructor
  · rintro ⟨j,k,hk⟩
    cases hbit : bits j k
    · simp [hbit] at hk
    · simp only [hbit,ite_true,List.mem_map] at hk
      obtain ⟨q,hq,rfl⟩ := hk
      refine ⟨j,k,?_⟩
      simp only [optional,hbit,ite_true,shift,finitePattern,List.contains_iff_mem]
      have eq : sub (sub (add q (-24*(k.val : Int),16*(j.val : Int))) (0,16*(j.val : Int)))
          (-24*(k.val : Int),0) = q := by
        apply Prod.ext <;> simp [add,sub] <;> omega
      rw [eq]
      exact hq
  · rintro ⟨j,k,hk⟩
    cases hbit : bits j k
    · simp [optional,hbit,emptyConfig] at hk
    · simp only [optional,hbit,ite_true,shift,finitePattern,List.contains_iff_mem] at hk
      refine ⟨j,k,?_⟩
      simp only [hbit,ite_true,List.mem_map]
      refine ⟨sub (sub p (0,16*(j.val : Int))) (-24*(k.val : Int),0),hk,?_⟩
      apply Prod.ext <;> simp [add,sub] <;> omega

theorem grid_left (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool) (p : Point)
    (hit : grid high H K bits p = true) :
    -(24*(K : Int)) ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 < 16*(H : Int) := by
  obtain ⟨j,_,hj⟩ := (layer_iff ..).mp hit
  have hb := lane_init_bounds high K (bits j) _ hj
  have hlt := j.isLt
  simp only [sub,Prod.fst,Prod.snd] at hb
  omega

theorem probe_right (high : Bool) {H K : Nat} (j : Fin H) (k : Fin K) (p : Point)
    (hit : probe high j k p = true) :
    0 ≤ p.1 ∧ p.1 ≤ 24*(k.val : Int)+12 ∧ 16*(j.val : Int)+8 ≤ p.2 ∧ p.2 ≤ 16*(j.val : Int)+12 := by
  rw [← probePoints_exact] at hit
  exact probePoints_right high j k p (List.contains_iff_mem.mp hit)

theorem grid_probe_joinCols (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) :
    joinCols 0 (grid high H K bits) (probe high j k) =
      merge (grid high H K bits) (probe high j k) :=
  joinCols_eq_merge
    (fun p h => (grid_left high H K bits p h).2.1)
    (fun p h => (probe_right high j k p h).1)

theorem grid_probe_evolve (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) (t : Nat) :
    evolve (rasterRule high) t (joinCols 0 (grid high H K bits) (probe high j k)) =
      merge
        (shift (0,16*(j.val : Int))
          (evolve (rasterRule high) t (merge (lane high K (bits j)) (selector high k.val))))
        (layer ((List.finRange H).filter (· != j))
          (fun j' => shift (0,16*(j'.val : Int)) (evolve (rasterRule high) t (lane high K (bits j'))))) := by
  let otherLanes := (List.finRange H).filter (· != j)
  let bg := layer otherLanes (fun j' => shift (0,16*(j'.val : Int)) (lane high K (bits j')))
  have splitCfg : joinCols 0 (grid high H K bits) (probe high j k) =
      merge (shift (0,16*(j.val : Int)) (merge (lane high K (bits j)) (selector high k.val))) bg := by
    rw [grid_probe_joinCols,grid,layer_split (List.finRange H) _ j (finRange_mem j),
      merge_assoc,merge_comm bg,← merge_assoc,probe,← merge_shift]
  have bgEvolve (s : Nat) : evolve (rasterRule high) s bg =
      layer otherLanes (fun j' => shift (0,16*(j'.val : Int)) (evolve (rasterRule high) s (lane high K (bits j')))) := by
    rw [layer_evolve _ (quiet high) otherLanes ((finRange_nodup H).filter _)]
    · funext p
      apply Bool.eq_iff_iff.mpr
      simp only [layer_iff,evolve_shift]
    · intro u _ a _ b _ ne
      rw [evolve_shift,evolve_shift]
      exact vertical_apart (fun eq => ne (Fin.ext eq))
        (fun p h => by have := lane_evolve_bounds high K (bits a) u p h; omega)
        (fun p h => by have := lane_evolve_bounds high K (bits b) u p h; omega)
  rw [splitCfg,merge_evolve _ (quiet high),evolve_shift,bgEvolve]
  intro s _
  rw [evolve_shift,bgEvolve]
  intro p q a b
  obtain ⟨j',hj',hit⟩ := (layer_iff ..).mp b
  have ne : j.val ≠ j'.val := fun eq =>
    (bne_iff_ne.mp (List.mem_filter.mp hj').2) (Fin.ext eq.symm)
  exact vertical_apart ne
    (lane_selector_bounds high K (bits j) k s)
    (fun z hz => by have := lane_evolve_bounds high K (bits j') s z hz; omega)
    p q a hit

/-- Exact all-size planar readout at any generation after the addressed
    collision settles. -/
theorem grid_readout (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) (t : Nat) (late : 48*k.val+26 ≤ t) :
    evolve (rasterRule high) t (joinCols 0 (grid high H K bits) (probe high j k))
      (0,16*(j.val : Int)+10) = bits j k := by
  rw [grid_probe_evolve,merge,shift]
  have coord : sub (0,16*(j.val : Int)+10) (0,16*(j.val : Int)) = (0,10) := by
    apply Prod.ext <;> simp [sub] <;> omega
  rw [coord,lane_readout high K (bits j) k t late]
  have bgFalse : layer ((List.finRange H).filter (· != j))
      (fun j' => shift (0,16*(j'.val : Int)) (evolve (rasterRule high) t (lane high K (bits j'))))
      (0,16*(j.val : Int)+10) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨j',hj',h⟩ := (layer_iff ..).mp hit
    have ne : j'.val ≠ j.val := fun eq =>
      (bne_iff_ne.mp (List.mem_filter.mp hj').2) (Fin.ext eq)
    have hb := lane_evolve_bounds high K (bits j') t _ h
    simp only [sub,Prod.snd] at hb
    omega
  simp [bgFalse]

/-- Uniform final generation T = 48*K works simultaneously for every
    address (j, k) in an H×K grid. -/
theorem grid_readout_uniform (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) :
    evolve (rasterRule high) (48*K) (joinCols 0 (grid high H K bits) (probe high j k))
      (0,16*(j.val : Int)+10) = bits j k :=
  grid_readout high H K bits j k (48*K) (by have := k.isLt; omega)

end CVLab.PlanarIndex
