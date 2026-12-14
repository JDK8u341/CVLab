import CVLab.PlanarResidualCompose
import CVLab.Stack

namespace CVLab.PlanarResidual

/-- A certified tile together with a finite superset of its live cells
    at each checkpoint, enabling automatic sparse seam and overlap discovery. -/
structure SparseTile (m : Mesh) extends CertifiedTile m where
  active : Nat → Mask
  supported : ∀ n p, trace (n,p) = true → p ∈ active n

namespace SparseTile

private theorem sum_map_le {α : Type} (xs : List α) (f g : α → Nat) (le : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons,List.sum_cons]
    have h1 := le x List.mem_cons_self
    have h2 := ih fun y hy => le y (List.mem_cons_of_mem _ hy)
    omega

/-- Exact finite mismatch mask between two supported traces at checkpoint n. -/
@[nospecialize] def mismatchMask (A B : Trace) (suppA suppB : Mask) (n : Nat) : Mask :=
  maskFilter (maskUnion suppA suppB) fun q => A (n,q) != B (n,q)

theorem mem_mismatchMask {A B : Trace} {suppA suppB : Mask} {n : Nat}
    (covA : ∀ q, A (n,q) = true → q ∈ suppA)
    (covB : ∀ q, B (n,q) = true → q ∈ suppB) (q : Point) :
    q ∈ mismatchMask A B suppA suppB n ↔ A (n,q) ≠ B (n,q) := by
  rw [mismatchMask,mem_maskFilter,mem_maskUnion,bne_iff_ne]
  constructor
  · exact And.right
  · intro ne
    refine ⟨?_,ne⟩
    cases ha : A (n,q)
    · cases hb : B (n,q)
      · exact (ne (ha.trans hb.symm)).elim
      · exact Or.inr (covB q hb)
    · exact Or.inl (covA q ha)

/-- Boundary-crossing outputs affected by a finite mismatch set under
    a two-tile ownership predicate `inA`. -/
@[nospecialize] def boundaryPorts (d : Nat) (inA : SpacetimeSite → Bool) (n : Nat)
    (mismatch : Mask) : Mask :=
  Std.TreeSet.ofList (mismatch.toList.flatMap fun q =>
    (coneSquare q d).filter fun p => inA (n+1,p) != inA (n,q))

theorem mem_boundaryPorts {d : Nat} {inA : SpacetimeSite → Bool} {n : Nat}
    {mismatch : Mask} {p : Point} :
    p ∈ boundaryPorts d inA n mismatch ↔
      ∃ q ∈ mismatch, within d q p ∧ inA (n+1,p) ≠ inA (n,q) := by
  simp [boundaryPorts,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,
    Std.TreeSet.mem_toList,List.mem_filter,mem_coneSquare,bne_iff_ne]

theorem boundaryPorts_size (d : Nat) (inA : SpacetimeSite → Bool) (n : Nat) (mismatch : Mask) :
    (boundaryPorts d inA n mismatch).size ≤ (2*d+1)^2 * mismatch.size := by
  apply Nat.le_trans Std.TreeSet.size_ofList_le
  have h : (mismatch.toList.flatMap fun q =>
      (coneSquare q d).filter fun p => inA (n+1,p) != inA (n,q)).length ≤
      (mismatch.toList.flatMap fun q => coneSquare q d).length := by
    simp only [List.length_flatMap]
    exact sum_map_le _ _ _ fun q _ => List.length_filter_le _ _
  apply Nat.le_trans h
  simp [List.length_flatMap,length_coneSquare,List.map_const',Std.TreeSet.length_toList,Nat.mul_comm]

theorem boundaryPorts_complete (m : Mesh) (inA : SpacetimeSite → Bool)
    (A B : SparseTile m) (n : Nat) (p q : Point)
    (openPort : (CertifiedTile.pairAtlas inA A.trace B.trace).Port m n p q) :
    p ∈ boundaryPorts (m.duration n) inA n (mismatchMask A.trace B.trace (A.active n) (B.active n) n) := by
  have near := openPort.1
  have cross := (CertifiedTile.pairAtlas inA A.trace B.trace).cross openPort
  have neq : A.trace (n,q) ≠ B.trace (n,q) := by
    have h := openPort.2
    simp only [CertifiedTile.pairAtlas,Atlas.child,Atlas.stitch] at h cross
    cases hp : inA (n+1,p) <;> cases hq : inA (n,q) <;> simp [hp,hq] at h cross ⊢
    · exact Ne.symm h
    · exact h
  apply mem_boundaryPorts.mpr
  refine ⟨q,(mem_mismatchMask (A.supported n) (B.supported n) q).mpr neq,by omega,cross⟩

/-- Automatic compositional stitching of two sparse tiles along an arbitrary
    spacetime region predicate: both inherited defects and seam ports are
    computed automatically from the sparse active masks. -/
def stitch (m : Mesh) (inA : SpacetimeSite → Bool) (A B : SparseTile m) : SparseTile m where
  toCertifiedTile := CertifiedTile.stitchPair m inA A.toCertifiedTile B.toCertifiedTile
    (fun n => boundaryPorts (m.duration n) inA n
      (mismatchMask A.trace B.trace (A.active n) (B.active n) n))
    (fun n p q h => boundaryPorts_complete m inA A B n p q h)
  active := fun n =>
    maskUnion (maskFilter (A.active n) fun p => inA (n,p))
      (maskFilter (B.active n) fun p => !inA (n,p))
  supported := by
    intro n p hit
    simp only [CertifiedTile.stitchPair,CertifiedTile.stitch,Atlas.stitch,
      mem_maskUnion,mem_maskFilter,Bool.not_eq_true'] at hit ⊢
    cases h : inA (n,p)
    · simp only [h,ite_false] at hit
      exact Or.inr ⟨B.supported n p hit,rfl⟩
    · simp only [h,ite_true] at hit
      exact Or.inl ⟨A.supported n p hit,rfl⟩

/-- Stationary vertical half-plane cut: x < cut vs cut ≤ x. -/
def inLeft (cut : Int) (s : SpacetimeSite) : Bool := decide (s.2.1 < cut)

/-- Keep only sites within horizontal distance d of the vertical seam x = cut. -/
@[nospecialize] def collar (d : Nat) (cut : Int) (s : Mask) : Mask :=
  maskFilter s fun q => decide (cut - d ≤ q.1 ∧ q.1 < cut + d)

/-- Specialized port discovery along a vertical seam x = cut:
    sites outside the collar [cut - d, cut + d) are skipped before expansion. -/
@[nospecialize] def halfPlanePorts (d : Nat) (cut : Int) (n : Nat) (mismatch : Mask) : Mask :=
  boundaryPorts d (inLeft cut) n (collar d cut mismatch)

theorem halfPlanePorts_complete (m : Mesh) (cut : Int) (A B : SparseTile m) (n : Nat)
    (p q : Point) (openPort : (CertifiedTile.pairAtlas (inLeft cut) A.trace B.trace).Port m n p q) :
    p ∈ halfPlanePorts (m.duration n) cut n
      (mismatchMask A.trace B.trace (A.active n) (B.active n) n) := by
  have base := boundaryPorts_complete m (inLeft cut) A B n p q openPort
  obtain ⟨q',hq',near,cross⟩ := mem_boundaryPorts.mp base
  have inCollar : q' ∈ collar (m.duration n) cut
      (mismatchMask A.trace B.trace (A.active n) (B.active n) n) := by
    rw [collar,mem_maskFilter,decide_eq_true_eq]
    refine ⟨hq',?_⟩
    simp only [inLeft,ne_eq,decide_eq_decide] at cross
    omega
  exact mem_boundaryPorts.mpr ⟨q',inCollar,near,cross⟩

theorem halfPlanePorts_size (d : Nat) (cut : Int) (n : Nat) (mismatch : Mask) :
    (halfPlanePorts d cut n mismatch).size ≤ (2*d+1)^2 * (collar d cut mismatch).size :=
  boundaryPorts_size d (inLeft cut) n (collar d cut mismatch)

theorem halfPlanePorts_empty_of_clear (d : Nat) (cut : Int) (n : Nat) (mismatch : Mask)
    (clear : ∀ q ∈ mismatch, q.1 < cut - d ∨ cut + d ≤ q.1) :
    (halfPlanePorts d cut n mismatch).size = 0 := by
  have colZero : (collar d cut mismatch).size = 0 := by
    apply mask_size_eq_zero_iff.mpr
    intro q hq
    rw [collar,mem_maskFilter,decide_eq_true_eq] at hq
    have := clear q hq.1
    omega
  have bound := halfPlanePorts_size d cut n mismatch
  rw [colZero,Nat.mul_zero] at bound
  omega

/-- Half-plane sparse stitching using the thin collar filter. -/
def stitchHalfPlane (m : Mesh) (cut : Int) (A B : SparseTile m) : SparseTile m where
  toCertifiedTile := CertifiedTile.stitchPair m (inLeft cut) A.toCertifiedTile B.toCertifiedTile
    (fun n => halfPlanePorts (m.duration n) cut n
      (mismatchMask A.trace B.trace (A.active n) (B.active n) n))
    (fun n p q h => halfPlanePorts_complete m cut A B n p q h)
  active := fun n =>
    maskUnion (maskFilter (A.active n) fun p => inLeft cut (n,p))
      (maskFilter (B.active n) fun p => !inLeft cut (n,p))
  supported := by
    intro n p hit
    simp only [CertifiedTile.stitchPair,CertifiedTile.stitch,Atlas.stitch,
      mem_maskUnion,mem_maskFilter,Bool.not_eq_true'] at hit ⊢
    cases h : inLeft cut (n,p)
    · simp only [h,ite_false] at hit
      exact Or.inr ⟨B.supported n p hit,rfl⟩
    · simp only [h,ite_true] at hit
      exact Or.inl ⟨A.supported n p hit,rfl⟩

/-! ### Sparse superposition composition (no geometric cut required) -/

def mergeTrace (X Y : Trace) : Trace := fun z => X z || Y z

@[nospecialize] def footprint (d : Nat) (supp defMask : Mask) : Mask :=
  maskUnion (expand d supp) defMask

@[nospecialize] def overlap (m : Mesh) (A B : SparseTile m) (n : Nat) : Mask :=
  maskInter (footprint (m.duration n) (A.active n) (A.defects n))
    (footprint (m.duration n) (B.active n) (B.defects n))

private theorem evolve_empty_config (r : Rule) (quiet : r false 0 = false) (d : Nat) :
    evolve r d emptyConfig = emptyConfig := by
  induction d with
  | zero => rfl
  | succ d ih => rw [evolve,ih,step_empty r quiet]

private theorem dark_outside_expand (m : Mesh) (quiet : m.rule false 0 = false)
    (T : SparseTile m) (n : Nat) (p : Point) (out : p ∉ expand (m.duration n) (T.active n)) :
    m.fire n (layer T.trace n) p = false := by
  have agree : agreeWithin (m.duration n) p (layer T.trace n) emptyConfig := by
    intro q near
    apply Bool.eq_false_iff.mpr
    intro lit
    exact out (mem_expand.mpr ⟨q,T.supported n q lit,by omega⟩)
  rw [Mesh.fire,evolve_local m.rule (m.duration n) agree,evolve_empty_config m.rule quiet]
  rfl

private theorem trace_false_outside_footprint (m : Mesh) (quiet : m.rule false 0 = false)
    (T : SparseTile m) (n : Nat) (p : Point)
    (out : p ∉ footprint (m.duration n) (T.active n) (T.defects n)) :
    T.trace (n+1,p) = false := by
  have outExp : p ∉ expand (m.duration n) (T.active n) :=
    fun h => out (mem_maskUnion.mpr (Or.inl h))
  have outDef : p ∉ T.defects n :=
    fun h => out (mem_maskUnion.mpr (Or.inr h))
  have noDef : defect m T.trace n p = false :=
    Bool.eq_false_iff.mpr fun h => outDef ((T.exact n p).mpr h)
  have darkFire := dark_outside_expand m quiet T n p outExp
  simp only [defect,darkFire,Bool.xor_false] at noDef
  exact noDef

private theorem merge_fire_eq_left (m : Mesh) (A B : SparseTile m) (n : Nat) (p : Point)
    (outB : p ∉ expand (m.duration n) (B.active n)) :
    m.fire n (layer (mergeTrace A.trace B.trace) n) p = m.fire n (layer A.trace n) p := by
  apply evolve_local
  intro q near
  have bFalse : B.trace (n,q) = false := Bool.eq_false_iff.mpr fun lit =>
    outB (mem_expand.mpr ⟨q,B.supported n q lit,by omega⟩)
  change (A.trace (n,q) || B.trace (n,q)) = A.trace (n,q)
  simp [bFalse]

private theorem merge_fire_eq_right (m : Mesh) (A B : SparseTile m) (n : Nat) (p : Point)
    (outA : p ∉ expand (m.duration n) (A.active n)) :
    m.fire n (layer (mergeTrace A.trace B.trace) n) p = m.fire n (layer B.trace n) p := by
  apply evolve_local
  intro q near
  have aFalse : A.trace (n,q) = false := Bool.eq_false_iff.mpr fun lit =>
    outA (mem_expand.mpr ⟨q,A.supported n q lit,by omega⟩)
  change (A.trace (n,q) || B.trace (n,q)) = B.trace (n,q)
  simp [aFalse]

/-- Compositional superposition of two sparse tiles for any quiescent rule
    (Life or HighLife): defects outside the intersection of the two dilated
    footprints are inherited directly without any probes. -/
def compose (m : Mesh) (quiet : m.rule false 0 = false) (A B : SparseTile m) : SparseTile m where
  trace := mergeTrace A.trace B.trace
  defects := fun n =>
    refresh (maskUnion (A.defects n) (B.defects n)) (overlap m A B n)
      (defect m (mergeTrace A.trace B.trace) n)
  exact := by
    intro n p
    rw [mem_refresh]
    by_cases hit : p ∈ overlap m A B n
    · simp [hit]
    · simp only [hit,not_false_eq_true,and_true,false_and,or_false,mem_maskUnion]
      have notBoth : p ∉ footprint (m.duration n) (A.active n) (A.defects n) ∨
          p ∉ footprint (m.duration n) (B.active n) (B.defects n) := by
        by_cases ha : p ∈ footprint (m.duration n) (A.active n) (A.defects n)
        · exact Or.inr fun hb => hit (mem_maskInter.mpr ⟨ha,hb⟩)
        · exact Or.inl ha
      rcases notBoth with outA | outB
      · have outExpA : p ∉ expand (m.duration n) (A.active n) :=
          fun h => outA (mem_maskUnion.mpr (Or.inl h))
        have outDefA : p ∉ A.defects n :=
          fun h => outA (mem_maskUnion.mpr (Or.inr h))
        have aNext := trace_false_outside_footprint m quiet A n p outA
        have fireEq := merge_fire_eq_right m A B n p outExpA
        have defEq : defect m (mergeTrace A.trace B.trace) n p = defect m B.trace n p := by
          simp [defect,mergeTrace,aNext,fireEq]
        rw [defEq,← B.exact n p]
        simp [outDefA]
      · have outExpB : p ∉ expand (m.duration n) (B.active n) :=
          fun h => outB (mem_maskUnion.mpr (Or.inl h))
        have outDefB : p ∉ B.defects n :=
          fun h => outB (mem_maskUnion.mpr (Or.inr h))
        have bNext := trace_false_outside_footprint m quiet B n p outB
        have fireEq := merge_fire_eq_left m A B n p outExpB
        have defEq : defect m (mergeTrace A.trace B.trace) n p = defect m A.trace n p := by
          simp [defect,mergeTrace,bNext,fireEq]
        rw [defEq,← A.exact n p]
        simp [outDefB]
  active := fun n => maskUnion (A.active n) (B.active n)
  supported := by
    intro n p hit
    rw [mem_maskUnion]
    rcases Bool.or_eq_true_iff.mp hit with ha | hb
    · exact Or.inl (A.supported n p ha)
    · exact Or.inr (B.supported n p hb)

/-- When two exact sparse tiles stay separated by > 2*duration n at
    checkpoint n, their superposition has zero defects and costs zero probes. -/
theorem compose_defect_free (m : Mesh) (quiet : m.rule false 0 = false)
    (A B : SparseTile m) (n : Nat)
    (cleanA : (A.defects n).size = 0) (cleanB : (B.defects n).size = 0)
    (sep : ∀ u ∈ A.active n, ∀ v ∈ B.active n, ¬ within (2 * m.duration n) u v) :
    ((compose m quiet A B).defects n).size = 0 := by
  have noA : ∀ p, p ∉ A.defects n := mask_size_eq_zero_iff.mp cleanA
  have noB : ∀ p, p ∉ B.defects n := mask_size_eq_zero_iff.mp cleanB
  have ovZero : (overlap m A B n).size = 0 := by
    apply mask_size_eq_zero_iff.mpr
    intro p hp
    obtain ⟨ha,hb⟩ := mem_maskInter.mp hp
    rcases mem_maskUnion.mp ha with ha' | badA
    · rcases mem_maskUnion.mp hb with hb' | badB
      · obtain ⟨u,hu,du⟩ := mem_expand.mp ha'
        obtain ⟨v,hv,dv⟩ := mem_expand.mp hb'
        exact sep u hu v hv (by omega)
      · exact noB p badB
    · exact noA p badA
  apply mask_size_eq_zero_iff.mpr
  intro p hp
  have hp' := (refresh_empty_work ovZero _ p).mp hp
  rcases mem_maskUnion.mp hp' with ha | hb
  · exact noA p ha
  · exact noB p hb

theorem compose_defects_size_le (m : Mesh) (quiet : m.rule false 0 = false)
    (A B : SparseTile m) (n : Nat) :
    ((compose m quiet A B).defects n).size ≤
      (A.defects n).size + (B.defects n).size + (overlap m A B n).size := by
  have h1 := (refresh_cost (maskUnion (A.defects n) (B.defects n)) (overlap m A B n)
    (defect m (mergeTrace A.trace B.trace) n)).2
  have h2 := maskUnion_size_le (A.defects n) (B.defects n)
  simp only [compose]
  omega

end SparseTile

end CVLab.PlanarResidual
