import CVLab.PlanarTemporalCut
import CVLab.SlotInteraction

namespace CVLab.PlanarResidual

/-- Finite sparse bitmaps. A probe below means evaluation of one
    macro gate (nine-input local rule for duration one), not a unit-cost
    assumption on the bitmap. -/
abbrev Mask := Std.TreeSet Point

def maskEmpty : Mask := Std.TreeSet.ofList ([] : List Point)

theorem mem_maskEmpty {p : Point} : p ∉ maskEmpty := by
  simp [maskEmpty,Std.TreeSet.mem_ofList]

theorem maskEmpty_size : maskEmpty.size = 0 :=
  Nat.eq_zero_of_le_zero Std.TreeSet.size_ofList_le

theorem mask_size_eq_zero_iff {s : Mask} : s.size = 0 ↔ ∀ p, p ∉ s := by
  rw [← Std.TreeSet.length_toList,List.length_eq_zero_iff,List.eq_nil_iff_forall_not_mem]
  simp only [Std.TreeSet.mem_toList]

theorem mask_isEmpty_iff_size_zero {s : Mask} : s.isEmpty = true ↔ s.size = 0 := by
  rw [Std.TreeSet.isEmpty_iff_forall_not_mem,mask_size_eq_zero_iff]

@[nospecialize] def maskUnion (a b : Mask) : Mask :=
  Std.TreeSet.ofList (a.toList ++ b.toList)

theorem mem_maskUnion {a b : Mask} {p : Point} :
    p ∈ maskUnion a b ↔ p ∈ a ∨ p ∈ b := by
  simp [maskUnion,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_append,Std.TreeSet.mem_toList]

theorem maskUnion_size_le (a b : Mask) : (maskUnion a b).size ≤ a.size + b.size := by
  apply Nat.le_trans Std.TreeSet.size_ofList_le
  simp [List.length_append,Std.TreeSet.length_toList]

@[nospecialize] def maskFilter (s : Mask) (pred : Point → Bool) : Mask :=
  Std.TreeSet.ofList (s.toList.filter pred)

theorem mem_maskFilter {s : Mask} {pred : Point → Bool} {p : Point} :
    p ∈ maskFilter s pred ↔ p ∈ s ∧ pred p = true := by
  simp [maskFilter,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_filter,Std.TreeSet.mem_toList]

theorem maskFilter_size_le (s : Mask) (pred : Point → Bool) :
    (maskFilter s pred).size ≤ s.size := by
  apply Nat.le_trans Std.TreeSet.size_ofList_le
  rw [← Std.TreeSet.length_toList]
  exact List.length_filter_le pred s.toList

@[nospecialize] def maskInter (a b : Mask) : Mask :=
  maskFilter a fun p => b.contains p

theorem mem_maskInter {a b : Mask} {p : Point} :
    p ∈ maskInter a b ↔ p ∈ a ∧ p ∈ b := by
  rw [maskInter,mem_maskFilter]
  rfl

theorem maskInter_size_le_left (a b : Mask) : (maskInter a b).size ≤ a.size :=
  maskFilter_size_le a _

/-- Forget old answers in the work set and evaluate the predicate there
    once per distinct site. The old and replacement parts are disjoint. -/
@[nospecialize] def refresh (old work : Mask) (test : Point → Bool) : Mask :=
  Std.TreeSet.ofList ((old.toList.filter fun p => !work.contains p) ++ work.toList.filter test)

theorem mem_refresh {old work : Mask} {test : Point → Bool} {p : Point} :
    p ∈ refresh old work test ↔ (p ∈ old ∧ p ∉ work) ∨ (p ∈ work ∧ test p = true) := by
  simp only [refresh,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_append,List.mem_filter,
    Std.TreeSet.mem_toList,Bool.not_eq_true']
  change (_ ∧ work.contains p = false) ∨ _ ↔ (_ ∧ ¬ work.contains p = true) ∨ _
  rw [Bool.not_eq_true]

theorem unique_sites (s : Mask) : s.toList.Nodup := by
  apply List.Pairwise.imp _ (Std.TreeSet.distinct_toList (t := s))
  intro a b different eq
  subst b
  exact different Std.ReflCmp.compare_self

theorem mask_size_le_of_subset {u v : Mask} (sub : ∀ p ∈ u, p ∈ v) : u.size ≤ v.size := by
  have h : u.toList.length ≤ v.toList.length := by
    apply nodup_length_of_subset _ _ (unique_sites u)
    simpa only [Std.TreeSet.mem_toList] using sub
  simpa only [Std.TreeSet.length_toList] using h

private theorem covered {u v w : Mask} (sub : ∀ p ∈ u, p ∈ v ∨ p ∈ w) :
    u.size ≤ v.size + w.size := by
  have a : u.toList.length ≤ (v.toList ++ w.toList).length := by
    apply nodup_length_of_subset _ _ (unique_sites u)
    simpa only [Std.TreeSet.mem_toList,List.mem_append] using sub
  simpa only [List.length_append,Std.TreeSet.length_toList] using a

/-- Edits outside the work set are carried forward. In particular,
    many old bits cannot disappear for free. -/
theorem refresh_cost (old work : Mask) (test : Point → Bool) :
    old.size ≤ (refresh old work test).size + work.size ∧
      (refresh old work test).size ≤ old.size + work.size := by
  constructor
  · apply covered
    intro p prior
    by_cases inside : p ∈ work
    · exact Or.inr inside
    · exact Or.inl (mem_refresh.mpr (Or.inl ⟨prior,inside⟩))
  · apply covered
    intro p now
    exact (mem_refresh.mp now).imp And.left And.left

theorem refresh_empty_work {old work : Mask} (empty : work.size = 0) (test : Point → Bool) (p : Point) :
    p ∈ refresh old work test ↔ p ∈ old := by
  have none := mask_size_eq_zero_iff.mp empty p
  simp [mem_refresh,none]

/-- A mesh point is a checkpoint, not necessarily a physical generation.
    A macro probe means one exact output of the given duration. For
    length > 1 it is not assumed to cost one local rule evaluation. -/
structure Mesh where
  rule : Rule
  duration : Nat → Nat

def Mesh.time (m : Mesh) : Nat → Nat
  | 0 => 0
  | n+1 => m.time n + m.duration n

def Mesh.fire (m : Mesh) (n : Nat) : Config → Config :=
  evolve m.rule (m.duration n)

def unitMesh (r : Rule) : Mesh := ⟨r,fun _ => 1⟩

@[simp] theorem unit_time (r : Rule) (n : Nat) : (unitMesh r).time n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Mesh.time,ih]; rfl

/-- Positions potentially affected by a changed checkpoint. Distinct
    candidate outputs are evaluated once even when cones overlap. -/
def expand (d : Nat) (bits : Mask) : Mask :=
  Std.TreeSet.ofList (bits.toList.flatMap fun p => coneSquare p d)

theorem mem_expand {d : Nat} {bits : Mask} {p : Point} :
    p ∈ expand d bits ↔ ∃ q ∈ bits, within d q p := by
  simp [expand,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,
    Std.TreeSet.mem_toList,mem_coneSquare]

theorem expand_size (d : Nat) (bits : Mask) :
    (expand d bits).size ≤ (2*d+1)^2 * bits.size := by
  unfold expand
  apply Nat.le_trans Std.TreeSet.size_ofList_le
  simp [List.length_flatMap,length_coneSquare,List.map_const',Std.TreeSet.length_toList,Nat.mul_comm]

theorem expand_empty (d : Nat) {bits : Mask} (empty : bits.size = 0) :
    (expand d bits).size = 0 := by
  have h := expand_size d bits
  rw [empty,Nat.mul_zero] at h
  omega

/-- A defect indexed by its *input* age n. The bad output is at n+1. -/
def defect (m : Mesh) (ref : Trace) (n : Nat) (p : Point) : Bool :=
  Bool.xor (ref (n+1,p)) (m.fire n (layer ref n) p)

/-- Each space-time position has one owner. A tile supplies a prediction
    on its interior and a predecessor halo for each owned output. The type
    uses total oracles; unused entries need not be materialized. -/
structure Atlas (ι : Type) where
  owner : SpacetimeSite → ι
  tile : ι → Trace

namespace Atlas

variable {ι : Type} (grid : Atlas ι)

def stitch : Trace := fun z => grid.tile (grid.owner z) z

def child (n : Nat) (p : Point) : Trace := grid.tile (grid.owner (n+1,p))

/-- An exposed predecessor port. Ownership alone is only a conservative
    test: actual disagreement, not a geometric edge, is what matters. -/
def Port (m : Mesh) (n : Nat) (p q : Point) : Prop :=
  within (m.duration n) p q ∧ grid.child n p (n,q) ≠ grid.stitch (n,q)

theorem cross {m : Mesh} {n : Nat} {p q : Point} (openPort : grid.Port m n p q) :
    grid.owner (n+1,p) ≠ grid.owner (n,q) := by
  intro same
  apply openPort.2
  rw [child,stitch,same]

/-- No validity assumption on children: even residual summaries can
    themselves be stitched. The outgoing defect is inherited except at
    outputs with a mismatched predecessor. -/
theorem inherited (m : Mesh) (n : Nat) (p : Point) (closed : ∀ q, ¬grid.Port m n p q) :
    defect m grid.stitch n p = defect m (grid.child n p) n p := by
  have same : m.fire n (layer (grid.child n p) n) p = m.fire n (layer grid.stitch n) p := by
    apply evolve_local
    intro q near
    exact Decidable.byContradiction fun ne => closed q ⟨near,ne⟩
  rw [defect,defect,same]
  rfl

/-- A compositional join for one transition. To realize it, enumerate
    the inherited defect bits owned by the corresponding children, and
    the distinct outputs with disagreeing ports (a superset also works). -/
@[nospecialize] def merge (m : Mesh) (n : Nat) (inheritedBits ports : Mask) : Mask :=
  refresh inheritedBits ports (defect m grid.stitch n)

theorem merge_exact (m : Mesh) (n : Nat) (old ports : Mask)
    (valid : ∀ p, p ∈ old ↔ defect m (grid.child n p) n p = true)
    (complete : ∀ p q, grid.Port m n p q → p ∈ ports) (p : Point) :
    p ∈ grid.merge m n old ports ↔ defect m grid.stitch n p = true := by
  rw [merge,mem_refresh,valid]
  by_cases hit : p ∈ ports
  · simp [hit]
  · rw [grid.inherited m n p (fun q gate => hit (complete p q gate))]
    simp [hit]

end Atlas

/-- A finite correction to an otherwise arbitrary, possibly infinite
    prediction. Underlying references need not themselves be causal. -/
def applyBits (base : Config) (bits : Mask) : Config := fun p => Bool.xor (base p) (bits.contains p)

theorem applied_exact {x y : Config} {bits : Mask} :
    applyBits x bits = y ↔ ∀ p, p ∈ bits ↔ x p ≠ y p := by
  have parity : ∀ u v b : Bool, Bool.xor u b = v ↔ (b = true ↔ u ≠ v) := by decide
  simp only [funext_iff,applyBits,parity]
  rfl

theorem empty_bits {bits : Mask} (empty : bits.isEmpty = true) (x : Config) :
    applyBits x bits = x := by
  apply applied_exact.mpr
  intro p
  simp [Std.TreeSet.isEmpty_iff_forall_not_mem.mp empty p]

theorem zero_size_bits {bits : Mask} (empty : bits.size = 0) (x : Config) :
    applyBits x bits = x :=
  empty_bits (mask_isEmpty_iff_size_zero.mpr empty) x

/-- Outside the expanded correction the incoming residual is already
    exactly the new correction. Inside, compare the corrected result to
    the next prediction; do not add the old residual again. -/
@[nospecialize] def repair (m : Mesh) (ref : Trace) (n : Nat) (prior diff : Mask) : Mask :=
  refresh prior (expand (m.duration n) diff)
    (fun p => Bool.xor (ref (n+1,p)) (m.fire n (applyBits (layer ref n) diff) p))

theorem repair_exact (m : Mesh) (ref : Trace) (n : Nat) (prior diff : Mask)
    (valid : ∀ p, p ∈ prior ↔ defect m ref n p = true) :
    applyBits (layer ref (n+1)) (repair m ref n prior diff) =
      m.fire n (applyBits (layer ref n) diff) := by
  apply applied_exact.mpr
  intro p
  have ne : ∀ a b : Bool, Bool.xor a b = true ↔ a ≠ b := by decide
  rw [repair,mem_refresh,ne]
  by_cases hit : p ∈ expand (m.duration n) diff
  · simp only [hit,not_true_eq_false,and_false,true_and,false_or]
    rfl
  · have eq : m.fire n (applyBits (layer ref n) diff) p = m.fire n (layer ref n) p := by
      apply evolve_local
      intro q close
      have out : diff.contains q = false := Bool.eq_false_iff.mpr
        (fun inside => hit (mem_expand.mpr ⟨q,inside,by omega⟩))
      simp [applyBits,out]
    simp only [hit,eq,valid,defect,ne,not_false_eq_true,and_true,false_and,or_false]
    rfl

theorem repair_cost (m : Mesh) (ref : Trace) (n : Nat) (prior diff : Mask) :
    prior.size ≤ (repair m ref n prior diff).size + (expand (m.duration n) diff).size :=
  (refresh_cost _ _ _).1

theorem repair_upper (m : Mesh) (ref : Trace) (n : Nat) (prior diff : Mask) :
    (repair m ref n prior diff).size ≤ prior.size + (expand (m.duration n) diff).size :=
  (refresh_cost _ _ _).2

theorem repair_empty_diff (m : Mesh) (ref : Trace) (n : Nat) (prior diff : Mask)
    (empty : diff.size = 0) (p : Point) :
    p ∈ repair m ref n prior diff ↔ p ∈ prior :=
  refresh_empty_work (expand_empty (m.duration n) empty) _ p

end CVLab.PlanarResidual
