import CVLab.PlanarResidual

namespace CVLab.PlanarResidual

/-- A space-time reference trace paired with an exact finite mask of
    its defects at every checkpoint of a mesh. -/
structure CertifiedTile (m : Mesh) where
  trace : Trace
  defects : Nat → Mask
  exact : ∀ n p, p ∈ defects n ↔ defect m trace n p = true

namespace CertifiedTile

/-- Any exact physical evolution has empty defects on every mesh,
    regardless of how large the checkpoint jumps are. -/
def exactEvolution (m : Mesh) (initial : Config) : CertifiedTile m where
  trace := fun z => evolve m.rule (m.time z.1) initial z.2
  defects := fun _ => maskEmpty
  exact := by
    intro n p
    have eq : m.fire n (layer (fun z => evolve m.rule (m.time z.1) initial z.2) n) p =
        evolve m.rule (m.time (n+1)) initial p := by
      change evolve m.rule (m.duration n) (evolve m.rule (m.time n) initial) p =
        evolve m.rule (m.time n + m.duration n) initial p
      rw [← evolve_add]
    simp [mem_maskEmpty,defect,eq]

/-- Closure under arbitrary Atlas stitching: combining certified tiles
    with certified inherited defects and complete port masks yields
    another certified tile, which can itself be stitched recursively. -/
def stitch {ι : Type} (m : Mesh) (owner : SpacetimeSite → ι)
    (tiles : ι → CertifiedTile m)
    (inheritedBits ports : Nat → Mask)
    (validInherited : ∀ n p, p ∈ inheritedBits n ↔
      defect m (tiles (owner (n+1,p))).trace n p = true)
    (completePorts : ∀ n p q,
      (Atlas.mk owner (fun i => (tiles i).trace)).Port m n p q → p ∈ ports n) :
    CertifiedTile m where
  trace := (Atlas.mk owner (fun i => (tiles i).trace)).stitch
  defects := fun n => (Atlas.mk owner (fun i => (tiles i).trace)).merge m n (inheritedBits n) (ports n)
  exact := fun n p =>
    (Atlas.mk owner (fun i => (tiles i).trace)).merge_exact m n (inheritedBits n) (ports n)
      (validInherited n) (completePorts n) p

/-- Two-tile Atlas ownership via a Boolean region predicate. -/
def pairAtlas (inA : SpacetimeSite → Bool) (A B : Trace) : Atlas Bool :=
  ⟨inA,fun b => if b then A else B⟩

/-- Inherited defects of a two-tile Atlas are computed directly by
    filtering each child's defect mask to the sites it owns at n+1. -/
@[nospecialize] def pairInherited (inA : SpacetimeSite → Bool) (defA defB : Mask) (n : Nat) : Mask :=
  maskUnion (maskFilter defA fun p => inA (n+1,p))
    (maskFilter defB fun p => !inA (n+1,p))

/-- Compositional stitching of two certified tiles given a complete
    seam port mask. Inherited defects are computed automatically. -/
def stitchPair (m : Mesh) (inA : SpacetimeSite → Bool) (A B : CertifiedTile m)
    (ports : Nat → Mask)
    (completePorts : ∀ n p q, (pairAtlas inA A.trace B.trace).Port m n p q → p ∈ ports n) :
    CertifiedTile m :=
  stitch m inA (fun b => if b then A else B)
    (fun n => pairInherited inA (A.defects n) (B.defects n) n) ports
    (by
      intro n p
      simp only [pairInherited,mem_maskUnion,mem_maskFilter,Bool.not_eq_true']
      cases h : inA (n+1,p) <;> simp [A.exact,B.exact])
    (by
      intro n p q h
      have eq : (fun i : Bool => (if i then A else B).trace) = (fun b => if b then A.trace else B.trace) := by
        funext b; cases b <;> rfl
      exact completePorts n p q (by simpa only [pairAtlas,eq] using h))

end CertifiedTile

/-- Multi-checkpoint sparse residual stream. Only sites inside the
    expanded correction cone are re-evaluated at each checkpoint. -/
@[nospecialize] def residual (m : Mesh) (ref : Trace) (defects : Nat → Mask) (init : Mask) :
    Nat → Mask
  | 0 => init
  | n+1 => repair m ref n (defects n) (residual m ref defects init n)

/-- End-to-end exactness on any adaptive checkpoint mesh: applying the
    sparse residual mask at checkpoint N recovers exact whole-plane
    evolution at physical generation m.time N. -/
theorem residual_exact (m : Mesh) (tile : CertifiedTile m) (init : Mask) (N : Nat) :
    applyBits (layer tile.trace N) (residual m tile.trace tile.defects init N) =
      evolve m.rule (m.time N) (applyBits (layer tile.trace 0) init) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [residual,repair_exact m tile.trace N (tile.defects N) _ (tile.exact N),ih,
      Mesh.fire,Mesh.time,evolve_add]

/-- When the initial layer needs no correction, the sparse residual
    stream tracks the exact evolution of layer tile.trace 0. -/
theorem residual_exact_clean (m : Mesh) (tile : CertifiedTile m) (N : Nat) :
    applyBits (layer tile.trace N) (residual m tile.trace tile.defects maskEmpty N) =
      evolve m.rule (m.time N) (layer tile.trace 0) := by
  rw [residual_exact,zero_size_bits maskEmpty_size]

/-- Healing a certified tile produces a zero-defect certified tile
    whose trace equals the exact whole-plane evolution. -/
def CertifiedTile.heal (m : Mesh) (tile : CertifiedTile m) (init : Mask) : CertifiedTile m where
  trace := fun z => applyBits (layer tile.trace z.1) (residual m tile.trace tile.defects init z.1) z.2
  defects := fun _ => maskEmpty
  exact := by
    intro n p
    have eq1 : layer (fun z => applyBits (layer tile.trace z.1)
        (residual m tile.trace tile.defects init z.1) z.2) n =
        evolve m.rule (m.time n) (applyBits (layer tile.trace 0) init) :=
      residual_exact m tile init n
    have eq2 : applyBits (layer tile.trace (n+1)) (residual m tile.trace tile.defects init (n+1)) =
        evolve m.rule (m.time (n+1)) (applyBits (layer tile.trace 0) init) :=
      residual_exact m tile init (n+1)
    have stepEq : m.fire n (layer (fun z => applyBits (layer tile.trace z.1)
        (residual m tile.trace tile.defects init z.1) z.2) n) p =
        applyBits (layer tile.trace (n+1)) (residual m tile.trace tile.defects init (n+1)) p := by
      rw [eq1,eq2,Mesh.fire,Mesh.time,evolve_add]
    simp [mem_maskEmpty,defect,stepEq]

/-- Number of distinct macro probes executed at checkpoint transition n → n+1. -/
def stepProbes (m : Mesh) (ref : Trace) (defects : Nat → Mask) (init : Mask) (n : Nat) : Nat :=
  (expand (m.duration n) (residual m ref defects init n)).size

/-- Cumulative macro probes over transitions 0, 1, ..., N-1. -/
def totalProbes (m : Mesh) (ref : Trace) (defects : Nat → Mask) (init : Mask) : Nat → Nat
  | 0 => 0
  | n+1 => totalProbes m ref defects init n + stepProbes m ref defects init n

/-- Cumulative defect count over transitions 0, 1, ..., N-1. -/
def totalDefects (defects : Nat → Mask) : Nat → Nat
  | 0 => 0
  | n+1 => totalDefects defects n + (defects n).size

/-- Cumulative post-step residual size over transitions 0, 1, ..., N-1. -/
def totalResidual (m : Mesh) (ref : Trace) (defects : Nat → Mask) (init : Mask) : Nat → Nat
  | 0 => 0
  | n+1 => totalResidual m ref defects init n + (residual m ref defects init (n+1)).size

theorem stepProbes_le (m : Mesh) (ref : Trace) (defects : Nat → Mask) (init : Mask) (n : Nat) :
    stepProbes m ref defects init n ≤
      (2 * m.duration n + 1)^2 * (residual m ref defects init n).size :=
  expand_size (m.duration n) _

theorem stepProbes_zero_of_empty (m : Mesh) (ref : Trace) (defects : Nat → Mask) (init : Mask)
    (n : Nat) (empty : (residual m ref defects init n).size = 0) :
    stepProbes m ref defects init n = 0 :=
  expand_empty (m.duration n) empty

theorem residual_step_empty_diff (m : Mesh) (ref : Trace) (defects : Nat → Mask) (init : Mask)
    (n : Nat) (empty : (residual m ref defects init n).size = 0) :
    (residual m ref defects init (n+1)).size = (defects n).size := by
  have sub1 : (residual m ref defects init (n+1)).size ≤ (defects n).size :=
    mask_size_le_of_subset fun p h => (repair_empty_diff m ref n (defects n) _ empty p).mp h
  have sub2 : (defects n).size ≤ (residual m ref defects init (n+1)).size :=
    mask_size_le_of_subset fun p h => (repair_empty_diff m ref n (defects n) _ empty p).mpr h
  omega

/-- A defect-free prefix with empty initial correction executes zero
    macro probes regardless of the jump durations in the mesh. -/
theorem quiet_run_zero_probes (m : Mesh) (ref : Trace) (defects : Nat → Mask) (init : Mask)
    (cleanInit : init.size = 0) (N : Nat) (quiet : ∀ k < N, (defects k).size = 0) :
    (residual m ref defects init N).size = 0 ∧ totalProbes m ref defects init N = 0 := by
  induction N with
  | zero => exact ⟨cleanInit,rfl⟩
  | succ N ih =>
    obtain ⟨emptyN,zeroP⟩ := ih (fun k lt => quiet k (by omega))
    have stepZ := stepProbes_zero_of_empty m ref defects init N emptyN
    have nextZ : (residual m ref defects init (N+1)).size = 0 := by
      rw [residual_step_empty_diff m ref defects init N emptyN,quiet N (by omega)]
    exact ⟨nextZ,by simp [totalProbes,zeroP,stepZ]⟩

/-- Permanent re-synchronization: once the residual empties at checkpoint K
    and no later defects occur, every subsequent transition costs zero probes. -/
theorem resync_tail_zero (m : Mesh) (ref : Trace) (defects : Nat → Mask) (init : Mask)
    (K N : Nat) (order : K ≤ N) (synced : (residual m ref defects init K).size = 0)
    (quietTail : ∀ k, K ≤ k → k < N → (defects k).size = 0) :
    (residual m ref defects init N).size = 0 ∧
      totalProbes m ref defects init N = totalProbes m ref defects init K := by
  induction N with
  | zero =>
    have hK : K = 0 := by omega
    subst hK
    exact ⟨synced,rfl⟩
  | succ N ih =>
    by_cases eq : K = N + 1
    · subst eq; exact ⟨synced,rfl⟩
    · obtain ⟨emptyN,sameP⟩ := ih (by omega) (fun k a b => quietTail k a (by omega))
      have stepZ := stepProbes_zero_of_empty m ref defects init N emptyN
      have nextZ : (residual m ref defects init (N+1)).size = 0 := by
        rw [residual_step_empty_diff m ref defects init N emptyN,quietTail N (by omega) (by omega)]
      exact ⟨nextZ,by simp [totalProbes,sameP,stepZ]⟩

/-- Conservation balance across an entire run: defects that do not
    persist in the residual stream must be covered by macro probes. -/
theorem defect_work_balance (m : Mesh) (ref : Trace) (defects : Nat → Mask) (init : Mask) (N : Nat) :
    totalDefects defects N ≤
      totalResidual m ref defects init N + totalProbes m ref defects init N := by
  induction N with
  | zero => simp [totalDefects,totalResidual,totalProbes]
  | succ N ih =>
    have stepBal := repair_cost m ref N (defects N) (residual m ref defects init N)
    simp only [totalDefects,totalResidual,totalProbes,stepProbes,residual]
    omega

/-- In particular, cancelling all defects at transition n requires at
    least (defects n).size macro probes. -/
theorem resolved_step_probes_ge (m : Mesh) (ref : Trace) (defects : Nat → Mask) (init : Mask)
    (n : Nat) (cleared : (residual m ref defects init (n+1)).size = 0) :
    (defects n).size ≤ stepProbes m ref defects init n := by
  have stepBal := repair_cost m ref n (defects n) (residual m ref defects init n)
  change (defects n).size ≤ (residual m ref defects init (n+1)).size + stepProbes m ref defects init n at stepBal
  omega

end CVLab.PlanarResidual
