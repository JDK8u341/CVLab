import CVLab.SeparatorTreeFix
import CVLab.FrontSixthExactSolve

namespace CVLab.SeparatorTree

private theorem pow_unfixed (pins sites : List Point) :
    2^(unfixed pins sites).length ≤ (2:Nat)^sites.length :=
  Nat.pow_le_pow_right (by decide) (unfixed_length ..)

/-- Uniform specialization also decreases the full enumeration budget.
    Actual scans can stop at the first witness, so their counts need
    not vary monotonically when constraints are added. -/
theorem fixBits_budget (tree : SeparatorTree Point) (pins : List Point) (b : Config)
    (boundary : List Point) :
    let before := tree.witnessTableBudget boundary
    let after := (tree.fixBits pins b).witnessTableBudget (unfixed pins boundary)
    after.rows ≤ before.rows ∧ after.attempts ≤ before.attempts := by
  induction tree generalizing boundary with
  | leaf c =>
    simp only [fixBits,witnessBudget_leaf]
    change _ ∧ 2^(regionUnion (unfixed pins boundary) (unfixed pins c.sites)).length ≤ _
    rw [← unfixed_union]
    exact ⟨pow_unfixed ..,pow_unfixed ..⟩
  | join l r lo hi =>
    obtain ⟨rL,aL⟩ := lo (childBoundary boundary l.scope r.scope)
    obtain ⟨rR,aR⟩ := hi (childBoundary boundary r.scope l.scope)
    simp only [fixBits,witnessBudget_join,fixBits_scope,← unfixed_child,← unfixed_restrict,
      ← unfixed_union]
    exact ⟨Nat.add_le_add (Nat.add_le_add (pow_unfixed ..) rL) rR,
      Nat.add_le_add (Nat.add_le_add (pow_unfixed ..) aL) aR⟩

private def earlyHit : SeparatorTree Point :=
  .leaf ⟨[(0,0),(1,0),(2,0)],fun seed => !seed (0,0),by
    intro a b h
    exact congrArg Bool.not (h (0,0) (by simp))⟩

/-- Compared with an initially unconstrained root, fixing an address
    can remove the very first success and force a longer scan. -/
theorem fixBits_attempts_counterexample :
    ∃ (tree : SeparatorTree Point) (pins : List Point) (b : Config),
      tree.distinctScopes ∧ (tree.witnessTableBudget []).attempts = 8 ∧
      ((tree.fixBits pins b).witnessTableBudget []).attempts = 4 ∧
      (tree.witnessTable [] (by simp)).work.attempts = 1 ∧
      ((tree.fixBits pins b).witnessTable [] (by simp)).work.attempts = 4 := by
  refine ⟨earlyHit,[(0,0)],fun _ => true,?_,?_⟩
  · change ([(0,0),(1,0),(2,0)] : List Point).Nodup
    decide +kernel
  · decide +kernel

end CVLab.SeparatorTree

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram

open Universal (RightZero locate)

variable {n z : Nat} (d : Diagram n) (pins : List (Fin n)) (b : Fin n → Bool)

/-- Specialize the used input identities once, before forming the
    induced boundaries. The residual problem has an empty root port. -/
def fixedTree := d.tree.fixBits (d.port pins) (push b)

def fixedWidth := (d.fixedTree pins b).width []

theorem fixedWidth_eq (c : Fin n → Bool) :
    d.fixedWidth pins b = d.fixedWidth pins c :=
  d.tree.fixBits_width_eq _ _ _ _

theorem fixedWidth_le : d.fixedWidth pins b ≤ d.tree.width [] :=
  d.tree.fixBits_width _ _

theorem fixedWidth_le_widthAt : d.fixedWidth pins b ≤ d.widthAt pins :=
  (d.tree.fixBits_pruned (d.port pins) (push b)).width_le
    (d.tree.fixBits_distinct _ _ d.distinct) List.nodup_nil (List.nil_subset _)

theorem fixedBudget_le :
    let before := d.tree.witnessTableBudget (d.port pins)
    let after := (d.fixedTree pins b).witnessTableBudget []
    after.rows ≤ before.rows ∧ after.attempts ≤ before.attempts := by
  simpa only [SeparatorTree.unfixed_self] using
    d.tree.fixBits_budget (d.port pins) (push b) (d.port pins)

theorem fixedWidth_zero_iff :
    d.fixedWidth pins b = 0 ↔ ∀ i : Fin n, addr i ∈ d.tree.scope → i ∈ pins := by
  rw [fixedWidth,fixedTree,SeparatorTree.fixBits_zero]
  constructor
  · intro h i mem
    obtain ⟨j,hj,eq⟩ := ((d.mem_port pins _).mp (h mem)).2
    have ident : j = i := by
      apply Fin.ext
      simpa [addr] using congrArg (fun p : CVLab.Point => p.1.toNat) eq
    exact ident ▸ hj
  · intro all p mem
    obtain ⟨i,rfl⟩ := d.scope_addr p mem
    exact (d.mem_port pins _).mpr ⟨mem,i,all i mem,rfl⟩

theorem fixedTree_exact (pin : Config) :
    (d.fixedTree pins b).realizes [] pin ↔ ∃ x, d.Solves pins b x :=
  (d.tree.fixBits_realizes _ _ pin).trans (d.realizes_iff pins b)

structure FixedTable where
  data : SeparatorTree.WitnessTable (d.fixedTree pins b) []

/-- Width rejection and failure to find a solution are separate
    outcomes. The width check happens before any row vectors are built. -/
def prepareFixed (limit : Nat) : Option (d.FixedTable pins b) :=
  let t := d.fixedTree pins b
  if t.width [] ≤ limit then some ⟨t.witnessTable [] (by simp)⟩ else none

theorem prepareFixed_iff (limit : Nat) :
    (d.prepareFixed pins b limit).isSome ↔ d.fixedWidth pins b ≤ limit := by
  unfold prepareFixed fixedWidth
  dsimp only
  split <;> simp [*]

variable {d pins b}

theorem fixedCosts {limit : Nat} {table : d.FixedTable pins b}
    (hit : d.prepareFixed pins b limit = some table) :
    table.data.work.rows ≤ d.tree.nodeCount * 2^limit ∧
    table.data.work.attempts ≤ d.tree.nodeCount * 2^(3*limit/2) := by
  have le := (d.prepareFixed_iff pins b limit).mp (by rw [hit]; rfl)
  unfold fixedWidth at le
  unfold prepareFixed at hit
  dsimp only at hit
  rw [if_pos le] at hit
  obtain rfl := Option.some.inj hit
  have nodes : (d.fixedTree pins b).nodeCount = d.tree.nodeCount := d.tree.fixBits_nodes _ _
  have rows := ((d.fixedTree pins b).witnessTable_limits [] (by simp)).1
  have tries := (d.fixedTree pins b).witnessTable_distinct [] (by simp)
    (d.tree.fixBits_distinct _ _ d.distinct) List.nodup_nil
  rw [nodes] at rows tries
  exact ⟨Nat.le_trans rows (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)),
    Nat.le_trans tries (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))⟩

/-- Restore all specialized values before projecting the assignment.
    The final patch also honors requested values of unused identities. -/
def FixedTable.solve (table : d.FixedTable pins b) : Option (d.Solution pins b) :=
  match hit : table.data.read (push b) with
  | none => none
  | some seed =>
    let ok := (table.data.read_sound (push b) seed hit).1
    let full := pasteRegion (d.port pins) (push b) seed
    let good := (d.tree.fixBits_accepts (d.port pins) (push b) seed).symm.trans ok
    some ⟨patch pins b full,d.patch_sound pins b full good (pasteRegion_left _ _ _)⟩

theorem FixedTable.exact (table : d.FixedTable pins b) :
    table.solve.isSome ↔ ∃ x, d.Solves pins b x := by
  rw [← d.fixedTree_exact pins b (push b),← table.data.read_exact]
  unfold solve
  split <;> simp [*]

theorem FixedTable.physical (table : d.FixedTable pins b)
    (zero : RightZero z) (len : locate z = 8) :
    table.solve.isSome ↔ d.Physical pins b z :=
  table.exact.trans (d.physical_iff pins b zero len).symm

theorem FixedTable.agrees (fixed : d.FixedTable pins b) (table : d.Table pins) :
    fixed.solve.isSome = (table.solve b).isSome :=
  Bool.eq_iff_iff.mpr (fixed.exact.trans (table.exact b).symm)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram
