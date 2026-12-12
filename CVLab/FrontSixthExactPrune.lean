import CVLab.FrontSixthExactSelect
import CVLab.FrontSixthExactSolve
import CVLab.FrontSixthExactSparse
import CVLab.SeparatorWitnessPrune

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram

open Universal (RightZero locate)

variable {n z : Nat} {d : Diagram n} {pins : List (Fin n)} {b : Fin n → Bool}

/-- Keep one occurrence of each selected affine row, in place. -/
def prune (d : Diagram n) := d.select (sparse d.clauses)

theorem prune_length (d : Diagram n) :
    d.prune.clauses.length ≤ (names d.clauses).length :=
  Nat.le_trans (d.select_length _) (sparse_length _)

theorem prune_nodes (d : Diagram n) :
    d.prune.tree.nodeCount + 1 ≤ 2 * max 1 (names d.clauses).length := by
  have h := d.prune_length
  rw [prune,select_nodes]
  unfold prune at h
  omega

theorem prune_pruned (d : Diagram n) : d.prune.tree.Pruned d.tree := d.select_pruned _

theorem prune_mem (d : Diagram n) (c : Clause n) :
    c ∈ d.prune.clauses ↔ c ∈ sparse d.clauses := by
  rw [prune,mem_select]
  exact ⟨And.right,fun h => ⟨sparse_subset _ h,h⟩⟩

theorem scope_names (d : Diagram n) (p : CVLab.Point) :
    p ∈ d.tree.scope ↔ ∃ i ∈ names d.clauses, addr i = p := by
  have go : p ∈ d.tree.scope ↔ ∃ c ∈ d.clauses, p ∈ sites c := by
    induction d with
    | empty => simp [tree,SeparatorTree.scope,clauses]
    | atom c => simp [tree,SeparatorTree.scope,leaf,clauses]
    | join l r left right =>
      simp only [tree,SeparatorTree.mem_join_scope,left,right,clauses,List.mem_append]
      constructor
      · rintro (⟨c,h,hp⟩|⟨c,h,hp⟩)
        · exact ⟨c,.inl h,hp⟩
        · exact ⟨c,.inr h,hp⟩
      · rintro ⟨c,h|h,hp⟩
        · exact .inl ⟨c,h,hp⟩
        · exact .inr ⟨c,h,hp⟩
  simp only [go,mem_sites,mem_names]
  constructor
  · rintro ⟨c,h,hi|hj|hk⟩
    · exact ⟨_,⟨c,h,.inl rfl⟩,hi.symm⟩
    · exact ⟨_,⟨c,h,.inr (.inl rfl)⟩,hj.symm⟩
    · exact ⟨_,⟨c,h,.inr (.inr rfl)⟩,hk.symm⟩
  · rintro ⟨i,⟨c,h,eq⟩,rfl⟩
    refine ⟨c,h,?_⟩
    rcases eq with rfl|rfl|rfl <;> simp

/-- Support is preserved even on inconsistent instances. List order may change. -/
theorem prune_scope (d : Diagram n) (p : CVLab.Point) :
    p ∈ d.prune.tree.scope ↔ p ∈ d.tree.scope := by
  simp only [scope_names,mem_names,prune_mem,sparse_support]

theorem prune_ports (d : Diagram n) (pins : List (Fin n)) (p : CVLab.Point) :
    p ∈ d.prune.port pins ↔ p ∈ d.port pins := by
  simp only [mem_port,prune_scope]

theorem prune_solves (d : Diagram n) (pins : List (Fin n)) (b x : Fin n → Bool) :
    d.prune.Solves pins b x ↔ d.Solves pins b x := by
  rw [Solves,Solves]
  exact and_congr ((d.select_forall (sparse_subset _) (fun c => c.TrueAt x)).trans
    (sparse_bits _ _)) Iff.rfl

theorem prune_joint (d : Diagram n) (z : Fin n → Nat) (x : Fin n → Input) :
    Joint (d.prune.clauses.map Clause.request) z x ↔
      Joint (d.clauses.map Clause.request) z x := by
  simp only [Joint,List.forall_mem_map,prune_mem,sparse_inputs]

theorem prune_physical (d : Diagram n) (pins : List (Fin n)) (b : Fin n → Bool) (z : Nat) :
    d.prune.Physical pins b z ↔ d.Physical pins b z := by
  simp only [Physical,prune_joint]

theorem prune_width (d : Diagram n) (pins : List (Fin n)) :
    d.prune.widthAt pins ≤ d.widthAt pins := d.select_width _ _

theorem prune_budget (d : Diagram n) (pins : List (Fin n)) :
    let new := d.prune.tree.witnessTableBudget (d.prune.port pins)
    let old := d.tree.witnessTableBudget (d.port pins)
    new.rows ≤ old.rows ∧ new.attempts ≤ old.attempts :=
  d.prune_pruned.witnessTableBudget_le d.prune.distinct (d.prune.port_distinct pins)
    (d.select_port _ _) (fun _ h => d.prune.inside pins _ h)

theorem prune_prepare {limit : Nat} (ok : (d.prepare pins limit).isSome) :
    (d.prune.prepare pins limit).isSome :=
  (prepare_iff ..).mpr (Nat.le_trans (d.prune_width pins) ((prepare_iff ..).mp ok))

/-- The original proof is restored without rechecking an omitted leaf.
    The selected assignment may differ from another solver's choice. -/
def restore (s : d.prune.Solution pins b) : d.Solution pins b :=
  ⟨s.value,(d.prune_solves pins b s.value).mp s.valid⟩

def solvePruned (table : d.prune.Table pins) (b : Fin n → Bool) : Option (d.Solution pins b) :=
  (table.solve b).map restore

theorem solvePruned_exact (table : d.prune.Table pins) (b : Fin n → Bool)
    (zero : RightZero z) (len : locate z = 8) :
    (solvePruned table b).isSome ↔ d.Physical pins b z := by
  rw [solvePruned,Option.isSome_map',table.physical b zero len,prune_physical]

/-- Read an individual input without materializing a length-n payload. -/
def Solution.input (s : d.Solution pins b) (z : Nat) (i : Fin n) : Input :=
  PairMeasure.replay (PairMeasure.atIndex z (s.value i).toNat)

theorem Solution.input_eq (s : d.Solution pins b) (zero : RightZero z) (len : locate z = 8) :
    s.input z = (s.witness zero len).decode := by
  funext i
  simp only [input,Witness.decode,witness,payload,materialize,Vector.getElem_ofFn,BitVec.toNat_ofNat]
  cases s.value i <;> rfl

theorem Solution.input_joint (s : d.Solution pins b) (zero : RightZero z) (len : locate z = 8) :
    Joint (d.clauses.map Clause.request) (fun _ => z) (s.input z) :=
  (s.input_eq zero len).symm ▸ (s.witness zero len).joint

theorem Solution.input_size (s : d.Solution pins b) (z : Nat) (i : Fin n) :
    (s.input z i).length ≤ 9 := PairMeasure.replay_size _

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram
