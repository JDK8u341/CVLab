import CVLab.FrontSixthExactEliminate
import CVLab.FrontSixthExactPrune

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram

open Universal (RightZero locate)
variable {n z : Nat} {d : Diagram n} {pins : List (Fin n)}

namespace Bucket

/-- A reusable table must retain the interface the caller will vary. -/
def route (pins order : List (Fin n)) := (order.filter (fun i => !pins.contains i)).map addr

def arrange (cs : List (Clause n)) (pins order : List (Fin n)) : Schedule n :=
  plan [] (cs.map atom) (route pins order)

theorem arrange_perm (cs : List (Clause n)) (pins order : List (Fin n)) :
    (arrange cs pins order).diagram.clauses.Perm cs := by
  have h : (cs.map atom).flatMap clauses = cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.map_cons,List.flatMap_cons,ih]; rfl
  simpa only [h] using plan_perm [] (cs.map atom) (route pins order)

theorem arrange_nodes (cs : List (Clause n)) (pins order : List (Fin n)) :
    (arrange cs pins order).diagram.tree.nodeCount =
      2 * cs.length + 2 * (route pins order).length + 1 := by
  have h : mass (cs.map atom) = 2 * cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.map_cons,mass,ih,List.length_cons,tree,SeparatorTree.nodeCount]; omega
  rw [arrange,plan_nodes,h]

theorem arrange_widths (cs : List (Clause n)) (pins order : List (Fin n)) :
    let s := arrange cs pins order
    let k := max 3 s.peak
    s.diagram.widthAt pins ≤ k ∧ s.diagram.tree.witnessWidth (s.diagram.port pins) ≤ k := by
  let s := arrange cs pins order
  let k := max 3 s.peak
  have sep : Separate [] (cs.map atom) := by
    unfold Separate
    induction cs with
    | nil => exact .nil
    | cons c cs ih => exact List.pairwise_cons.mpr ⟨by simp,ih⟩
  have thin (d : Diagram n) (h : d ∈ cs.map atom) : Narrow [] k d := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact atom_narrow c k (Nat.le_max_left ..)
  have bound := plan_narrow (route pins order) sep thin
    (show s.peak ≤ k from Nat.le_max_right ..)
  apply bound _ (s.diagram.port_distinct pins)
  intro p hp
  obtain ⟨mem,i,hi,rfl⟩ := (mem_port ..).mp hp
  refine (mem_active ..).mpr ⟨mem,?_⟩
  rw [List.append_nil]
  intro h
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
  have ident : j = i := by
    apply Fin.ext
    simpa [addr] using congrArg (fun q : CVLab.Point => q.1.toNat) eq
  subst j
  simp [hi] at hj

/-- Unlike the unrestricted 3w/2 exponent, this schedule bounds both
    exponents by the maximum active bucket size (or leaf arity). -/
theorem arrange_work (cs : List (Clause n)) (pins order : List (Fin n)) :
    let s := arrange cs pins order
    let k := max 3 s.peak
    let t := s.diagram.tree
    let budget := t.witnessTableBudget (s.diagram.port pins)
    budget.rows ≤ t.nodeCount * 2^k ∧ budget.attempts ≤ t.nodeCount * 2^k := by
  let d := (arrange cs pins order).diagram
  obtain ⟨w,e⟩ := arrange_widths cs pins order
  obtain ⟨r,a⟩ := d.tree.witnessTableBudget_le (d.port pins)
  exact ⟨Nat.le_trans r (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) w)),
    Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) e))⟩

theorem arrange_auto_nodes (cs : List (Clause n)) (pins : List (Fin n)) :
    (arrange (sparse cs) pins (names cs)).diagram.tree.nodeCount ≤
      4 * (names cs).length + 1 := by
  rw [arrange_nodes,route,List.length_map]
  have := sparse_length cs
  have := List.length_filter_le (fun i => !pins.contains i) (names cs)
  omega

end Bucket

/-- An optimized diagram with a proof for the full input relation.
    This also works for a caller's external constraints on the slots. -/
structure Rewrite (d : Diagram n) where
  out : Diagram n
  same : ∀ x, Satisfies out.clauses x ↔ Satisfies d.clauses x
  physical : ∀ z x, Joint (out.clauses.map Clause.request) z x ↔
    Joint (d.clauses.map Clause.request) z x

def Rewrite.trans (a : Rewrite d) (b : Rewrite a.out) : Rewrite d :=
  ⟨b.out,fun x => (b.same x).trans (a.same x),fun z x => (b.physical z x).trans (a.physical z x)⟩

def trimming (d : Diagram n) : Rewrite d :=
  ⟨d.prune,fun x => by simpa [Solves] using d.prune_solves [] x x,d.prune_joint⟩

def regroup (d : Diagram n) (pins order : List (Fin n)) : Rewrite d where
  out := (Bucket.arrange d.clauses pins order).diagram
  same := by
    intro x
    simp only [Satisfies,(Bucket.arrange_perm d.clauses pins order).mem_iff]
  physical := by
    intro z x
    simp only [Joint,((Bucket.arrange_perm d.clauses pins order).map Clause.request).mem_iff]

def autoGroup (d : Diagram n) (pins : List (Fin n)) : Rewrite d :=
  d.trimming.trans (d.prune.regroup pins (names d.clauses))

theorem autoGroup_nodes (d : Diagram n) (pins : List (Fin n)) :
    (d.autoGroup pins).out.tree.nodeCount ≤ 4 * (names d.clauses).length + 1 := by
  change (Bucket.arrange d.prune.clauses pins (names d.clauses)).diagram.tree.nodeCount ≤ _
  rw [Bucket.arrange_nodes,Bucket.route,List.length_map]
  have := d.prune_length
  have := List.length_filter_le (fun i => !pins.contains i) (names d.clauses)
  omega

namespace Rewrite

theorem solves (r : Rewrite d) (pins : List (Fin n)) (b x : Fin n → Bool) :
    r.out.Solves pins b x ↔ d.Solves pins b x := and_congr (r.same x) Iff.rfl

def restore (r : Rewrite d) {b : Fin n → Bool} (s : r.out.Solution pins b) :
    d.Solution pins b := ⟨s.value,(r.solves pins b s.value).mp s.valid⟩

def solve (r : Rewrite d) (table : r.out.Table pins) (b : Fin n → Bool) :
    Option (d.Solution pins b) := (table.solve b).map r.restore

theorem exact (r : Rewrite d) (table : r.out.Table pins) (b : Fin n → Bool) :
    (r.solve table b).isSome ↔ ∃ x, d.Solves pins b x := by
  simp only [solve,Option.isSome_map',Table.exact,r.solves]

theorem physical_iff (r : Rewrite d) (table : r.out.Table pins) (b : Fin n → Bool)
    (zero : RightZero z) (len : locate z = 8) :
    (r.solve table b).isSome ↔ d.Physical pins b z :=
  (r.exact table b).trans (d.physical_iff pins b zero len).symm

end Rewrite
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram
