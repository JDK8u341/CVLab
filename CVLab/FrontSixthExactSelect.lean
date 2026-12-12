import CVLab.FrontSixthExactTree
import CVLab.SeparatorTreePrune

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne

deriving instance DecidableEq for Clause

namespace Diagram

variable {n : Nat}

/-- Contract empty branches while keeping the grouping of all survivors. -/
def merge : Diagram n → Diagram n → Diagram n
  | .empty,r => r
  | l,.empty => l
  | l,r => .join l r

theorem merge_clauses (l r : Diagram n) :
    (l.merge r).clauses = l.clauses ++ r.clauses := by
  cases l <;> cases r <;> simp [merge,clauses]

private theorem merge_pruned {a b l r : Diagram n}
    (left : a.tree.Pruned l.tree) (right : b.tree.Pruned r.tree) :
    (a.merge b).tree.Pruned (l.join r).tree := by
  cases a <;> cases b
  all_goals first | exact .join left right | exact .left left | exact .right right

/-- Retain the first occurrence of each requested clause, even when the
    selector contains repeated clauses or clauses outside this tree. -/
def select : Diagram n → List (Clause n) → Diagram n
  | .empty,_ => .empty
  | .atom c,keep => if c ∈ keep then .atom c else .empty
  | .join l r,keep =>
    let seen := l.clauses
    (l.select keep).merge (r.select (keep.filter (fun c => decide (c ∉ seen))))

theorem mem_select (d : Diagram n) (keep : List (Clause n)) (c : Clause n) :
    c ∈ (d.select keep).clauses ↔ c ∈ d.clauses ∧ c ∈ keep := by
  induction d generalizing keep with
  | empty => simp [select,clauses]
  | atom a =>
    rw [select]
    split
    · rename_i h
      simp [clauses]
      exact fun eq => eq.symm ▸ h
    · rename_i h
      simp [clauses]
      exact fun eq => eq.symm ▸ h
  | join l r left right =>
    simp only [select,merge_clauses,List.mem_append,left,right,clauses,List.mem_filter,
      decide_eq_true_eq]
    by_cases h : c ∈ l.clauses <;> simp [h]

theorem select_distinct (d : Diagram n) (keep : List (Clause n)) :
    (d.select keep).clauses.Nodup := by
  induction d generalizing keep with
  | empty => exact List.nodup_nil
  | atom c => rw [select]; split <;> simp [clauses]
  | join l r left right =>
    rw [select,merge_clauses]
    refine List.pairwise_append.mpr ⟨left _,right _,?_⟩
    intro c hc a ha eq
    subst a
    exact of_decide_eq_true (List.mem_filter.mp ((r.mem_select ..).mp ha).2).2
      ((l.mem_select ..).mp hc).1

theorem select_length (d : Diagram n) (keep : List (Clause n)) :
    (d.select keep).clauses.length ≤ keep.length :=
  nodup_length_of_subset _ _ (d.select_distinct keep) (fun c h => ((d.mem_select keep c).mp h).2)

theorem select_pruned (d : Diagram n) (keep : List (Clause n)) :
    (d.select keep).tree.Pruned d.tree := by
  induction d generalizing keep with
  | empty => exact SeparatorTree.Pruned.refl _
  | atom c =>
    rw [select]
    split
    · exact SeparatorTree.Pruned.refl _
    · exact .leaf (List.nil_subset _)
  | join _ _ left right => exact merge_pruned (left _) (right _)

theorem select_port (d : Diagram n) (keep : List (Clause n)) (pins : List (Fin n)) :
    (d.select keep).port pins ⊆ d.port pins := by
  intro p mem
  obtain ⟨inScope,listed⟩ := (mem_port ..).mp mem
  exact (mem_port ..).mpr ⟨(d.select_pruned keep).scope_subset inScope,listed⟩

theorem select_width (d : Diagram n) (keep : List (Clause n)) (pins : List (Fin n)) :
    (d.select keep).tree.width ((d.select keep).port pins) ≤ d.tree.width (d.port pins) :=
  (d.select_pruned keep).width_le (distinct _) (port_distinct ..) (d.select_port keep pins)

private def Full (d : Diagram n) :=
  d = .empty ∨ d.tree.nodeCount + 1 = 2 * d.clauses.length

private theorem merge_full {l r : Diagram n} (a : l.Full) (b : r.Full) : (l.merge r).Full := by
  cases l with
  | empty => cases r <;> exact b
  | _ =>
    cases r with
    | empty => exact a
    | _ =>
      right
      have x := a.resolve_left (by simp)
      have y := b.resolve_left (by simp)
      rw [merge_clauses,List.length_append]
      change 1 + _ + _ + 1 = _
      omega

theorem select_nodes (d : Diagram n) (keep : List (Clause n)) :
    (d.select keep).tree.nodeCount + 1 = 2 * max 1 (d.select keep).clauses.length := by
  have full : (d.select keep).Full := by
    induction d generalizing keep with
    | empty => exact .inl rfl
    | atom c => rw [select]; split; exact .inr rfl; exact .inl rfl
    | join _ _ left right => exact merge_full (left _) (right _)
  rcases full with empty | eq
  · rw [empty]; rfl
  · omega

/-- This form transports any pointwise predicate, including constraints
    on the original physical strings, through a verified selector. -/
theorem select_forall (d : Diagram n) {keep : List (Clause n)} (sub : keep ⊆ d.clauses)
    (P : Clause n → Prop) :
    (∀ c ∈ (d.select keep).clauses, P c) ↔ ∀ c ∈ keep, P c :=
  ⟨fun all _ h => all _ ((mem_select ..).mpr ⟨sub h,h⟩),
    fun all _ h => all _ ((mem_select ..).mp h).2⟩

end Diagram
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne
