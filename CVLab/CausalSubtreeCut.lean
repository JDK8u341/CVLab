import CVLab.CausalSeparator
import CVLab.ColumnSweep

namespace CVLab.CausalSeparator

/-- A path from the root to a fragment of a causal decomposition. -/
inductive Branch : CausalSeparator → CausalSeparator → Type
  | root (t : CausalSeparator) : Branch t t
  | left {child target sibling : CausalSeparator} : Branch child target → Branch (.join child sibling) target
  | right {child target sibling : CausalSeparator} : Branch child target → Branch (.join sibling child) target

namespace Branch

def complement {root target : CausalSeparator} : Branch root target → List SpacetimeSite
  | .root _ => []
  | .left (sibling := sibling) tail => tail.complement ++ sibling.checks
  | .right (sibling := sibling) tail => tail.complement ++ sibling.checks

theorem partition {root target : CausalSeparator} (branch : Branch root target) :
    (target.checks ++ branch.complement).Perm root.checks := by
  induction branch with
  | root => simp [complement]
  | left tail ih =>
    simpa only [complement,checks,List.append_assoc] using ih.append_right _
  | right tail ih =>
    simpa only [complement,checks,List.append_assoc] using (ih.append_right _).trans List.perm_append_comm

theorem subchecks {root target : CausalSeparator} (branch : Branch root target) (unique : root.checks.Nodup) :
    target.checks.Nodup :=
  (List.pairwise_append.mp (branch.partition.nodup_iff.mpr unique)).1

@[nospecialize] private def inducedChild {α : Type} [DecidableEq α] (initial : List α)
    (child sibling : SeparatorTree α) : List α :=
  SeparatorTree.childBoundary initial child.scope sibling.scope

def ports {root target : CausalSeparator} (rule : Rule) :
    Branch root target → List SpacetimeSite → List SpacetimeSite
  | .root _, initial => initial
  | .left (child := child) (sibling := sibling) tail, initial =>
    tail.ports rule (inducedChild initial (child.compile rule) (sibling.compile rule))
  | .right (child := child) (sibling := sibling) tail, initial =>
    tail.ports rule (inducedChild initial (child.compile rule) (sibling.compile rule))

theorem ports_le_width {root target : CausalSeparator} (branch : Branch root target) (rule : Rule)
    (initial : List SpacetimeSite) : (branch.ports rule initial).length ≤ (root.compile rule).width initial := by
  induction branch generalizing initial with
  | root => exact SeparatorTree.boundary_le_width _ _
  | left tail ih =>
    exact Nat.le_trans (ih _) (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
  | right tail ih =>
    exact Nat.le_trans (ih _) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))

theorem scope_up {root target : CausalSeparator} (branch : Branch root target) (r : Rule)
    (p : SpacetimeSite) (known : p ∈ (target.compile r).scope) : p ∈ (root.compile r).scope := by
  induction branch with
  | root => exact known
  | left tail ih => exact (SeparatorTree.mem_join_scope ..).mpr (Or.inl (ih known))
  | right tail ih => exact (SeparatorTree.mem_join_scope ..).mpr (Or.inr (ih known))

theorem keep_outer {root target : CausalSeparator} (branch : Branch root target) (rule : Rule)
    (initial : List SpacetimeSite) (p : SpacetimeSite) (known : p ∈ (target.compile rule).scope)
    (openAtRoot : p ∈ initial) : p ∈ branch.ports rule initial := by
  induction branch generalizing initial with
  | root => exact openAtRoot
  | left tail ih | right tail ih =>
    apply ih _ known
    exact (ColumnSweep.child_port_iff ..).mpr ⟨tail.scope_up rule p known,Or.inl openAtRoot⟩

theorem scope_of_check (tree : CausalSeparator) (rule : Rule) (event p : SpacetimeSite)
    (included : event ∈ tree.checks) (used : p ∈ updateSupport event) : p ∈ (tree.compile rule).scope := by
  induction tree with
  | empty | port | pin => simp [checks] at included
  | update check =>
    have same := List.mem_singleton.mp included
    subst check
    exact used
  | join l r lh rh =>
    rcases List.mem_append.mp included with left | right
    · exact (SeparatorTree.mem_join_scope ..).mpr (Or.inl (lh left))
    · exact (SeparatorTree.mem_join_scope ..).mpr (Or.inr (rh right))

theorem keep_shared {root target : CausalSeparator} (branch : Branch root target) (rule : Rule)
    (initial : List SpacetimeSite) (event p : SpacetimeSite) (known : p ∈ (target.compile rule).scope)
    (elsewhere : event ∈ branch.complement) (used : p ∈ updateSupport event) :
    p ∈ branch.ports rule initial := by
  induction branch generalizing initial with
  | root => exact (List.not_mem_nil elsewhere).elim
  | left tail ih | right tail ih =>
    rcases List.mem_append.mp elsewhere with further | sibling
    · exact ih _ known further
    · apply tail.keep_outer rule _ p known
      exact (ColumnSweep.child_port_iff ..).mpr
        ⟨tail.scope_up rule p known,Or.inr (scope_of_check _ rule event p sibling used)⟩

end Branch

def markedWeight (marks : List SpacetimeSite) (tree : CausalSeparator) : Nat :=
  (tree.checks.filter marks.contains).length

private theorem heavy_has_balanced (marks : List SpacetimeSite) (volume : Nat) (large : 2 ≤ volume)
    (root : CausalSeparator) (heavy : 2*volume < 3*markedWeight marks root) :
    ∃ target, Nonempty (Branch root target) ∧ volume ≤ 3*markedWeight marks target ∧
      3*markedWeight marks target ≤ 2*volume := by
  induction root with
  | empty | port | pin => simp [markedWeight,checks] at heavy
  | update e =>
    have small := List.length_filter_le marks.contains [e]
    change 2*volume < 3*([e].filter marks.contains).length at heavy
    simp only [List.length_cons,List.length_nil] at small
    omega
  | join left right ihL ihR =>
    by_cases lHeavy : 2*volume < 3*markedWeight marks left
    · obtain ⟨target,⟨path⟩,lo,hi⟩ := ihL lHeavy
      exact ⟨target,⟨.left path⟩,lo,hi⟩
    · by_cases rHeavy : 2*volume < 3*markedWeight marks right
      · obtain ⟨target,⟨path⟩,lo,hi⟩ := ihR rHeavy
        exact ⟨target,⟨.right path⟩,lo,hi⟩
      · have split : markedWeight marks (.join left right) = markedWeight marks left + markedWeight marks right := by
          simp only [markedWeight,checks,List.filter_append,List.length_append]
        by_cases largeLeft : volume ≤ 3*markedWeight marks left
        · exact ⟨left,⟨.left (.root left)⟩,largeLeft,by omega⟩
        · exact ⟨right,⟨.right (.root right)⟩,by omega,by omega⟩

theorem markedWeight_eq (marks : List SpacetimeSite) (tree : CausalSeparator)
    (uniqueMarks : marks.Nodup) (uniqueChecks : tree.checks.Nodup) :
    markedWeight marks tree = (marks.filter tree.checks.contains).length := by
  unfold markedWeight
  have same (p : SpacetimeSite) : p ∈ tree.checks.filter marks.contains ↔ p ∈ marks.filter tree.checks.contains := by
    simp only [List.mem_filter,List.contains_iff_mem,and_comm]
  exact Nat.le_antisymm
    (nodup_length_of_subset _ _ (uniqueChecks.filter _) (fun p h => (same p).mp h))
    (nodup_length_of_subset _ _ (uniqueMarks.filter _) (fun p h => (same p).mpr h))

theorem balanced_branch (marks : List SpacetimeSite) (root : CausalSeparator)
    (distinct : marks.Nodup) (unique : root.checks.Nodup)
    (covered : ∀ p ∈ marks, p ∈ root.checks) (large : 2 ≤ marks.length) :
    ∃ target, Nonempty (Branch root target) ∧ marks.length ≤ 3*markedWeight marks target ∧
      3*markedWeight marks target ≤ 2*marks.length := by
  apply heavy_has_balanced marks marks.length large root
  rw [markedWeight_eq _ _ distinct unique,List.filter_eq_self.mpr]
  · omega
  · intro p known
    exact List.contains_iff_mem.mpr (covered p known)

end CVLab.CausalSeparator
