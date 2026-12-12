import CVLab.SeparatorTreePrune
import CVLab.SeparatorWitnessLimits

namespace CVLab.SeparatorTree

variable {t u : SeparatorTree Point} {xs ys : List Point}

private theorem local_search_le {a b : List Point} (fresh : xs.Nodup) (inner : a.Nodup)
    (outer : xs ⊆ ys) (sub : a ⊆ b) :
    (regionUnion xs a).length ≤ (regionUnion ys b).length := by
  apply nodup_length_of_subset _ _ (regionUnion_distinct _ _ fresh inner)
  intro p mem
  exact (mem_regionUnion ..).mpr (((mem_regionUnion ..).mp mem).imp (fun h => outer h)
    (fun h => sub h))

/-- Each retained node has no more boundary bits and no more local
    search bits. This compares allocation and worst-case scans. -/
private theorem Pruned.witness_bounds (h : Pruned t u) (distinct : t.distinctScopes)
    (fresh : xs.Nodup) (sub : xs ⊆ ys) (within : xs ⊆ t.scope) :
    t.witnessWidth xs ≤ u.witnessWidth ys ∧
    (t.witnessTableBudget xs).rows ≤ (u.witnessTableBudget ys).rows ∧
    (t.witnessTableBudget xs).attempts ≤ (u.witnessTableBudget ys).attempts := by
  induction h generalizing xs ys with
  | @leaf a b sites =>
    have size := local_search_le fresh (show a.sites.Nodup from distinct) sub sites
    have port := nodup_length_of_subset xs ys fresh (fun _ h => sub h)
    simp only [witnessBudget_leaf,witnessWidth]
    exact ⟨size,Nat.pow_le_pow_right (by decide) port,Nat.pow_le_pow_right (by decide) size⟩
  | @join a b c d l r ihL ihR =>
    have left := a.scope_nodup distinct.1
    have right := b.scope_nodup distinct.2
    have ll := childBoundary_nodup (c := b.scope) fresh left
    have rr := childBoundary_nodup (c := a.scope) fresh right
    have subL := childBoundary_mono sub l.scope_subset r.scope_subset
    have subR := childBoundary_mono sub r.scope_subset l.scope_subset
    obtain ⟨wL,rowsL,attemptsL⟩ := ihL distinct.1 ll subL (fun _ h => (mem_childBoundary.mp h).1)
    obtain ⟨wR,rowsR,attemptsR⟩ := ihR distinct.2 rr subR (fun _ h => (mem_childBoundary.mp h).1)
    have shared : restrict a.scope b.scope ⊆ restrict c.scope d.scope := by
      intro p mem
      obtain ⟨x,y⟩ := (mem_restrict ..).mp mem
      exact (mem_restrict ..).mpr ⟨l.scope_subset x,r.scope_subset y⟩
    have size := local_search_le fresh (show (restrict a.scope b.scope).Nodup from left.filter _) sub shared
    have port := nodup_length_of_subset xs ys fresh (fun _ h => sub h)
    simp only [witnessBudget_join,witnessWidth]
    exact ⟨by omega,
      Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right (by decide) port) rowsL) rowsR,
      Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right (by decide) size) attemptsL) attemptsR⟩
  | @left a b c l ih =>
    have next : xs ⊆ childBoundary ys b.scope c.scope :=
      fun _ mem => mem_childBoundary.mpr ⟨l.scope_subset (within mem),.inl (sub mem)⟩
    obtain ⟨w,rows,attempts⟩ := ih distinct fresh next within
    simp only [witnessBudget_join,witnessWidth]
    exact ⟨by omega,
      Nat.le_trans rows (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)),
      Nat.le_trans attempts (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))⟩
  | @right a b c r ih =>
    have next : xs ⊆ childBoundary ys c.scope b.scope :=
      fun _ mem => mem_childBoundary.mpr ⟨r.scope_subset (within mem),.inl (sub mem)⟩
    obtain ⟨w,rows,attempts⟩ := ih distinct fresh next within
    simp only [witnessBudget_join,witnessWidth]
    exact ⟨by omega,Nat.le_trans rows (Nat.le_add_left _ _),
      Nat.le_trans attempts (Nat.le_add_left _ _)⟩

theorem Pruned.witnessWidth_le (h : Pruned t u) (distinct : t.distinctScopes)
    (fresh : xs.Nodup) (sub : xs ⊆ ys) (within : xs ⊆ t.scope) :
    t.witnessWidth xs ≤ u.witnessWidth ys :=
  (h.witness_bounds distinct fresh sub within).1

theorem Pruned.witnessTableBudget_le (h : Pruned t u) (distinct : t.distinctScopes)
    (fresh : xs.Nodup) (sub : xs ⊆ ys) (within : xs ⊆ t.scope) :
    (t.witnessTableBudget xs).rows ≤ (u.witnessTableBudget ys).rows ∧
    (t.witnessTableBudget xs).attempts ≤ (u.witnessTableBudget ys).attempts :=
  (h.witness_bounds distinct fresh sub within).2

theorem Pruned.witnessWidth_empty (h : Pruned t u) (distinct : t.distinctScopes) :
    t.witnessWidth [] ≤ u.witnessWidth [] :=
  h.witnessWidth_le distinct List.nodup_nil (List.Subset.refl _) (List.nil_subset _)

theorem Pruned.witnessTableBudget_empty (h : Pruned t u) (distinct : t.distinctScopes) :
    (t.witnessTableBudget []).rows ≤ (u.witnessTableBudget []).rows ∧
    (t.witnessTableBudget []).attempts ≤ (u.witnessTableBudget []).attempts :=
  h.witnessTableBudget_le distinct List.nodup_nil (List.Subset.refl _) (List.nil_subset _)

/-- Actual row allocation is monotone because each node enumerates
    all the assignments on its boundary, including unsatisfiable ones. -/
theorem Pruned.witnessTable_rows_le (h : Pruned t u) (distinct : t.distinctScopes)
    (fresh : xs.Nodup) (sub : xs ⊆ ys) (within : ∀ p ∈ xs, p ∈ t.scope)
    (old : ∀ p ∈ ys, p ∈ u.scope) :
    (t.witnessTable xs within).work.rows ≤ (u.witnessTable ys old).work.rows := by
  rw [(t.witnessTable_work xs within).1,(u.witnessTable_work ys old).1]
  exact (h.witnessTableBudget_le distinct fresh sub (fun _ p => within _ p)).1

/-- Budget acceptance is inherited even though two successful builds
    need not have taken the same number of attempts. -/
theorem Pruned.witnessTable?_mono (h : Pruned t u) (distinct : t.distinctScopes)
    (fresh : xs.Nodup) (sub : xs ⊆ ys) (within : ∀ p ∈ xs, p ∈ t.scope)
    (old : ∀ p ∈ ys, p ∈ u.scope) {maxRows maxAttempts : Nat}
    (ok : (u.witnessTable? ys old maxRows maxAttempts).isSome) :
    (t.witnessTable? xs within maxRows maxAttempts).isSome := by
  obtain ⟨rows,attempts⟩ := (u.witnessTable?_exact ..).mp ok
  obtain ⟨a,b⟩ := h.witnessTableBudget_le distinct fresh sub (fun _ p => within _ p)
  exact (t.witnessTable?_exact ..).mpr ⟨Nat.le_trans a rows,Nat.le_trans b attempts⟩

private def forbidMiddle : LocalClause Point :=
  ⟨[(1,0)],fun s => !s (1,0),fun _ _ h => congrArg Bool.not (h _ List.mem_cons_self)⟩

private def sideCheck (bit : Bool) : LocalClause Point :=
  ⟨[(0,0),(1,0),(2,0)],fun s => s (0,0) && (!s (1,0) || (s (2,0) == bit)),by
    intro a b h
    dsimp only
    rw [h (0,0) (by decide),h (1,0) (by decide),h (2,0) (by decide)]⟩

private def exampleTree : SeparatorTree Point :=
  join (join (leaf forbidMiddle) (leaf (sideCheck false))) (leaf (sideCheck true))

private def keepTriple (c : LocalClause Point) : Bool := c.sites.length == 3

/-- In coordinates x,y,z the two retained clauses require x and
    (¬y or z=bit) for opposite bits. Removing the redundant ¬y moves
    the root order from y,x,z to x,y,z. The first hit moves from row
    three to row five, while the replaced leaf saves just one scan. -/
theorem mask_attempts_counterexample :
    ∃ (tree : SeparatorTree Point) (keep : LocalClause Point → Bool),
      let small := mask keep tree
      tree.distinctScopes ∧ small.distinctScopes ∧
      (∀ seed, small.accepts seed = tree.accepts seed) ∧
      (∃ seed, tree.accepts seed = true) ∧
      (tree.witnessTableBudget []).rows = 27 ∧ (small.witnessTableBudget []).rows = 26 ∧
      (tree.witnessTableBudget []).attempts = 34 ∧ (small.witnessTableBudget []).attempts = 33 ∧
      (tree.witnessTable [] (by simp)).work.attempts = 29 ∧
      (small.witnessTable [] (by simp)).work.attempts = 30 := by
  have distinct : exampleTree.distinctScopes := by
    simp only [exampleTree,distinctScopes,forbidMiddle,sideCheck]
    decide +kernel
  refine ⟨exampleTree,keepTriple,distinct,mask_distinct _ _ distinct,?_,?_,?_⟩
  · intro seed
    simp [exampleTree,mask,forbidMiddle,sideCheck,keepTriple,accepts]
    cases seed (0,0) <;> cases seed (1,0) <;> cases seed (2,0) <;> rfl
  · exact ⟨fun p => p == (0,0),rfl⟩
  · decide +kernel

end CVLab.SeparatorTree
