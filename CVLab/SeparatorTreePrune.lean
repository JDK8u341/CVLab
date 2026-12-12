import CVLab.SeparatorAttachmentWidth

namespace CVLab.SeparatorTree

variable {α : Type}

/-- A comparison of scopes and grouping only. A leaf can be replaced
    by one with fewer sites, including the empty clause. Either child
    can be dropped without regrouping the surviving subtrees. -/
inductive Pruned : SeparatorTree α → SeparatorTree α → Prop
  | leaf {a b : LocalClause α} (sites : a.sites ⊆ b.sites) : Pruned (.leaf a) (.leaf b)
  | join {a b c d : SeparatorTree α} (l : Pruned a c) (r : Pruned b d) :
      Pruned (.join a b) (.join c d)
  | left {a b c : SeparatorTree α} (l : Pruned a b) : Pruned a (.join b c)
  | right {a b c : SeparatorTree α} (r : Pruned a c) : Pruned a (.join b c)

theorem Pruned.refl (t : SeparatorTree α) : Pruned t t := by
  induction t with
  | leaf _ => exact .leaf (List.Subset.refl _)
  | join _ _ l r => exact .join l r

theorem Pruned.nodeCount_le {t u : SeparatorTree α} (h : Pruned t u) :
    t.nodeCount ≤ u.nodeCount := by
  induction h <;> simp only [nodeCount] <;> omega

variable [DecidableEq α] {t u : SeparatorTree α} {xs ys : List α}

theorem Pruned.scope_subset (h : Pruned t u) : t.scope ⊆ u.scope := by
  induction h with
  | leaf sub => exact sub
  | join _ _ l r =>
    intro p mem
    exact (mem_join_scope ..).mpr (((mem_join_scope ..).mp mem).imp (fun h => l h) (fun h => r h))
  | left _ l => exact fun _ mem => (mem_join_scope ..).mpr (.inl (l mem))
  | right _ r => exact fun _ mem => (mem_join_scope ..).mpr (.inr (r mem))

theorem childBoundary_nodup {a b c : List α} (outer : a.Nodup) (inner : b.Nodup) :
    (childBoundary a b c).Nodup :=
  regionUnion_distinct _ _ (outer.filter _) (inner.filter _)

theorem childBoundary_mono {a b c d : List α} (port : xs ⊆ ys) (child : a ⊆ c)
    (sibling : b ⊆ d) : childBoundary xs a b ⊆ childBoundary ys c d := by
  intro p mem
  obtain ⟨inside,given⟩ := mem_childBoundary.mp mem
  exact mem_childBoundary.mpr ⟨child inside,given.imp (fun h => port h) (fun h => sibling h)⟩

private theorem port_subset {a b c d : SeparatorTree α} (l : Pruned a c) (r : Pruned b d)
    (port : ∀ p ∈ xs, p ∈ (join a b).scope → p ∈ ys) :
    childBoundary xs a.scope b.scope ⊆ childBoundary ys c.scope d.scope := by
  intro p mem
  obtain ⟨inside,given⟩ := mem_childBoundary.mp mem
  exact mem_childBoundary.mpr ⟨l.scope_subset inside,given.imp
    (fun h => port p h ((mem_join_scope ..).mpr (.inl inside))) (fun h => r.scope_subset h)⟩

private theorem length_le (fresh : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length :=
  nodup_length_of_subset _ _ fresh (fun _ h => sub h)

/-- During contraction a boundary variable outside the retained scope
    is charged only at the root of the smaller tree. Candidate counts
    use boundaries contained in the corresponding scopes. -/
private theorem Pruned.bounds (h : Pruned t u) (distinct : t.distinctScopes)
    (fresh : xs.Nodup) (port : ∀ p ∈ xs, p ∈ t.scope → p ∈ ys) :
    t.width xs ≤ max xs.length (u.width ys) ∧
    (xs ⊆ t.scope → t.candidateBound xs ≤ u.candidateBound ys) := by
  induction h generalizing xs ys with
  | @leaf a b sites =>
    have size := length_le (show a.sites.Nodup from distinct) sites
    constructor
    · simp only [width]; omega
    intro within
    have outer := length_le fresh (show xs ⊆ ys from fun _ h => port _ h (within h))
    simp only [candidateBound]
    exact Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  | @join a b c d l r ihL ihR =>
    have ll := childBoundary_nodup (c := b.scope) fresh (a.scope_nodup distinct.1)
    have rr := childBoundary_nodup (c := a.scope) fresh (b.scope_nodup distinct.2)
    have subL := port_subset l r port
    have subR := port_subset (xs := xs) (ys := ys) r l
      (fun p h member => port p h ((mem_join_scope ..).mpr ((mem_join_scope ..).mp member).symm))
    have lenL := length_le ll subL
    have lenR := length_le rr subR
    obtain ⟨wL,cL⟩ := ihL (ys := childBoundary ys c.scope d.scope) distinct.1 ll
      (fun _ h _ => subL h)
    obtain ⟨wR,cR⟩ := ihR (ys := childBoundary ys d.scope c.scope) distinct.2 rr
      (fun _ h _ => subR h)
    have bL := c.boundary_le_width (childBoundary ys c.scope d.scope)
    have bR := d.boundary_le_width (childBoundary ys d.scope c.scope)
    constructor
    · simp only [width]; omega
    intro within
    have outer := length_le fresh (show xs ⊆ ys from fun _ h => port _ h (within h))
    simp only [candidateBound]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.pow_le_pow_right (n := 2) (by decide) (by omega))
      (cL (fun _ h => (mem_childBoundary.mp h).1))) (cR (fun _ h => (mem_childBoundary.mp h).1))
  | @left a b c l ih =>
    have next : ∀ p ∈ xs, p ∈ a.scope → p ∈ childBoundary ys b.scope c.scope :=
      fun p h mem => mem_childBoundary.mpr ⟨l.scope_subset mem,.inl (port p h mem)⟩
    obtain ⟨width',cost⟩ := ih distinct fresh next
    constructor
    · simp only [width]; omega
    intro within
    simp only [candidateBound]
    exact Nat.le_trans (cost within) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  | @right a b c r ih =>
    have next : ∀ p ∈ xs, p ∈ a.scope → p ∈ childBoundary ys c.scope b.scope :=
      fun p h mem => mem_childBoundary.mpr ⟨r.scope_subset mem,.inl (port p h mem)⟩
    obtain ⟨width',cost⟩ := ih distinct fresh next
    constructor
    · simp only [width]; omega
    intro within
    simp only [candidateBound]
    exact Nat.le_trans (cost within) (Nat.le_add_left _ _)

theorem Pruned.width_le (h : Pruned t u) (distinct : t.distinctScopes)
    (fresh : xs.Nodup) (sub : xs ⊆ ys) : t.width xs ≤ u.width ys := by
  have := (h.bounds distinct fresh (ys := ys) (fun _ mem _ => sub mem)).1
  have bound := Nat.le_trans (length_le fresh sub) (u.boundary_le_width ys)
  omega

theorem Pruned.width_empty (h : Pruned t u) (distinct : t.distinctScopes) :
    t.width [] ≤ u.width [] :=
  h.width_le distinct List.nodup_nil (List.Subset.refl _)

theorem Pruned.candidateBound_le (h : Pruned t u) (distinct : t.distinctScopes)
    (fresh : xs.Nodup) (sub : xs ⊆ ys) (within : xs ⊆ t.scope) :
    t.candidateBound xs ≤ u.candidateBound ys :=
  (h.bounds distinct fresh (ys := ys) (fun _ mem _ => sub mem)).2 within

theorem Pruned.candidateBound_empty (h : Pruned t u) (distinct : t.distinctScopes) :
    t.candidateBound [] ≤ u.candidateBound [] :=
  h.candidateBound_le distinct List.nodup_nil (List.Subset.refl _) (List.nil_subset _)

section Mask

omit [DecidableEq α]

/-- Leave the binary grouping unchanged. An omitted leaf is tautological
    and has no sites. -/
def mask (keep : LocalClause α → Bool) : SeparatorTree α → SeparatorTree α
  | .leaf clause => if keep clause then .leaf clause else .leaf ⟨[],fun _ => true,fun _ _ _ => rfl⟩
  | .join l r => .join (mask keep l) (mask keep r)

theorem mask_pruned (keep : LocalClause α → Bool) (tree : SeparatorTree α) :
    Pruned (mask keep tree) tree := by
  induction tree with
  | leaf clause =>
    rw [mask]
    split
    · exact Pruned.refl _
    · exact .leaf (List.nil_subset _)
  | join l r left right => exact .join left right

theorem mask_nodes (keep : LocalClause α → Bool) (tree : SeparatorTree α) :
    (mask keep tree).nodeCount = tree.nodeCount := by
  induction tree with
  | leaf clause => rw [mask]; split <;> rfl
  | join l r left right => rw [mask,nodeCount,nodeCount,left,right]

theorem mask_distinct (keep : LocalClause α → Bool) (tree : SeparatorTree α)
    (old : tree.distinctScopes) : (mask keep tree).distinctScopes := by
  induction tree with
  | leaf clause =>
    rw [mask]
    split
    · exact old
    · exact List.nodup_nil
  | join l r left right => exact ⟨left old.1,right old.2⟩

theorem mask_accepts (keep : LocalClause α → Bool) (tree : SeparatorTree α) (seed : α → Bool)
    (ok : tree.accepts seed = true) : (mask keep tree).accepts seed = true := by
  induction tree with
  | leaf clause => rw [mask]; split; exact ok; rfl
  | join l r left right =>
    have both := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨left both.1,right both.2⟩

end Mask

theorem mask_width (keep : LocalClause α → Bool) (tree : SeparatorTree α)
    (old : tree.distinctScopes) : (mask keep tree).width [] ≤ tree.width [] :=
  (mask_pruned keep tree).width_empty (mask_distinct keep tree old)

theorem mask_candidates (keep : LocalClause α → Bool) (tree : SeparatorTree α)
    (old : tree.distinctScopes) : (mask keep tree).candidateBound [] ≤ tree.candidateBound [] :=
  (mask_pruned keep tree).candidateBound_empty (mask_distinct keep tree old)

private def testLeaf (sites : List Nat) : SeparatorTree Nat :=
  .leaf ⟨sites,fun _ => true,fun _ _ _ => rfl⟩

/-- Without uniqueness of sites the first [0] can hide both occurrences
    of zero in [0,0]. Masking that first leaf exposes [0,0,1] at a cut
    that used to have the two entries [0,1]. -/
theorem repeated_sites_counterexample :
    ∃ (tree : SeparatorTree Nat) (keep : LocalClause Nat → Bool),
      Pruned (mask keep tree) tree ∧ (mask keep tree).nodeCount = tree.nodeCount ∧
      tree.width [] = 2 ∧ (mask keep tree).width [] = 3 := by
  let tree := join (join (testLeaf [0]) (join (testLeaf [0,0]) (testLeaf [1]))) (testLeaf [0,1])
  let keep := fun c : LocalClause Nat => c.sites != [0]
  exact ⟨tree,keep,mask_pruned _ _,mask_nodes _ _,by decide +kernel⟩

end CVLab.SeparatorTree
