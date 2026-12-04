import Std.Data.TreeMap.Lemmas

namespace CVLab.OrderedCutKeys

open Std
open Std.DTreeMap.Internal (Impl)

universe v

/-- The result is absent exactly when there is no candidate, and otherwise is a best candidate. -/
def Best (prefer : Nat → Nat → Prop) (candidate : Nat → Prop) : Option Nat → Prop
  | none => ∀ i, ¬ candidate i
  | some i => candidate i ∧ ∀ j, candidate j → prefer j i

private theorem Best.transfer {prefer : Nat → Nat → Prop} {before after : Nat → Prop} {result : Option Nat}
    (transitive : ∀ {a b c}, prefer a b → prefer b c → prefer a c)
    (back : ∀ i, after i → before i)
    (dominates : ∀ i, before i → ∃ j, after j ∧ prefer i j)
    (solved : Best prefer after result) : Best prefer before result := by
  cases result with
  | none =>
    intro i used
    obtain ⟨j,h,_⟩ := dominates i used
    exact solved j h
  | some chosen =>
    refine ⟨back _ solved.1,?_⟩
    intro i used
    obtain ⟨j,h,order⟩ := dominates i used
    exact transitive order (solved.2 j h)

variable {β : Nat → Type v}

private def Has (t : Impl Nat β) (i : Nat) : Prop := i ∈ t.toListModel.map Sigma.fst

private theorem has_inner {size k : Nat} {v : β k} {l r : Impl Nat β} {i : Nat} :
    Has (.inner size k v l r) i ↔ Has l i ∨ i = k ∨ Has r i := by
  simp [Has,Impl.toListModel_inner,List.map_append]

private theorem below {size k : Nat} {v : β k} {l r : Impl Nat β}
    (tree : (Impl.inner size k v l r).Ordered) {i : Nat} (found : Has l i) : i < k := by
  obtain ⟨p,whereAt,rfl⟩ := List.mem_map.mp found
  exact Nat.compare_eq_lt.mp (tree.compare_left whereAt)

private theorem above {size k : Nat} {v : β k} {l r : Impl Nat β}
    (tree : (Impl.inner size k v l r).Ordered) {i : Nat} (found : Has r i) : k < i := by
  obtain ⟨p,whereAt,rfl⟩ := List.mem_map.mp found
  exact Nat.compare_eq_lt.mp (tree.compare_right whereAt)

private def pool (fits : Nat → Prop) (tree : Impl Nat β) (best : Option Nat) (x : Nat) : Prop :=
  (Has tree x ∨ best = some x) ∧ fits x

private theorem bestLeaf (prefer fits : Nat → Nat → Prop) (test : Nat) (best : Option Nat)
    (same : ∀ i, prefer i i) (valid : ∀ i, best = some i → fits test i) :
    Best prefer (pool (fits test) (.leaf : Impl Nat β) best) best := by
  cases best with
  | none => simp [Best,pool,Has,Impl.toListModel_leaf]
  | some i =>
    refine ⟨⟨.inr rfl,valid i rfl⟩,?_⟩
    intro j found
    have eq : i = j := by simpa [pool,Has,Impl.toListModel_leaf] using found.1
    subst j
    exact same i

private theorem predecessor_go (c : Nat) (tree : Impl Nat β) (ordered : tree.Ordered) (best : Option Nat)
    (valid : ∀ p, best = some p → p < c)
    (bound : ∀ p k, best = some p → Has tree k → p ≤ k) :
    Best (· ≤ ·) (pool (· < c) tree best) (Impl.getKeyLT?.go c best tree) := by
  induction tree generalizing best with
  | leaf => exact bestLeaf _ (fun c i => i < c) c best Nat.le_refl valid
  | inner size k data l r ihl ihr =>
    rw [Impl.getKeyLT?.go]
    split
    · rename_i compareGT
      have belowC : k < c := Nat.compare_eq_gt.mp compareGT
      have holds : Has (.inner size k data l r) k := has_inner.mpr (.inr (.inl rfl))
      have rec := ihr ordered.right (some k) (fun p eq => (Option.some.inj eq) ▸ belowC)
        (fun p j eq used => (Option.some.inj eq) ▸ Nat.le_of_lt (above ordered used))
      apply Best.transfer (prefer := (· ≤ ·)) Nat.le_trans _ _ rec
      · intro j uses
        refine ⟨?_,uses.2⟩
        rcases uses.1 with right | root
        · exact .inl (has_inner.mpr (.inr (.inr right)))
        · exact .inl (Option.some.inj root ▸ holds)
      · intro j uses
        have root : pool (· < c) r (some k) k := ⟨.inr rfl,belowC⟩
        rcases uses.1 with seen | saved
        · rcases has_inner.mp seen with left | rfl | right
          · exact ⟨k,root,Nat.le_of_lt (below ordered left)⟩
          · exact ⟨j,root,Nat.le_refl _⟩
          · exact ⟨j,⟨.inl right,uses.2⟩,Nat.le_refl _⟩
        · exact ⟨k,root,bound _ _ saved holds⟩
    · rename_i compareOther
      have upper : c ≤ k := Nat.le_of_not_gt (fun h => compareOther (Nat.compare_eq_gt.mpr h))
      have rec := ihl ordered.left best valid
        (fun p j eq used => bound p j eq (has_inner.mpr (.inl used)))
      apply Best.transfer (prefer := (· ≤ ·)) Nat.le_trans _ _ rec
      · intro j uses
        exact ⟨uses.1.imp (fun h => has_inner.mpr (.inl h)) id,uses.2⟩
      · intro j uses
        refine ⟨j,⟨?_,uses.2⟩,Nat.le_refl _⟩
        rcases uses.1 with seen | saved
        · rcases has_inner.mp seen with left | rfl | right
          · exact .inl left
          · exact False.elim (Nat.not_lt_of_ge upper uses.2)
          · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans upper (Nat.le_of_lt (above ordered right))) uses.2)
        · exact .inr saved

private theorem successor_go (c : Nat) (tree : Impl Nat β) (ordered : tree.Ordered) (best : Option Nat)
    (valid : ∀ p, best = some p → c < p)
    (bound : ∀ p k, best = some p → Has tree k → k ≤ p) :
    Best (· ≥ ·) (pool (c < ·) tree best) (Impl.getKeyGT?.go c best tree) := by
  induction tree generalizing best with
  | leaf => exact bestLeaf _ (· < ·) c best Nat.le_refl valid
  | inner size k data l r ihl ihr =>
    rw [Impl.getKeyGT?.go]
    split
    · rename_i compareLT
      have aboveC : c < k := Nat.compare_eq_lt.mp compareLT
      have holds : Has (.inner size k data l r) k := has_inner.mpr (.inr (.inl rfl))
      have rec := ihl ordered.left (some k) (fun p eq => (Option.some.inj eq) ▸ aboveC)
        (fun p j eq used => (Option.some.inj eq) ▸ Nat.le_of_lt (below ordered used))
      apply Best.transfer (prefer := (· ≥ ·)) (fun ab bc => Nat.le_trans bc ab) _ _ rec
      · intro j uses
        refine ⟨?_,uses.2⟩
        rcases uses.1 with left | root
        · exact .inl (has_inner.mpr (.inl left))
        · exact .inl (Option.some.inj root ▸ holds)
      · intro j uses
        have root : pool (c < ·) l (some k) k := ⟨.inr rfl,aboveC⟩
        rcases uses.1 with seen | saved
        · rcases has_inner.mp seen with left | rfl | right
          · exact ⟨j,⟨.inl left,uses.2⟩,Nat.le_refl _⟩
          · exact ⟨j,root,Nat.le_refl _⟩
          · exact ⟨k,root,Nat.le_of_lt (above ordered right)⟩
        · exact ⟨k,root,bound _ _ saved holds⟩
    · rename_i compareOther
      have lower : k ≤ c := Nat.le_of_not_gt (fun h => compareOther (Nat.compare_eq_lt.mpr h))
      have rec := ihr ordered.right best valid
        (fun p j eq used => bound p j eq (has_inner.mpr (.inr (.inr used))))
      apply Best.transfer (prefer := (· ≥ ·)) (fun ab bc => Nat.le_trans bc ab) _ _ rec
      · intro j uses
        exact ⟨uses.1.imp (fun h => has_inner.mpr (.inr (.inr h))) id,uses.2⟩
      · intro j uses
        refine ⟨j,⟨?_,uses.2⟩,Nat.le_refl _⟩
        rcases uses.1 with seen | saved
        · rcases has_inner.mp seen with left | rfl | right
          · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt (below ordered left)) lower) uses.2)
          · exact False.elim (Nat.not_lt_of_ge lower uses.2)
          · exact .inl right
        · exact .inr saved

private theorem mem_map {α : Type v} (table : TreeMap Nat α) (p : Nat) : p ∈ table ↔ Has table.inner.inner p := by
  change table.inner.inner.contains p = true ↔ _
  rw [Impl.contains_eq_containsKey table.inner.wf.ordered]
  rw [Std.Internal.List.containsKey_eq_true_iff_exists_mem]
  simp only [Has,List.mem_map,beq_iff_eq]

/-- Lean 4.19's tree query follows one branch per comparison and returns the strict predecessor. -/
theorem predecessor (table : TreeMap Nat α) (c : Nat) :
    Best (· ≤ ·) (fun p => p ∈ table ∧ p < c) (table.getKeyLT? c) := by
  have result := predecessor_go c table.inner.inner table.inner.wf.ordered none (by simp) (by simp)
  have pool_eq : pool (· < c) table.inner.inner none = (fun p => p ∈ table ∧ p < c) := by
    funext p
    simp [pool,mem_map]
  exact pool_eq ▸ result

/-- Lean 4.19's tree query follows one branch per comparison and returns the strict successor. -/
theorem successor (table : TreeMap Nat α) (c : Nat) :
    Best (· ≥ ·) (fun p => p ∈ table ∧ c < p) (table.getKeyGT? c) := by
  have result := successor_go c table.inner.inner table.inner.wf.ordered none (by simp) (by simp)
  have pool_eq : pool (c < ·) table.inner.inner none = (fun p => p ∈ table ∧ c < p) := by
    funext p
    simp [pool,mem_map]
  exact pool_eq ▸ result

end CVLab.OrderedCutKeys
