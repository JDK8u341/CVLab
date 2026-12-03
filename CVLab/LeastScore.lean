namespace CVLab.LeastScore

private def byLeastScore (prev : Option (α × Nat)) (next : α × Nat) : Option (α × Nat) :=
  match prev with
  | none => some next
  | some prior => if prior.2 ≤ next.2 then some prior else some next

private theorem byLeastScore_exact (items : List (α × Nat)) (initial : Option (α × Nat)) :
    match items.foldl byLeastScore initial with
    | none => initial = none ∧ items = []
    | some chosen => (initial = some chosen ∨ chosen ∈ items) ∧
        (∀ i, initial = some i → chosen.2 ≤ i.2) ∧ ∀ i ∈ items, chosen.2 ≤ i.2 := by
  induction items generalizing initial with
  | nil => cases initial <;> simp
  | cons head tail ih =>
    cases initial with
    | none =>
      simp only [List.foldl_cons, byLeastScore]
      have h := ih (some head)
      cases result : tail.foldl byLeastScore (some head) with
      | none => simp [result] at h
      | some chosen =>
        rw [result] at h
        obtain ⟨kept,small,rest⟩ := h
        refine ⟨?_,by simp,?_⟩
        · rcases kept with eq | listed
          · exact .inr (List.mem_cons.mpr (.inl (Option.some.inj eq).symm))
          · exact .inr (List.mem_cons_of_mem _ listed)
        · intro i listed
          rcases List.mem_cons.mp listed with rfl | list
          · exact small _ rfl
          · exact rest _ list
    | some prior =>
      let next := if prior.2 ≤ head.2 then prior else head
      have procedure : byLeastScore (some prior) head = some next := by
        change (if prior.2 ≤ head.2 then some prior else some head) = some next
        by_cases bound : prior.2 ≤ head.2 <;> simp [next,bound]
      have low : next.2 ≤ prior.2 ∧ next.2 ≤ head.2 := by
        unfold next
        split <;> rename_i pick
        · exact ⟨Nat.le_refl _,pick⟩
        · exact ⟨Nat.le_of_lt (Nat.lt_of_not_ge pick),Nat.le_refl _⟩
      rw [List.foldl_cons,procedure]
      have h := ih (some next)
      cases result : tail.foldl byLeastScore (some next) with
      | none => simp [result] at h
      | some chosen =>
        rw [result] at h
        obtain ⟨picked,small,rest⟩ := h
        refine ⟨?_,fun i eq => (Option.some.inj eq) ▸ Nat.le_trans (small _ rfl) low.1,?_⟩
        · rcases picked with eq | listed
          · have same := Option.some.inj eq
            by_cases bound : prior.2 ≤ head.2
            · exact .inl (congrArg some ((if_pos bound).symm.trans same))
            · exact .inr (List.mem_cons.mpr (.inl ((if_neg bound).symm.trans same).symm))
          · exact .inr (List.mem_cons_of_mem _ listed)
        · intro i listed
          rcases List.mem_cons.mp listed with rfl | list
          · exact Nat.le_trans (small _ rfl) low.2
          · exact rest _ list

/-- Return the earliest item with the minimum score. -/
def select (items : List (α × Nat)) : Option (α × Nat) :=
  items.foldl byLeastScore none

theorem select_exact (items : List (α × Nat)) :
    match select items with
    | none => items = []
    | some chosen => chosen ∈ items ∧ ∀ other ∈ items, chosen.2 ≤ other.2 := by
  unfold select
  have proof := byLeastScore_exact items none
  cases result : items.foldl byLeastScore none with
  | none => rw [result] at proof; exact proof.2
  | some chosen =>
    rw [result] at proof
    exact ⟨proof.1.resolve_left (by simp), proof.2.2⟩

end CVLab.LeastScore
