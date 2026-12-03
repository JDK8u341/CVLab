import CVLab.AdaptiveTranscriptCapacity

namespace CVLab.AdaptiveCellQueries

private theorem monochrome_bound (answers : Fin n → Answer)
    (distinct : ∀ i j, answers i = answers j → i = j) (candidates : List (Fin n))
    (unique : candidates.Nodup) (answer : Option Answer)
    (same : ∀ i ∈ candidates, answer = some (answers i)) : candidates.length ≤ 1 := by
  cases candidates with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      have eq := (same a List.mem_cons_self).symm.trans (same b (List.mem_cons_of_mem _ List.mem_cons_self))
      have identical := distinct a b (Option.some.inj eq)
      exact False.elim ((List.nodup_cons.mp unique).1 (identical ▸ List.mem_cons_self))

private theorem split_length (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases h : p a <;> simp [h,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem candidate_bound (p : Policy State Answer) (family : Fin n → Config) (answers : Fin n → Answer)
    (distinct : ∀ i j, answers i = answers j → i = j)
    (two : ∀ q, ((List.finRange n).filter (fun i => family i q)).length ≤ 2)
    (k : Nat) (s : State) (xs : List (Fin n)) (sub : xs.Sublist (List.finRange n))
    (correct : ∀ i ∈ xs, (trace p (family i) s k).2 = some (answers i)) :
    xs.length ≤ max 1 (2*k) := by
  have unique := (finRange_distinct n).sublist sub
  induction k generalizing s xs with
  | zero =>
    have bound := monochrome_bound answers distinct xs unique
      (trace p (fun _ => false) s 0).2 correct
    simpa using bound
  | succ k ih =>
    cases next : p.next s with
    | inl a =>
      have bound := monochrome_bound answers distinct xs unique (some a)
        (fun i mem => by simpa [trace,next] using correct i mem)
      omega
    | inr req =>
      obtain ⟨q,more⟩ := req
      let on := xs.filter (fun i => family i q)
      let off := xs.filter (fun i => !(family i q))
      have right (i : Fin n) (mem : i ∈ on) :
          (trace p (family i) (more true) k).2 = some (answers i) := by
        obtain ⟨listed,bit⟩ := List.mem_filter.mp mem
        simpa [trace,next,bit] using correct i listed
      have left (i : Fin n) (mem : i ∈ off) :
          (trace p (family i) (more false) k).2 = some (answers i) := by
        obtain ⟨listed,bit⟩ := List.mem_filter.mp mem
        have dark : family i q = false := by simpa using bit
        simpa [trace,next,dark] using correct i listed
      have down (ys : List (Fin n)) (ss : ys.Sublist xs) (b : Bool)
          (ok : ∀ i ∈ ys, (trace p (family i) (more b) k).2 = some (answers i)) :
          ys.length ≤ max 1 (2*k) :=
        ih (more b) ys (ss.trans sub) ok (unique.sublist ss)
      have dark := down off List.filter_sublist false left
      have light := down on List.filter_sublist true right
      have sparse : on.length ≤ 2 := Nat.le_trans (sub.filter (fun i => family i q)).length_le (two q)
      have sum : on.length + off.length = xs.length := split_length xs _
      omega

/-- Every physical point reads true on at most two candidates. A finite
    policy can follow up a true answer to separate those two candidates, while
    its false branch must handle the others. The final query has only two
    outcomes even on a three-element remainder. -/
theorem two_hit_capacity (p : Policy State Answer) (k : Nat) (family : Fin n → Config)
    (answers : Fin n → Answer) (distinct : ∀ a b, answers a = answers b → a = b)
    (two : ∀ q, ((List.finRange n).filter (fun i => family i q)).length ≤ 2)
    (correct : ∀ i, (trace p (family i) p.start k).2 = some (answers i)) :
    n ≤ max 1 (2*k) := by
  simpa using candidate_bound p family answers distinct two k p.start (List.finRange n) (List.Sublist.refl _)
    (fun i _ => correct i)

end CVLab.AdaptiveCellQueries
