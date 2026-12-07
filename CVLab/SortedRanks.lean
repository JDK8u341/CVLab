import CVLab.MonotoneSearch

namespace CVLab.MonotoneSearch

variable {α : Type u}

/-- An ordered array that retains the multiplicity of each input key. -/
structure SortedRanks (le : α → α → Bool) (keys : List α) where
  entries : Array α
  sorted : entries.toList.Pairwise (fun a b => le a b = true)
  perm : entries.toList.Perm keys
  transitive : ∀ a b c, le a b = true → le b c = true → le a c = true

variable {le : α → α → Bool} {keys : List α}

def SortedRanks.prepare (le : α → α → Bool) (keys : List α)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, (le a b || le b a) = true) : SortedRanks le keys :=
  ⟨(keys.mergeSort le).toArray,by simpa using List.sorted_mergeSort trans total keys,
    by simpa using List.mergeSort_perm keys le,trans⟩

private def SortedRanks.above (index : SortedRanks le keys) (x : α) (i : Nat) : Bool :=
  (index.entries[i]?.map fun y => !(le y x)).getD true

private theorem SortedRanks.above_at (index : SortedRanks le keys) (x : α) (i : Nat)
    (within : i < index.entries.size) : index.above x i = !(le index.entries[i] x) := by
  simp [above,within]

private theorem SortedRanks.above_mono (index : SortedRanks le keys) (x : α) (i j : Nat)
    (forward : i ≤ j) (aboveI : index.above x i = true) : index.above x j = true := by
  by_cases jIn : j < index.entries.size
  · by_cases same : i = j
    · rwa [← same]
    · have iIn : i < index.entries.size := by omega
      rw [above_at _ _ _ iIn,Bool.not_eq_true'] at aboveI
      rw [above_at _ _ _ jIn,Bool.not_eq_true']
      have order := List.pairwise_iff_getElem.mp index.sorted i j
        (by simpa using iIn) (by simpa using jIn) (by omega)
      apply Bool.eq_false_iff.mpr
      intro atJ
      have atI := index.transitive _ _ _ (by simpa using order) atJ
      rw [atI] at aboveI
      contradiction
  · simp [above,Array.getElem?_eq_none (Nat.le_of_not_lt jIn)]

def SortedRanks.rank (index : SortedRanks le keys) (x : α) : Result :=
  search (index.above x) 0 index.entries.size

private theorem prefix_filters (xs : List α) (p : α → Bool) (n : Nat) (fits : n ≤ xs.length)
    (left : ∀ i (h : i < xs.length), i < n → p xs[i] = true)
    (right : ∀ i (h : i < xs.length), n ≤ i → p xs[i] = false) :
    xs.filter p = xs.take n ∧ xs.filter (fun e => !p e) = xs.drop n := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero =>
      have clear (y : α) (member : y ∈ a::xs) : p y = false := by
        obtain ⟨i,bound,rfl⟩ := List.mem_iff_getElem.mp member
        exact right i bound (Nat.zero_le _)
      exact ⟨List.filter_eq_nil_iff.mpr (fun y mem => Bool.eq_false_iff.mp (clear y mem)),
        List.filter_eq_self.mpr (fun y mem => by simp [clear y mem])⟩
    | succ m =>
      change m+1 ≤ xs.length+1 at fits
      have first : p a = true := left 0 (by simp) (by omega)
      have tail := ih m (by omega)
        (fun i bound earlier => by simpa using left (i+1) (by simpa using bound) (by omega))
        (fun i bound later => by simpa using right (i+1) (by simpa using bound) (by omega))
      simp [List.filter_cons,first,tail.1,tail.2]

/-- A rank is an ordinal cut of the sorted sequence. Its two sides
are the stable filters given by the comparison and its complement. -/
theorem SortedRanks.rank_partition (index : SortedRanks le keys) (x : α) :
    let n := (index.rank x).index
    n ≤ index.entries.size ∧
      index.entries.toList.filter (fun e => le e x) = index.entries.toList.take n ∧
      index.entries.toList.filter (fun e => !(le e x)) = index.entries.toList.drop n := by
  have split := search_spec (index.above x) (index.above_mono x) 0 index.entries.size (Nat.zero_le _)
  change _ ∧ (index.rank x).index ≤ index.entries.size ∧ _ at split
  exact ⟨split.2.1,prefix_filters index.entries.toList (fun e => le e x) (index.rank x).index
    (by simpa using split.2.1)
    (fun i bound earlier => by
      have hit := split.2.2.1 i (Nat.zero_le _) earlier
      rw [above_at _ _ _ (by simpa using bound),Bool.not_eq_false'] at hit
      simpa using hit)
    (fun i bound later => by
      have hit := split.2.2.2 i later (by simpa using bound)
      rw [above_at _ _ _ (by simpa using bound),Bool.not_eq_true'] at hit
      simpa using hit)⟩

theorem SortedRanks.rank_exact (index : SortedRanks le keys) (x : α) :
    (index.rank x).index = keys.countP (fun e => le e x) := by
  have partition := index.rank_partition x
  rw [List.countP_eq_length_filter,← (index.perm.filter (fun e => le e x)).length_eq,
    partition.2.1,List.length_take_of_le (by simpa using partition.1)]

theorem SortedRanks.rank_comparisons (index : SortedRanks le keys) (x : α) :
    (index.rank x).comparisons ≤ index.entries.size.log2+1 := by
  apply comparison_bound
  by_cases empty : index.entries.size = 0
  · simp [empty]
  · simpa using (Nat.log2_lt empty).mp (Nat.lt_succ_self _)

private theorem count_between (le : α → α → Bool) (keys : List α) (lo hi : α)
    (ordered : ∀ x, le x lo = true → le x hi = true) :
    keys.countP (fun x => le x hi) = keys.countP (fun x => le x lo) +
      keys.countP (fun x => !(le x lo) && le x hi) := by
  induction keys with
  | nil => rfl
  | cons x tail ih =>
    cases lower : le x lo <;> cases upper : le x hi
    · simp [List.countP_cons,lower,upper,ih]
    · simp [List.countP_cons,lower,upper,ih,Nat.add_assoc]
    · have same := ordered x lower
      rw [upper] at same
      contradiction
    · simp [List.countP_cons,lower,upper,ih]
      omega

/-- Parity of keys above `lo` and at or below `hi`, with actual comparison count. -/
def SortedRanks.oddBetween (index : SortedRanks le keys) (lo hi : α) : Bool × Nat :=
  let before := index.rank lo
  let through := index.rank hi
  (decide ((through.index-before.index) % 2 = 1),before.comparisons+through.comparisons)

theorem SortedRanks.oddBetween_exact (index : SortedRanks le keys) (lo hi : α)
    (ordered : le lo hi = true) :
    (index.oddBetween lo hi).1 = decide ((keys.countP (fun x => !(le x lo) && le x hi))%2 = 1) := by
  simp only [oddBetween,index.rank_exact]
  rw [count_between le keys lo hi (fun x lower => index.transitive x lo hi lower ordered),
    Nat.add_sub_cancel_left]

theorem SortedRanks.oddBetween_comparisons (index : SortedRanks le keys) (lo hi : α) :
    (index.oddBetween lo hi).2 ≤ 2*(index.entries.size.log2+1) := by
  have before := index.rank_comparisons lo
  have through := index.rank_comparisons hi
  change (index.rank lo).comparisons+(index.rank hi).comparisons ≤ _
  omega

end CVLab.MonotoneSearch
