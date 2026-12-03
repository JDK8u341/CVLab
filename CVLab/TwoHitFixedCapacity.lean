import CVLab.GliderFixedClockSearch

namespace CVLab.AdaptiveCellQueries

/-- The k distinct unit responses in the k measured coordinates. -/
private def unitWords : Nat → List (List Bool)
  | 0 => []
  | k+1 => (true :: List.replicate k false) :: (unitWords k).map (false :: ·)

private theorem unitWords_length (k : Nat) : (unitWords k).length = k := by
  induction k <;> simp_all [unitWords]

private theorem zero_word (bits : List Bool) (h : bits.countP id = 0) :
    bits = List.replicate bits.length false := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [List.countP_cons] at h
    have clear : rest.countP id = 0 := by simpa using h
    simp only [List.length_cons,List.replicate_succ,List.cons.injEq,true_and]
    exact ih clear

private theorem unit_word (bits : List Bool) (h : bits.countP id = 1) : bits ∈ unitWords bits.length := by
  induction bits with
  | nil => simp at h
  | cons b rest ih =>
    cases b <;> simp [List.countP_cons] at h
    · simp [unitWords,ih h]
    · simp only [List.length_cons,unitWords,List.mem_cons,List.cons.injEq,true_and]
      exact Or.inl (zero_word rest (by simpa using h))

private def zeros (rows : List (List Bool)) := rows.filter fun w => w.countP id == 0
private def units (rows : List (List Bool)) := rows.filter fun w => w.countP id == 1
private def weight (rows : List (List Bool)) := (rows.map (fun w => w.countP id)).sum

private theorem row_bound (rows : List (List Bool)) :
    2*rows.length ≤ 2*(zeros rows).length + (units rows).length + weight rows := by
  induction rows with
  | nil => simp [zeros,units,weight]
  | cons w ws ih =>
    by_cases z : w.countP id = 0
    · simp only [zeros,units,weight,List.map_cons,List.sum_cons] at *
      simp [z]; omega
    · by_cases u : w.countP id = 1
      · simp only [zeros,units,weight,List.map_cons,List.sum_cons] at *
        simp [u]; omega
      · simp only [zeros,units,weight,List.map_cons,List.sum_cons] at *
        simp [z,u]; omega

private theorem first_column (xs : List α) (f : α → Config) (q : Point) (qs : List Point) :
    weight (xs.map (fun i => (q::qs).map (f i))) =
      (xs.filter (fun i => f i q)).length + weight (xs.map (fun i => qs.map (f i))) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [weight,List.map_cons,List.sum_cons] at *
    cases h : f i q <;> simp only [h,List.countP_cons,id_eq,if_true,if_false,Bool.false_eq_true,
      List.filter_cons,List.length_cons,Nat.add_zero] <;> omega

private theorem all_dark_weight (xs : List α) : weight (xs.map (fun _ => [])) = 0 := by
  induction xs <;> simp_all [weight]

private theorem column_bound (xs : List α) (f : α → Config) (sites : List Point)
    (two : ∀ q, (xs.filter (fun i => f i q)).length ≤ 2) :
    weight (xs.map (fun i => sites.map (f i))) ≤ 2*sites.length := by
  induction sites with
  | nil => simp [all_dark_weight]
  | cons q qs ih =>
    rw [first_column]
    have := two q
    simp only [List.length_cons]
    omega

/-- A fixed list of sites identifies at most one zero response and at most
    one distinct unit response per list position. Each remaining response
    has weight at least two, while the total weight is at most twice the
    number of sites. Repeating a site is permitted. -/
theorem two_hit_fixed_capacity (sites : List Point) (family : Fin n → Config)
    (separates : ∀ i j, sites.map (family i) = sites.map (family j) → i = j)
    (two : ∀ q, ((List.finRange n).filter (fun i => family i q)).length ≤ 2) :
    2*(n-1) ≤ 3*sites.length := by
  let rows := (List.finRange n).map (fun i => sites.map (family i))
  have fixedSize (w : List Bool) (mem : w ∈ rows) : w.length = sites.length := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    simp
  have noDup : rows.Nodup := List.pairwise_map.mpr ((finRange_distinct n).imp fun ne eq => ne (separates _ _ eq))
  have zeroBound : (zeros rows).length ≤ 1 := by
    apply nodup_length_of_subset _ [List.replicate sites.length false] (List.filter_sublist.nodup noDup)
    intro w mem
    obtain ⟨listed,zero⟩ := List.mem_filter.mp mem
    simp only [List.mem_singleton]
    simpa only [fixedSize w listed] using zero_word w (beq_iff_eq.mp zero)
  have unitBound : (units rows).length ≤ sites.length := by
    rw [← unitWords_length sites.length]
    apply nodup_length_of_subset _ _ (List.filter_sublist.nodup noDup)
    intro w mem
    obtain ⟨listed,one⟩ := List.mem_filter.mp mem
    simpa only [fixedSize w listed] using unit_word w (beq_iff_eq.mp one)
  have total := column_bound (List.finRange n) family sites two
  change weight rows ≤ 2*sites.length at total
  have allRows := row_bound rows
  have length : rows.length = n := by simp [rows]
  omega

end CVLab.AdaptiveCellQueries

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.SingleClock

theorem fixed_capacity (H : Nat) (sites : List Point) (dec : List Bool → Nat)
    (correct : ∀ i : Fin H, dec (sites.map (frame i.val)) = i.val) :
    2*(H-1) ≤ 3*sites.length := by
  apply AdaptiveCellQueries.two_hit_fixed_capacity sites (fun i : Fin H => frame i.val) _ (two_hits H)
  intro i j same
  exact Fin.ext ((correct i).symm.trans ((congrArg dec same).trans (correct j)))

/-- Exact minimum length of any fixed location list, with an arbitrary
    reconstruction algorithm and an upper budget k. -/
theorem fixed_budget_iff (H k : Nat) :
    (∃ (sites : List Point) (dec : List Bool → Nat), sites.length ≤ k ∧
      ∀ i : Fin H, dec (sites.map (frame i.val)) = i.val) ↔ fixedClockBudget H ≤ k := by
  constructor
  · rintro ⟨sites,dec,len,ok⟩
    have lower := fixed_capacity H sites dec ok
    unfold fixedClockBudget
    omega
  · intro fits
    exact ⟨fixedSites 0 H,readFixed 0 H,(fixedSites_length 0 H) ▸ fits,
      fun i => readFixed_exact 0 H i.val (Nat.zero_le _) (by simp)⟩

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.SingleClock
