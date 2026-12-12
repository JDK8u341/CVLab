import CVLab.FrontSixthExactEliminate
import CVLab.FrontSixthExactGrouping

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket

variable {n k : Nat} {ds : List (Diagram n)} {done order : List CVLab.Point}
  {owner : CVLab.Point → Nat} {group : Nat → List CVLab.Point}

/-- Each component lies inside a single group. Only used points need
    an address in their group. Membership in other groups is harmless. -/
private def Grouped (owner : CVLab.Point → Nat) (group : Nat → List CVLab.Point)
    (d : Diagram n) :=
  ∃ a, ∀ p ∈ d.tree.scope, owner p = a ∧ p ∈ group a

private theorem gathered (p : CVLab.Point) (all : ∀ d ∈ ds, Grouped owner group d) :
    ∀ q ∈ (gather p ds).tree.scope, owner q = owner p ∧ q ∈ group (owner p) := by
  intro q h
  obtain ⟨d,hit,mem⟩ := (mem_fold ..).mp h
  obtain ⟨present,used⟩ := List.mem_filter.mp hit
  obtain ⟨a,atGroup⟩ := all d present
  rw [(atGroup p (List.contains_iff_mem.mp used)).1]
  exact atGroup q mem

private theorem step_grouped (p : CVLab.Point) (all : ∀ d ∈ ds, Grouped owner group d) :
    ∀ d ∈ step p ds, Grouped owner group d := by
  intro d h
  rcases List.mem_cons.mp h with rfl | remaining
  · exact ⟨owner p,gathered p all⟩
  · exact all d (List.mem_filter.mp remaining).1

private theorem step_source (p : CVLab.Point) {d : Diagram n} (hd : d ∈ step p ds)
    {q : CVLab.Point} (hq : q ∈ d.tree.scope) : ∃ a ∈ ds, q ∈ a.tree.scope := by
  rcases List.mem_cons.mp hd with rfl | remaining
  · obtain ⟨a,hit,mem⟩ := (mem_fold ..).mp hq
    exact ⟨a,(List.mem_filter.mp hit).1,mem⟩
  · exact ⟨d,(List.mem_filter.mp remaining).1,hq⟩

private theorem grouped_peak (small : ∀ a, (group a).length ≤ k)
    (all : ∀ d ∈ ds, Grouped owner group d)
    (cover : ∀ d ∈ ds, ∀ p ∈ d.tree.scope, p ∈ done ∨ p ∈ order) :
    (plan done ds order).peak ≤ k := by
  induction order generalizing ds done with
  | nil =>
    have empty : active done (fold ds) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p h
      obtain ⟨used,fresh⟩ := (mem_active ..).mp h
      obtain ⟨d,mem,hp⟩ := (mem_fold ..).mp used
      exact fresh ((cover d mem p hp).resolve_right (by simp))
    change (active done (fold ds)).length ≤ k
    rw [empty]
    exact Nat.zero_le _
  | cons p rest ih =>
    change max (active done (gather p ds)).length (plan (p::done) (step p ds) rest).peak ≤ k
    refine Nat.max_le.mpr ⟨?_,ih (step_grouped p all) ?_⟩
    · let d := gather p ds
      have nd : (active done d).Nodup := (d.tree.scope_nodup d.distinct).filter _
      exact Nat.le_trans (nodup_length_of_subset _ _ nd
        (fun q h => (gathered p all q ((mem_active ..).mp h).1).2)) (small (owner p))
    · intro d mem q used
      obtain ⟨a,listed,had⟩ := step_source p mem used
      rcases cover a listed q had with old | new
      · exact .inl (List.mem_cons_of_mem _ old)
      · exact (List.mem_cons.mp new).imp_left (fun eq => List.mem_cons.mpr (.inl eq))

/-- Any covering order works. Duplicate eliminations, unused points and
    arbitrary permutations of clauses are permitted. -/
theorem islands_peak (cs : List (Clause n)) (order : List CVLab.Point)
    (owner : CVLab.Point → Nat) (group : Nat → List CVLab.Point)
    (small : ∀ a, (group a).length ≤ k)
    (locality : ∀ c ∈ cs, ∃ a, ∀ p ∈ sites c, owner p = a ∧ p ∈ group a)
    (cover : ∀ c ∈ cs, sites c ⊆ order) :
    (plan [] (cs.map atom) order).peak ≤ k := by
  apply grouped_peak (owner := owner) small
  · intro d h
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp h
    exact locality c mem
  · intro d h
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp h
    exact fun _ used => .inr (cover c mem used)

private theorem clause_scope (d : Diagram n) {c : Clause n} (mem : c ∈ d.clauses) :
    sites c ⊆ d.tree.scope := by
  induction d with
  | empty => contradiction
  | atom t =>
    obtain rfl := List.mem_singleton.mp mem
    exact fun _ h => h
  | join l r left right =>
    intro p h
    apply (SeparatorTree.mem_join_scope ..).mpr
    exact (List.mem_append.mp mem).imp (fun m => left m h) (fun m => right m h)

private theorem row_triple (ids : List (Fin n)) {c : Clause (3*n)} (mem : c ∈ (rows ids).clauses) :
    ∃ i : Fin n, c = triple i := by
  induction ids with
  | nil => contradiction
  | cons i rest ih =>
    rcases List.mem_cons.mp mem with hit | later
    · exact ⟨i,hit⟩
    · exact ih later

private def block (n a : Nat) : List CVLab.Point :=
  if h : a < n then sites (triple (n := n) ⟨a,h⟩) else []

private theorem block_small (n a : Nat) : (block n a).length ≤ 3 := by
  unfold block
  split
  · simp [triple_size]
  · decide

/-- Whole copies share all 3n coordinates at the original root. Bucket
    elimination never needs more than three, for every covering order. -/
theorem family_peak (n : Nat) (order : List CVLab.Point)
    (cover : (family n).whole.tree.scope ⊆ order) :
    (family n).whole.tree.width [] = 3*n ∧
      (plan [] ((family n).whole.clauses.map atom) order).peak ≤ 3 := by
  refine ⟨(whole_width_nil _).trans (family_scope n),?_⟩
  apply islands_peak _ _ (fun p => p.1.toNat / 3) (block n) (block_small n)
  · intro c mem
    have old : c ∈ (family n).clauses := (List.mem_append.mp mem).elim id id
    obtain ⟨i,rfl⟩ := row_triple (List.finRange n) old
    refine ⟨i.val,fun p h => ⟨?_,?_⟩⟩
    · rcases (mem_sites _ _).mp h with rfl | rfl | rfl <;>
        simp only [triple,addr,Int.toNat_ofNat] <;> omega
    · rw [block,dif_pos i.isLt]
      exact h
  · exact fun _ mem _ h => cover (clause_scope _ mem h)

/-- Until its first touched address a component remains in the list,
    so its entire scope contributes to some bucket, or to the final fold. -/
private theorem untouched_le {d : Diagram n} (mem : d ∈ ds)
    (fresh : ∀ p ∈ d.tree.scope, p ∉ done) (order : List CVLab.Point) :
    d.tree.scope.length ≤ (plan done ds order).peak := by
  induction order generalizing done ds with
  | nil =>
    change d.tree.scope.length ≤ (active done (fold ds)).length
    apply nodup_length_of_subset _ _ (d.tree.scope_nodup d.distinct)
    exact fun p h => (mem_active ..).mpr ⟨(mem_fold ..).mpr ⟨d,mem,h⟩,fresh p h⟩
  | cons p restOrder ih =>
    change d.tree.scope.length ≤ max (active done (gather p ds)).length
      (plan (p::done) (step p ds) restOrder).peak
    by_cases used : p ∈ d.tree.scope
    · have hit : d ∈ ds.filter (touches p) :=
        List.mem_filter.mpr ⟨mem,List.contains_iff_mem.mpr used⟩
      apply Nat.le_trans _ (Nat.le_max_left ..)
      apply nodup_length_of_subset _ _ (d.tree.scope_nodup d.distinct)
      exact fun q h => (mem_active ..).mpr ⟨(mem_fold ..).mpr ⟨d,hit,h⟩,fresh q h⟩
    · have miss : d ∈ rest p ds := List.mem_filter.mpr ⟨mem,by simp [touches,used]⟩
      apply Nat.le_trans _ (Nat.le_max_right ..)
      apply ih (List.mem_cons_of_mem _ miss)
      intro q h eq
      rcases List.mem_cons.mp eq with rfl | prior
      · exact used h
      · exact fresh q h prior

theorem sites_le_peak (cs : List (Clause n)) (order : List CVLab.Point)
    {c : Clause n} (mem : c ∈ cs) :
    (sites c).length ≤ (plan [] (cs.map atom) order).peak :=
  untouched_le (d := atom c) (ds := cs.map atom) (done := [])
    (List.mem_map.mpr ⟨c,mem,rfl⟩) (fun _ _ => by simp) order

theorem family_peak_exact (n : Nat) (order : List CVLab.Point)
    (cover : (family (n+1)).whole.tree.scope ⊆ order) :
    (plan [] ((family (n+1)).whole.clauses.map atom) order).peak = 3 := by
  have first : triple (0 : Fin (n+1)) ∈ (family (n+1)).clauses := by
    rw [family,List.finRange_succ]
    exact List.mem_cons_self
  have included : triple (0 : Fin (n+1)) ∈ (family (n+1)).whole.clauses :=
    List.mem_append.mpr (Or.inl first)
  exact Nat.le_antisymm (family_peak _ _ cover).2
    (by simpa only [triple_size] using sites_le_peak _ order included)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket
