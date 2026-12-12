import CVLab.FrontSixthExactEliminate
import CVLab.FrontSixthExactSparse
import CVLab.FrontSixthExactArrange

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket

variable {n h : Nat} {done order : List CVLab.Point} {ds : List (Diagram n)}
  {rank : CVLab.Point → Nat}

/-- A strictly increasing order cannot contain more than one address
    per rank in a half-open interval. No gaps need to be enumerated. -/
private theorem interval_length (lo hi : Nat)
    (sorted : order.Pairwise (fun p q => rank p < rank q))
    (inside : ∀ q ∈ order, lo ≤ rank q ∧ rank q < hi) :
    order.length ≤ hi - lo := by
  induction order generalizing lo with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have first := inside p List.mem_cons_self
    have rest := ih (rank p + 1) tail (fun q mem =>
      ⟨head q mem,(inside q (List.mem_cons_of_mem p mem)).2⟩)
    rw [List.length_cons]
    omega

/-- Active scopes have rank diameter at most h. Finished variables
    may still occur in the internal clauses of a diagram. -/
def RankBand (rank : CVLab.Point → Nat) (h : Nat) (done : List CVLab.Point)
    (ds : List (Diagram n)) : Prop :=
  ∀ d ∈ ds, ∀ x ∈ active done d, ∀ y ∈ active done d, rank x ≤ rank y + h

private theorem gathered {p q : CVLab.Point} (mem : q ∈ active done (gather p ds)) :
    ∃ d ∈ ds, p ∈ d.tree.scope ∧ q ∈ active done d := by
  obtain ⟨here,fresh⟩ := (mem_active ..).mp mem
  obtain ⟨d,hit,read⟩ := (mem_fold ..).mp here
  obtain ⟨used,touch⟩ := List.mem_filter.mp hit
  exact ⟨d,used,List.contains_iff_mem.mp touch,(mem_active ..).mpr ⟨read,fresh⟩⟩

private theorem before_step {d : Diagram n} {p q : CVLab.Point}
    (mem : q ∈ active (p::done) d) : q ∈ active done d ∧ q ≠ p := by
  simpa only [mem_active,List.mem_cons,not_or,ne_eq,and_assoc,and_left_comm,and_comm] using mem

private theorem step_cover {p : CVLab.Point}
    (cover : ∀ d ∈ ds, active done d ⊆ p::order) :
    ∀ d ∈ step p ds, active (p::done) d ⊆ order := by
  intro d hd q hq
  obtain ⟨mem,ne⟩ := before_step hq
  apply Or.resolve_left _ ne
  apply List.mem_cons.mp
  rcases List.mem_cons.mp hd with rfl|rest
  · obtain ⟨e,he,_,read⟩ := gathered mem
    exact cover e he read
  · exact cover d (List.mem_filter.mp rest).1 mem

/-- Assemble only factors mentioning the next variable. Every retained
    address has rank at least that pivot's rank. The original band of
    the component touching the pivot supplies the upper endpoint. -/
private theorem gather_interval {p : CVLab.Point}
    (sorted : (p::order).Pairwise (fun x y => rank x < rank y))
    (fresh : p ∉ done) (cover : ∀ d ∈ ds, active done d ⊆ p::order)
    (band : RankBand rank h done ds) (q : CVLab.Point) (mem : q ∈ active done (gather p ds)) :
    q ∈ p::order ∧ rank p ≤ rank q ∧ rank q ≤ rank p + h := by
  obtain ⟨d,hd,touch,read⟩ := gathered mem
  have used := cover d hd read
  refine ⟨used,?_,band d hd q read p ((mem_active ..).mpr ⟨touch,fresh⟩)⟩
  rcases List.mem_cons.mp used with rfl|tail
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_cons.mp sorted).1 _ tail)

private theorem charge_fixed (done fixed : List CVLab.Point) (d : Diagram n) :
    (active done d).length ≤ (active (done ++ fixed) d).length + fixed.length := by
  rw [← List.length_append]
  apply nodup_length_of_subset _ _ ((d.tree.scope_nodup d.distinct).filter _)
  intro p mem
  obtain ⟨here,notDone⟩ := (mem_active ..).mp mem
  by_cases pinned : p ∈ fixed
  · exact List.mem_append.mpr (.inr pinned)
  · exact List.mem_append.mpr (.inl ((mem_active ..).mpr
      ⟨here,fun h => (List.mem_append.mp h).elim notDone pinned⟩))

/-- Only unpinned addresses need a rank bound. The retained interface
    costs at most one extra bit for each of its distinct addresses. -/
theorem plan_rank_band_fixed (fixed : List CVLab.Point)
    (sorted : order.Pairwise (fun x y => rank x < rank y))
    (fresh : ∀ p ∈ order, p ∉ done ++ fixed)
    (cover : ∀ d ∈ ds, active (done ++ fixed) d ⊆ order)
    (band : RankBand rank h (done ++ fixed) ds) :
    (plan done ds order).peak ≤ h + 1 + fixed.length := by
  induction order generalizing done ds with
  | nil =>
    apply Nat.le_trans (charge_fixed done fixed (fold ds))
    apply Nat.add_le_add_right
    have empty : active (done ++ fixed) (fold ds) ⊆ [] := by
      intro q hq
      obtain ⟨here,late⟩ := (mem_active ..).mp hq
      obtain ⟨d,mem,used⟩ := (mem_fold ..).mp here
      exact cover d mem ((mem_active ..).mpr ⟨used,late⟩)
    have zero := nodup_length_of_subset _ _ ((tree (fold ds)).scope_nodup (fold ds).distinct |>.filter _)
      (fun _ a => empty a)
    exact Nat.le_trans zero (Nat.zero_le _)
  | cons p ps ih =>
    have interval := gather_interval sorted (fresh p List.mem_cons_self) cover band
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    change max (active done (gather p ds)).length (plan (p::done) (step p ds) ps).peak ≤ _
    apply Nat.max_le.mpr
    constructor
    · let test := fun q => decide (rank q ≤ rank p + h)
      apply Nat.le_trans (charge_fixed done fixed (gather p ds))
      apply Nat.add_le_add_right
      have count : (active (done ++ fixed) (gather p ds)).length ≤ ((p::ps).filter test).length := by
        apply nodup_length_of_subset _ _ (((gather p ds).tree.scope_nodup (gather p ds).distinct).filter _)
        intro q mem
        obtain ⟨here,_,upper⟩ := interval q mem
        exact List.mem_filter.mpr ⟨here,decide_eq_true upper⟩
      have cap := interval_length (rank p) (rank p + h + 1) (sorted.filter test) (by
        intro q mem
        obtain ⟨here,ok⟩ := List.mem_filter.mp mem
        refine ⟨?_,Nat.lt_succ_of_le (of_decide_eq_true ok)⟩
        rcases List.mem_cons.mp here with rfl|m
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (head q m))
      omega
    · apply ih tail _ (step_cover cover)
      · change RankBand rank h (p::(done ++ fixed)) (step p ds)
        intro d hd x hx y hy
        have mx := (before_step hx).1
        have my := (before_step hy).1
        rcases List.mem_cons.mp hd with rfl|other
        · have a := (interval x mx).2.2
          have b := (interval y my).2.1
          omega
        · exact band d (List.mem_filter.mp other).1 x mx y my
      · intro q mem old
        change q ∈ p::(done ++ fixed) at old
        rcases List.mem_cons.mp old with rfl|old
        · exact Nat.lt_irrefl _ (head _ mem)
        · exact fresh q (List.mem_cons_of_mem p mem) old

/-- No restriction on the number of components or on overlaps between
    them is needed. The bound applies to arbitrary strictly ordered ranks. -/
theorem plan_rank_band (sorted : order.Pairwise (fun x y => rank x < rank y))
    (fresh : ∀ p ∈ order, p ∉ done) (cover : ∀ d ∈ ds, active done d ⊆ order)
    (band : RankBand rank h done ds) : (plan done ds order).peak ≤ h + 1 := by
  simpa using plan_rank_band_fixed (done := done) (ds := ds) (h := h) [] sorted
    (by simpa using fresh) (by simpa using cover) (by simpa using band)

/-- Sort the actual names only. The ambient number of possible labels
    does not control the length of the schedule. -/
def sortedNames (cs : List (Clause n)) : List (Fin n) :=
  (names cs).mergeSort (fun i j => decide (i.val ≤ j.val))

theorem sortedNames_perm (cs : List (Clause n)) : (sortedNames cs).Perm (names cs) :=
  List.mergeSort_perm ..

theorem sortedNames_length (cs : List (Clause n)) :
    (sortedNames cs).length ≤ 3 * cs.length :=
  (sortedNames_perm cs).length_eq ▸ names_size cs

theorem sortedNames_strict (cs : List (Clause n)) :
    (sortedNames cs).Pairwise (fun i j => i.val < j.val) := by
  have weak : (sortedNames cs).Pairwise (fun i j => decide (i.val ≤ j.val) = true) :=
    List.sorted_mergeSort (le := fun i j : Fin n => decide (i.val ≤ j.val))
      (fun _ _ _ => by simp; omega) (fun _ _ => by simp; omega) _
  have unique := (sortedNames_perm cs).nodup_iff.mpr (names_distinct cs)
  apply (weak.and unique).imp
  intro i j pair
  have le := of_decide_eq_true pair.1
  have ne : i.val ≠ j.val := fun eq => pair.2 (Fin.ext eq)
  omega

/-- All three operand positions are retained, including repetitions.
    The quantified inequality in both orders expresses diameter ≤ h. -/
def Banded (h : Nat) (cs : List (Clause n)) : Prop :=
  ∀ c ∈ cs, ∀ i ∈ [c.i,c.j,c.k], ∀ j ∈ [c.i,c.j,c.k], i.val ≤ j.val + h

private theorem atom_address (c : Clause n) (p : CVLab.Point)
    (mem : p ∈ active [] (.atom c)) : ∃ i ∈ [c.i,c.j,c.k], addr i = p := by
  rcases (mem_sites c p).mp ((mem_active ..).mp mem).1 with h | h | h
  · exact ⟨c.i,by simp,h.symm⟩
  · exact ⟨c.j,by simp,h.symm⟩
  · exact ⟨c.k,by simp,h.symm⟩

theorem sortedNames_cover (cs : List (Clause n)) :
    ∀ d ∈ cs.map atom, active [] d ⊆ (sortedNames cs).map addr := by
  intro d used p mem
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  obtain ⟨i,hi,rfl⟩ := atom_address c p mem
  refine List.mem_map.mpr ⟨i,(sortedNames_perm cs).mem_iff.mpr ((mem_names ..).mpr ⟨c,hc,?_⟩),rfl⟩
  simpa [eq_comm] using hi

theorem Banded.subset {cs us : List (Clause n)} (band : Banded h cs) (sub : us ⊆ cs) :
    Banded h us := fun c hc => band c (sub hc)

theorem Banded.sparse {cs : List (Clause n)} (band : Banded h cs) :
    Banded h (sparse cs) := band.subset (sparse_subset cs)

/-- Charge a pin only once and only if its identity is used. -/
def pinnedNames (cs : List (Clause n)) (pins : List (Fin n)) :=
  (sortedNames cs).filter (fun i => pins.contains i)

theorem pinnedNames_length (cs : List (Clause n)) (pins : List (Fin n)) :
    (pinnedNames cs pins).length ≤ pins.length := by
  apply nodup_length_of_subset _ _ (((sortedNames_perm cs).nodup_iff.mpr (names_distinct cs)).filter _)
  exact fun _ mem => List.contains_iff_mem.mp (List.mem_filter.mp mem).2

private theorem active_unpinned {fixed : List CVLab.Point} {p : CVLab.Point} {d : Diagram n}
    (mem : p ∈ active fixed d) : p ∈ active [] d :=
  (mem_active ..).mpr ⟨((mem_active ..).mp mem).1,List.not_mem_nil⟩

theorem arrange_band (cs : List (Clause n)) (pins : List (Fin n)) (h : Nat) (band : Banded h cs) :
    (arrange cs pins (sortedNames cs)).peak ≤ h + 1 + (pinnedNames cs pins).length := by
  let fixed := (pinnedNames cs pins).map addr
  rw [show (pinnedNames cs pins).length = fixed.length from (List.length_map ..).symm]
  unfold arrange route
  refine plan_rank_band_fixed (rank := fun p => p.1.toNat) fixed ?_ ?_ ?_ ?_
  · apply List.pairwise_map.mpr
    simpa [addr] using (sortedNames_strict cs).filter (fun i => !pins.contains i)
  · intro p used held
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp (show addr i ∈ fixed from held)
    have same : j = i := by
      apply Fin.ext
      simpa [addr] using congrArg (fun p : CVLab.Point => p.1.toNat) eq
    subst j
    have hit := (List.mem_filter.mp hj).2
    have miss := (List.mem_filter.mp hi).2
    rw [hit] at miss
    contradiction
  · intro d hd p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (sortedNames_cover cs d hd (active_unpinned hp))
    refine List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,?_⟩,rfl⟩
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro hit
    exact ((mem_active ..).mp hp).2
      (show addr i ∈ fixed from List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,hit⟩,rfl⟩)
  · intro d hd x hx y hy
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    obtain ⟨i,hi,rfl⟩ := atom_address c x (active_unpinned hx)
    obtain ⟨j,hj,rfl⟩ := atom_address c y (active_unpinned hy)
    simpa [addr] using band c hc i hi j hj

private theorem route_none (ids : List (Fin n)) : route [] ids = ids.map addr := by
  unfold route
  congr 1
  exact List.filter_eq_self.mpr (by simp)

theorem plan_band (cs : List (Clause n)) (h : Nat) (band : Banded h cs) :
    (plan [] (cs.map atom) ((sortedNames cs).map addr)).peak ≤ h + 1 := by
  have none : pinnedNames cs [] = [] := List.filter_eq_nil_iff.mpr (by simp)
  simpa [arrange,route_none,none] using arrange_band cs [] h band

/-- Adjacent clauses share two of their three addresses. -/
def sliding (n : Nat) : List (Clause (n+2)) :=
  (List.finRange n).map fun i =>
    ⟨⟨i.val,by omega⟩,⟨i.val+1,by omega⟩,⟨i.val+2,by omega⟩⟩

theorem sliding_length (n : Nat) : (sliding n).length = n := by simp [sliding]

theorem sliding_band (n : Nat) : Banded 2 (sliding n) := by
  intro c mem i hi j hj
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> simp only <;> omega

theorem sliding_sat (n : Nat) :
    Satisfies (sliding n) (fun i => decide (i.val % 3 = 0)) := by
  intro c mem
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
  simp only [Clause.TrueAt]
  have split : k.val % 3 = 0 ∨ k.val % 3 = 1 ∨ k.val % 3 = 2 := by omega
  rcases split with e|e|e
  · rw [e,show (k.val+1)%3 = 1 by omega,show (k.val+2)%3 = 2 by omega]; decide
  · rw [e,show (k.val+1)%3 = 2 by omega,show (k.val+2)%3 = 0 by omega]; decide
  · rw [e,show (k.val+1)%3 = 0 by omega,show (k.val+2)%3 = 1 by omega]; decide

theorem sliding_names (n : Nat) (pos : 0 < n) :
    (sortedNames (sliding n)).length = n+2 := by
  rw [(sortedNames_perm _).length_eq]
  apply Nat.le_antisymm (names_bound _)
  suffices (List.finRange (n+2)).length ≤ (names (sliding n)).length by
    rwa [List.length_finRange] at this
  apply nodup_length_of_subset _ _ (finRange_distinct _)
  intro i _
  let t : Fin n := ⟨min i.val (n-1),by omega⟩
  have mem : t ∈ List.finRange n := List.mem_ofFn.mpr ⟨t,rfl⟩
  apply (mem_names ..).mpr
  unfold sliding
  refine ⟨_,List.mem_map_of_mem mem,?_⟩
  have bound : t.val = i.val ∨ t.val + 1 = i.val ∨ t.val + 2 = i.val := by
    simp only [t]
    omega
  exact bound.imp Fin.ext (Or.imp Fin.ext Fin.ext)

/-- Linear bounds on table slots and candidate scans in this overlapping
    family. They do not account for the cost of building the schedule,
    comparing labels, or assembling the config functions. -/
theorem sliding_budget (n : Nat) (pos : 0 < n) :
    let cs := sliding n
    let s := arrange cs [] (sortedNames cs)
    let d := s.diagram
    let budget := d.tree.witnessTableBudget (d.port [])
    s.peak ≤ 3 ∧ d.tree.nodeCount = 4*n + 5 ∧
      budget.rows ≤ 8 * (4*n + 5) ∧ budget.attempts ≤ 8 * (4*n + 5) := by
  let cs := sliding n
  let s := arrange cs [] (sortedNames cs)
  have peak : s.peak ≤ 3 := by
    unfold s arrange
    rw [route_none]
    exact plan_band _ 2 (sliding_band n)
  have nodes : s.diagram.tree.nodeCount = 4*n + 5 := by
    unfold s
    rw [arrange_nodes,route_none,List.length_map,sliding_length,sliding_names n pos]
    omega
  obtain ⟨rows,attempts⟩ := arrange_work cs [] (sortedNames cs)
  have cap : s.diagram.tree.nodeCount * 2 ^ max 3 s.peak = 8 * (4*n + 5) := by
    rw [Nat.max_eq_left peak,nodes,Nat.mul_comm]
  exact ⟨peak,nodes,Nat.le_trans rows (Nat.le_of_eq cap),Nat.le_trans attempts (Nat.le_of_eq cap)⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket
