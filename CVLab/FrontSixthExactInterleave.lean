import CVLab.FrontSixthExactBand

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket

variable {n k : Nat} {xs : List CVLab.Point} {l r : Diagram n}

/-- All shared addresses appear in the left child's boundary,
    independently of the boundary requested at the root. -/
theorem common_width (nd : xs.Nodup) (left : xs ⊆ l.tree.scope) (right : xs ⊆ r.tree.scope)
    (b : List CVLab.Point) : xs.length ≤ (join l r).tree.width b := by
  let port := SeparatorTree.childBoundary b l.tree.scope r.tree.scope
  have lower : xs.length ≤ port.length := nodup_length_of_subset _ _ nd (fun _ h =>
    SeparatorTree.mem_childBoundary.mpr ⟨left h,.inr (right h)⟩)
  exact Nat.le_trans (Nat.le_trans lower (l.tree.boundary_le_width port))
    (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))

private theorem retained {d : Diagram n} {keep : List (Clause n)} (all : d.clauses ⊆ keep) :
    d.tree.scope ⊆ (d.select keep).tree.scope := by
  intro p h
  obtain ⟨i,hi,eq⟩ := (scope_names ..).mp h
  obtain ⟨c,hc,hit⟩ := (mem_names ..).mp hi
  exact (scope_names ..).mpr ⟨i,(mem_names ..).mpr
    ⟨c,(mem_select ..).mpr ⟨hc,all hc⟩,hit⟩,eq⟩

/-- Selection can contract empty branches and remove repeated rows.
    Disjoint clause sets keep the shared variables on both sides. -/
theorem common_select_width (nd : xs.Nodup) (left : xs ⊆ l.tree.scope)
    (right : xs ⊆ r.tree.scope) (disjoint : ∀ c ∈ r.clauses, c ∉ l.clauses)
    (keep : List (Clause n)) (all : (join l r).clauses ⊆ keep) (b : List CVLab.Point) :
    xs.length ≤ ((join l r).select keep).tree.width b := by
  let tail := keep.filter (fun c => decide (c ∉ l.clauses))
  have first : xs ⊆ (l.select keep).tree.scope :=
    fun _ h => retained (fun _ hc => all (List.mem_append.mpr (.inl hc))) (left h)
  have second : xs ⊆ (r.select tail).tree.scope := by
    have sub : r.clauses ⊆ tail := fun {_} hc =>
      List.mem_filter.mpr ⟨all (List.mem_append.mpr (.inr hc)),decide_eq_true (disjoint _ hc)⟩
    exact fun _ h => retained sub (right h)
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x rest =>
    have ll := first List.mem_cons_self
    have rr := second List.mem_cons_self
    have both : (l.select keep).merge (r.select tail) = join (l.select keep) (r.select tail) := by
      generalize l.select keep = a at ll ⊢
      generalize r.select tail = c at rr ⊢
      cases a <;> cases c <;> first | rfl | contradiction
    change (x::rest).length ≤ ((l.select keep).merge (r.select tail)).tree.width b
    rw [both]
    exact common_width nd first second b

private def evenStart (c : Clause n) := decide (c.i.val % 2 = 0)

private def side (cs : List (Clause n)) (test : Clause n → Bool) :=
  fold ((cs.filter test).map atom)

private theorem side_clauses (cs : List (Clause n)) (test : Clause n → Bool) :
    (side cs test).clauses = cs.filter test := by
  have eq (ys : List (Clause n)) : (fold (ys.map atom)).clauses = ys := by
    induction ys with
    | nil => rfl
    | cons c rest ih => rw [List.map_cons,fold,clauses,ih]; rfl
  exact eq _

/-- Put the even starts on one side of the root and the odd starts
    on the other, preserving order within each side. -/
def interleave (n : Nat) : Diagram (n+2) :=
  join (side (sliding n) evenStart) (side (sliding n) (fun c => !evenStart c))

theorem interleave_perm (n : Nat) : (interleave n).clauses.Perm (sliding n) := by
  rw [interleave,clauses,side_clauses,side_clauses]
  exact List.filter_append_perm ..

theorem interleave_requests (n : Nat) :
    ((interleave n).clauses.map Clause.request).Perm ((sliding n).map Clause.request) :=
  (interleave_perm n).map _

private def interior (n : Nat) : List CVLab.Point :=
  (List.range n).map (fun i => (((i+1 : Nat) : Int),0))

private theorem interior_distinct (n : Nat) : (interior n).Nodup := by
  apply List.Pairwise.map _ _ List.nodup_range
  intro a b ne eq
  apply ne
  have h := congrArg Prod.fst eq
  simp at h
  omega

private theorem window {i t : Nat} (start : i < n) (lo : i ≤ t) (hi : t ≤ i+2) :
    ∃ c ∈ sliding n, c.i.val = i ∧ ((t : Int),0) ∈ sites c := by
  unfold sliding
  refine ⟨_,List.mem_map.mpr ⟨⟨i,start⟩,mem_finRange _,rfl⟩,rfl,?_⟩
  simp [mem_sites,addr]
  omega

private theorem on_side {cs : List (Clause n)} {test : Clause n → Bool}
    {p : CVLab.Point} {c : Clause n} (mem : c ∈ cs) (used : p ∈ sites c) (hit : test c) :
    p ∈ (side cs test).tree.scope :=
  (mem_fold ..).mpr ⟨atom c,List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,hit⟩),used⟩

/-- Each interior point is covered by two consecutive starts. At the
    last point those starts are k-1 and k. -/
private theorem both_sides (large : 1 ≤ k) (p : CVLab.Point) (mem : p ∈ interior (k+1)) :
    p ∈ (side (sliding (k+1)) evenStart).tree.scope ∧
    p ∈ (side (sliding (k+1)) (fun c => !evenStart c)).tree.scope := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  have bound := List.mem_range.mp hi
  let a := min i (k-1)
  obtain ⟨x,hx,ix,ux⟩ := window (n := k+1) (i := a) (t := i+1)
    (by omega) (by omega) (by omega)
  obtain ⟨y,hy,iy,uy⟩ := window (n := k+1) (i := a+1) (t := i+1)
    (by omega) (by omega) (by omega)
  by_cases even : a % 2 = 0
  · refine ⟨on_side hx ux ?_,on_side hy uy ?_⟩ <;> simp [evenStart] <;> omega
  · refine ⟨on_side hy uy ?_,on_side hx ux ?_⟩ <;> simp [evenStart] <;> omega

theorem interleave_width (large : 1 ≤ k) :
    k+1 ≤ (interleave (k+1)).tree.width [] := by
  have h := common_width (interior_distinct (k+1))
    (fun {_} m => (both_sides large _ m).1) (fun {_} m => (both_sides large _ m).2) []
  simpa only [interior,List.length_map,List.length_range,interleave] using h

theorem interleave_select_width (large : 1 ≤ k) (keep : List (Clause (k+1+2)))
    (all : (interleave (k+1)).clauses ⊆ keep) :
    k+1 ≤ ((interleave (k+1)).select keep).tree.width [] := by
  have h := common_select_width (interior_distinct (k+1))
    (fun {_} m => (both_sides large _ m).1) (fun {_} m => (both_sides large _ m).2)
    (by
      intro c right left
      rw [side_clauses] at left right
      have bad := (List.mem_filter.mp right).2
      simp [(List.mem_filter.mp left).2] at bad) keep all []
  simpa only [interior,List.length_map,List.length_range,interleave] using h

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket
