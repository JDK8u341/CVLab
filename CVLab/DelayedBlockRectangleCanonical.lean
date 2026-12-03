import CVLab.DelayedBlockRectangleRuns

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

open CausalColumnSeam.ExteriorCut.BlankWestRuns (Piece listSeed listSeed_read)

private theorem head_min {x : Piece} {xs : List Piece} (order : (x::xs).Pairwise Piece.Before)
    {z : Int} (hit : listSeed (x::xs) z = true) : x.lo ≤ z := by
  obtain ⟨p,mem,lo,_⟩ := (listSeed_read ..).mp hit
  rcases List.mem_cons.mp mem with rfl|later
  · exact lo
  · have gap := (List.pairwise_cons.mp order).1 p later
    have ne := x.nonempty
    unfold Piece.Before at gap
    omega

private theorem absent_after_head {x : Piece} {xs : List Piece} (order : (x::xs).Pairwise Piece.Before) :
    listSeed (x::xs) (x.hi+1) = false := by
  apply Bool.eq_false_iff.mpr
  intro lit
  obtain ⟨p,mem,lo,hi⟩ := (listSeed_read ..).mp lit
  rcases List.mem_cons.mp mem with rfl|later
  · omega
  · exact Int.not_le_of_gt ((List.pairwise_cons.mp order).1 p later) lo

private theorem tail_hit {x : Piece} {xs : List Piece} {z : Int}
    (order : (x::xs).Pairwise Piece.Before) (lit : listSeed xs z = true) : x.hi < z := by
  obtain ⟨p,mem,lo,_⟩ := (listSeed_read ..).mp lit
  have gap := (List.pairwise_cons.mp order).1 p mem
  unfold Piece.Before at gap
  omega

private theorem separated_ext (xs ys : List Piece) (hx : xs.Pairwise Piece.Before)
    (hy : ys.Pairwise Piece.Before) (same : ∀ z, listSeed xs z = listSeed ys z) : xs = ys := by
  have head_read (p : Piece) (rest : List Piece) : listSeed (p::rest) p.lo = true :=
    (listSeed_read ..).mpr ⟨p,List.mem_cons_self,Int.le_refl _,p.nonempty⟩
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have bad := (same y.lo).trans (head_read y ys); contradiction
  | cons x xs ih =>
    cases ys with
    | nil => have bad := (same x.lo).symm.trans (head_read x xs); contradiction
    | cons y ys =>
      have left : x.lo = y.lo := Int.le_antisymm (head_min hx ((same y.lo).trans (head_read y ys)))
        (head_min hy ((same x.lo).symm.trans (head_read x xs)))
      have bound (a b : Piece) (rest other : List Piece) (order : (a::rest).Pairwise Piece.Before)
          (eq : ∀ z, listSeed (a::rest) z = listSeed (b::other) z) (lo : a.lo = b.lo) : b.hi ≤ a.hi := by
        apply Int.le_of_not_gt
        intro longer
        have has : listSeed (b::other) (a.hi+1) = true :=
          (listSeed_read ..).mpr ⟨b,List.mem_cons_self,by have := a.nonempty; omega,by omega⟩
        have bad := (absent_after_head order).symm.trans ((eq _).trans has)
        contradiction
      have right := Int.le_antisymm (bound y x ys xs hy (fun z => (same z).symm) left.symm)
        (bound x y xs ys hx same left)
      have e : x = y := by cases x; cases y; simp_all only [Piece.mk.injEq]
      subst y
      apply congrArg (List.cons x)
      apply ih _ (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2
      intro z
      apply Bool.eq_iff_iff.mpr
      have move (a b : List Piece) (order : (x::a).Pairwise Piece.Before)
          (eq : listSeed (x::a) z = listSeed (x::b) z) (lit : listSeed a z = true) :
          listSeed b z = true := by
        have lt := tail_hit order lit
        have source : listSeed (x::a) z = true := by simp [listSeed] at lit ⊢; simp [lit]
        obtain ⟨p,mem,lo,hi⟩ := (listSeed_read ..).mp (eq.symm.trans source)
        rcases List.mem_cons.mp mem with rfl|later
        · omega
        · exact (listSeed_read ..).mpr ⟨p,later,lo,hi⟩
      exact ⟨move xs ys hx (same z),move ys xs hy (same z).symm⟩

/-- A sorted list of separated, nonempty intervals inside the axis is unique
    for its decoded set, including on the empty axis. -/
theorem canonical_ext (a b : Slice n) (ha : a.runs.Pairwise Piece.Before) (hb : b.runs.Pairwise Piece.Before)
    (ba : ∀ p ∈ a.runs, 0 ≤ p.lo ∧ p.hi < (n : Int))
    (bb : ∀ p ∈ b.runs, 0 ≤ p.lo ∧ p.hi < (n : Int))
    (same : ∀ i, member a i = member b i) : a = b := by
  have all (z : Int) : listSeed a.runs z = listSeed b.runs z := by
    by_cases inside : 0 ≤ z ∧ z < (n : Int)
    · let i : Fin n := ⟨z.toNat,by omega⟩
      have eq : (i.val : Int) = z := by dsimp [i]; omega
      rw [← eq]
      exact same i
    · have dark (xs : List Piece) (bounds : ∀ p ∈ xs, 0 ≤ p.lo ∧ p.hi < (n : Int)) :
          listSeed xs z = false := by
        apply Bool.eq_false_iff.mpr
        intro lit
        obtain ⟨p,hp,left,right⟩ := (listSeed_read ..).mp lit
        have ok := bounds p hp
        omega
      rw [dark _ ba,dark _ bb]
  cases a; cases b
  exact congrArg Slice.mk (separated_ext _ _ ha hb all)

theorem normalize_eq_iff (a b : Slice n) :
    normalize a = normalize b ↔ ∀ i, member a i = member b i := by
  constructor
  · intro eq i
    rw [← (normalize_correct a).2,eq,(normalize_correct b).2]
  · intro same
    exact canonical_ext _ _ (normalize_correct a).1 (normalize_correct b).1 (normalize_bounds a)
      (normalize_bounds b) (fun i => by rw [(normalize_correct a).2,(normalize_correct b).2,same])

theorem normalize_idempotent (a : Slice n) : normalize (normalize a) = normalize a :=
  (normalize_eq_iff ..).mpr (normalize_correct a).2

/-- Normalization is precisely the identity on bounded, separated decompositions. -/
theorem normalize_fixed_iff (a : Slice n) :
    normalize a = a ↔ a.runs.Pairwise Piece.Before ∧ ∀ p ∈ a.runs, 0 ≤ p.lo ∧ p.hi < (n : Int) := by
  constructor
  · intro eq
    exact eq ▸ And.intro (normalize_correct a).1 (normalize_bounds a)
  · rintro ⟨separated,bounds⟩
    exact canonical_ext _ _ (normalize_correct a).1 separated (normalize_bounds a) bounds (normalize_correct a).2

/-- No equivalent list of inclusive intervals can use fewer terms, even if
    that list is unsorted, overlapping or extends beyond the finite axis. -/
theorem minimum_run_count (a : Slice n) (k : Nat) :
    (∃ b : Slice n, b.runs.length ≤ k ∧ ∀ i, member b i = member a i) ↔ (normalize a).runs.length ≤ k := by
  constructor
  · rintro ⟨b,limit,same⟩
    have eq := (normalize_eq_iff b a).mpr same
    have size := endpoint_budget b (b.runs.map fun p => max 0 p.lo)
      (fun p h => List.mem_map.mpr ⟨p,h,rfl⟩)
    rw [eq,List.length_map] at size
    exact Nat.le_trans size limit
  · intro fits
    exact ⟨normalize a,fits,(normalize_correct a).2⟩

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover
