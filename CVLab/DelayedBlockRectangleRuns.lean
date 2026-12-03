import CVLab.DelayedBlockRectangleProgram

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

open CausalColumnSeam.ExteriorCut.BlankWestRuns (Piece interval listSeed listSeed_read)

private def byLeft (a b : Piece) := decide (a.lo ≤ b.lo)

private def hull (a b : Piece) : Piece :=
  ⟨a.lo,max a.hi b.hi,Int.le_trans a.nonempty (Int.le_max_left ..)⟩

/-- Scan from the right, so the already consolidated suffix has genuine gaps. -/
private def insertFirst (x : Piece) : List Piece → List Piece
  | [] => [x]
  | q::qs => if q.lo ≤ x.hi+1 then
      -- A long new interval can absorb several consecutive components.
      insertFirst (hull x q) qs
    else x::q::qs

private def clip (n : Nat) (p : Piece) : Option Piece :=
  let lo := max 0 p.lo
  let hi := min ((n : Int)-1) p.hi
  if h : lo ≤ hi then some ⟨lo,hi,h⟩ else none

private def consolidate (n : Nat) (xs : List Piece) : List Piece :=
  ((xs.filterMap (clip n)).mergeSort byLeft).foldr insertFirst []

private def Above (x : Piece) (ys : List Piece) := ∀ y ∈ ys, x.lo ≤ y.lo

private theorem insert_start (x : Piece) (ys : List Piece) {y : Piece} (hy : y ∈ insertFirst x ys) :
    y.lo = x.lo ∨ ∃ q ∈ ys, y.lo = q.lo := by
  induction ys generalizing x with
  | nil => simp [insertFirst] at hy; exact Or.inl (hy ▸ rfl)
  | cons q qs ih =>
    by_cases adjacent : q.lo ≤ x.hi+1
    · rw [insertFirst,if_pos adjacent] at hy
      rcases ih (hull x q) hy with e|⟨a,mem,e⟩
      · exact Or.inl e
      · exact Or.inr ⟨a,List.mem_cons_of_mem _ mem,e⟩
    · rw [insertFirst,if_neg adjacent] at hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact Or.inl rfl
      · exact Or.inr ⟨_,mem,rfl⟩

private theorem insert_exact (x : Piece) (ys : List Piece) (above : Above x ys) (i : Int) :
    listSeed (insertFirst x ys) i = (x.seed i || listSeed ys i) := by
  induction ys generalizing x with
  | nil => simp [insertFirst,listSeed]
  | cons q qs ih =>
    by_cases adjacent : q.lo ≤ x.hi+1
    · have order := above q List.mem_cons_self
      have union : (hull x q).seed i = (x.seed i || q.seed i) := by
        apply Bool.eq_iff_iff.mpr
        simp [hull,Piece.seed,interval]; omega
      rw [insertFirst,if_pos adjacent,ih (hull x q) (fun b mem => above b (List.mem_cons_of_mem _ mem)),union]
      simp [listSeed,Bool.or_assoc]
    · simp [insertFirst,adjacent,listSeed]

private theorem insert_separated (x : Piece) (ys : List Piece) (ordered : ys.Pairwise Piece.Before) :
    (insertFirst x ys).Pairwise Piece.Before := by
  induction ys generalizing x with
  | nil => simp [insertFirst]
  | cons q qs ih =>
    by_cases adj : q.lo ≤ x.hi+1
    · rw [insertFirst,if_pos adj]
      exact ih _ (List.pairwise_cons.mp ordered).2
    · rw [insertFirst,if_neg adj,List.pairwise_cons]
      refine ⟨?_,ordered⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact Int.lt_of_not_ge adj
      · have after := (List.pairwise_cons.mp ordered).1 y later
        have nonempty := q.nonempty
        unfold Piece.Before at after ⊢
        omega

private theorem sorted_fold (xs : List Piece) (order : xs.Pairwise (fun a b => byLeft a b = true)) :
    let out := xs.foldr insertFirst []
    out.Pairwise Piece.Before ∧ (∀ i, listSeed out i = listSeed xs i) ∧
      ∀ y ∈ out, ∃ x ∈ xs, y.lo = x.lo := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ⟨before,tail⟩ := List.pairwise_cons.mp order
    obtain ⟨separated,reads,starts⟩ := ih tail
    let rest := xs.foldr insertFirst []
    have above : Above x rest := by
      intro y mem
      obtain ⟨q,hq,eq⟩ := starts y mem
      rw [eq]; exact of_decide_eq_true (before q hq)
    refine ⟨insert_separated x rest separated,?_,?_⟩
    · intro i
      rw [List.foldr_cons,insert_exact _ _ above,reads]
      rfl
    · intro y hy
      rcases insert_start x rest hy with eq|⟨q,mem,eq⟩
      · exact ⟨x,List.mem_cons_self,eq⟩
      · obtain ⟨z,hz,h⟩ := starts q mem
        exact ⟨z,List.mem_cons_of_mem _ hz,eq.trans h⟩

private theorem clip_exact (p : Piece) (i : Fin n) :
    (∃ b, clip n p = some b ∧ b.lo ≤ (i.val : Int) ∧ (i.val : Int) ≤ b.hi) ↔
      p.lo ≤ (i.val : Int) ∧ (i.val : Int) ≤ p.hi := by
  simp only [clip]
  split <;> simp_all <;> omega

def normalize (a : Slice n) : Slice n := ⟨consolidate n a.runs⟩

theorem normalize_correct (a : Slice n) :
    (normalize a).runs.Pairwise Piece.Before ∧ ∀ i, member (normalize a) i = member a i := by
  let clipped := a.runs.filterMap (clip n)
  let xs := clipped.mergeSort byLeft
  have sorted : xs.Pairwise (fun a b => byLeft a b = true) := List.sorted_mergeSort (le := byLeft)
    (fun _ _ _ => by simp [byLeft]; omega) (fun _ _ => by simp [byLeft]; omega) _
  have h := sorted_fold xs sorted
  refine ⟨h.1,fun i => ?_⟩
  change listSeed (xs.foldr insertFirst []) i.val = listSeed a.runs i.val
  rw [h.2.1]
  apply Bool.eq_iff_iff.mpr
  simp only [listSeed_read,xs,List.mem_mergeSort,clipped,List.mem_filterMap]
  constructor
  · rintro ⟨b,⟨p,hp,eq⟩,lo,hi⟩
    exact ⟨p,hp,(clip_exact p i).mp ⟨b,eq,lo,hi⟩⟩
  · rintro ⟨p,hp,lo,hi⟩
    obtain ⟨b,eq,lo,hi⟩ := (clip_exact p i).mpr ⟨lo,hi⟩
    exact ⟨b,⟨p,hp,eq⟩,lo,hi⟩

/-- Both endpoints of each retained run belong to the finite axis. -/
theorem normalize_bounds (a : Slice n) (p : Piece) (hp : p ∈ (normalize a).runs) :
    0 ≤ p.lo ∧ p.hi < (n : Int) := by
  let xs := (a.runs.filterMap (clip n)).mergeSort byLeft
  have sorted : xs.Pairwise (fun u v => byLeft u v = true) :=
    List.sorted_mergeSort (le := byLeft) (fun _ _ _ => by simp [byLeft]; omega)
      (fun _ _ => by simp [byLeft]; omega) _
  have inside (z : Int) (lo : p.lo ≤ z) (hi : z ≤ p.hi) : 0 ≤ z ∧ z < (n : Int) := by
    have lit : listSeed (xs.foldr insertFirst []) z = true := (listSeed_read ..).mpr ⟨p,hp,lo,hi⟩
    rw [(sorted_fold xs sorted).2.1] at lit
    obtain ⟨q,hq,left,right⟩ := (listSeed_read ..).mp lit
    obtain ⟨r,_,eq⟩ := List.mem_filterMap.mp (List.mem_mergeSort.mp hq)
    simp only [clip] at eq
    split at eq
    · cases eq
      simp only at left right
      omega
    · cases eq
  exact ⟨(inside p.lo (Int.le_refl _) p.nonempty).1,(inside p.hi p.nonempty (Int.le_refl _)).2⟩

theorem normalize_projection (a : Slice l) (c : Cover l r) (v : Fin r) :
    member (normalize (project (normalize a) c)) v = member (project a c) v := by
  rw [(normalize_correct ..).2]
  apply Bool.eq_iff_iff.mpr
  simp only [member_project,(normalize_correct ..).2]

theorem normalize_render (atlas : Atlas false) (a : Slice n) (t : Nat) :
    render atlas (normalize a) t = render atlas a t := by
  have same : lanes (normalize a) = lanes a := by
    funext b
    simp only [lanes,(normalize_correct ..).2]
  unfold render
  rw [same]

def composeReduced (c : Cover l m) (d : Cover m r) : Cover l r :=
  (compose c d).map fun b => ⟨b.left,normalize b.right⟩

theorem composeReduced_read (c : Cover l m) (d : Cover m r) (u : Fin l) (v : Fin r) :
    entry (composeReduced c d) u v = entry (compose c d) u v := by
  simp [composeReduced,entry,List.any_map,Function.comp_def,(normalize_correct ..).2]

/-- Every surviving component starts at an actual clipped input endpoint. -/
theorem normalize_starts (a : Slice n) (y : Piece) (hy : y ∈ (normalize a).runs) :
    ∃ p ∈ a.runs, y.lo = max 0 p.lo := by
  let xs := (a.runs.filterMap (clip n)).mergeSort byLeft
  have sorted : xs.Pairwise (fun p q => byLeft p q = true) :=
    List.sorted_mergeSort (le := byLeft) (fun _ _ _ => by simp [byLeft]; omega) (fun _ _ => by simp [byLeft]; omega) _
  obtain ⟨q,hq,starts⟩ := (sorted_fold xs sorted).2.2 y hy
  obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp (List.mem_mergeSort.mp hq)
  refine ⟨p,hp,?_⟩
  simp only [clip] at eq
  split at eq
  · cases eq; exact starts
  · cases eq

theorem distinct_starts (a : Slice n) : ((normalize a).runs.map Piece.lo).Nodup := by
  apply List.pairwise_map.mpr
  exact (normalize_correct a).1.imp (fun {x y} gap => by
    have bound := x.nonempty
    unfold Piece.Before at gap
    omega)

/-- Count distinct possible starts without enumerating any axis positions. -/
theorem endpoint_budget (a : Slice n) (keys : List Int)
    (complete : ∀ p ∈ a.runs, max 0 p.lo ∈ keys) : (normalize a).runs.length ≤ keys.length := by
  let starts := (normalize a).runs.map Piece.lo
  have sub (k : Int) (h : k ∈ starts) : k ∈ keys := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    obtain ⟨p,hp,eq⟩ := normalize_starts a y hy
    rw [eq]; exact complete p hp
  simpa [starts] using nodup_length_of_subset starts keys (distinct_starts a) sub

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover
