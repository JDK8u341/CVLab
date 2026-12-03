import CVLab.DelayedBlockRectangleRuns

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

open CausalColumnSeam.ExteriorCut.BlankWestRuns (Piece interval listSeed listSeed_read)

private def leftLE (a b : Piece) : Bool := decide (a.lo ≤ b.lo)

private def spanTo (p q : Piece) : Piece :=
  ⟨p.lo,max p.hi q.hi,Int.le_trans p.nonempty (Int.le_max_left ..)⟩

/-- The most recent component sits at the head of the accumulator. Across
    a gap start a new component, otherwise extend just this head. -/
private def offer (out : List Piece) (q : Piece) : List Piece :=
  match out with
  | [] => [q]
  | p::ps => if q.lo ≤ p.hi+1 then spanTo p q :: ps else q :: p :: ps

/-- Consume the lesser head directly into the output accumulator. The final
    suffix can use the same accumulator without any further merge decisions. -/
private def sweep (out : List Piece) : List Piece → List Piece → List Piece
  | [],ys => ys.foldl offer out
  | x::xs,[] => (x::xs).foldl offer out
  | x::xs,y::ys =>
    if leftLE x y then sweep (offer out x) xs (y::ys)
    else sweep (offer out y) (x::xs) ys
termination_by xs ys => xs.length + ys.length

def unionRuns (a b : Slice n) : Slice n :=
  ⟨(sweep [] a.runs b.runs).reverse⟩

private theorem sweep_fold (out xs ys : List Piece) :
    sweep out xs ys = (xs.merge ys leftLE).foldl offer out := by
  cases xs with
  | nil => simp [sweep]
  | cons x xs => cases ys with
    | nil => simp [sweep]
    | cons y ys =>
      by_cases h : leftLE x y
      · simp only [sweep,if_pos h,List.cons_merge_cons_pos _ _ _ h,List.foldl_cons]
        exact sweep_fold _ xs (y::ys)
      · simp only [sweep,if_neg h,List.cons_merge_cons_neg _ _ _ h,List.foldl_cons]
        exact sweep_fold _ (x::xs) ys
termination_by xs.length + ys.length

private def Older (before after : List Piece) :=
  ∀ x ∈ before, ∀ y ∈ after, x.lo ≤ y.lo

private def Desc (xs : List Piece) := xs.Pairwise (fun x y => y.Before x)

private theorem offer_desc (acc : List Piece) (good : Desc acc) (q : Piece) :
    Desc (offer acc q) := by
  cases acc with
  | nil => simp [offer,Desc]
  | cons p ps =>
    obtain ⟨seam,tail⟩ := List.pairwise_cons.mp good
    by_cases adj : q.lo ≤ p.hi+1
    · rw [offer,if_pos adj]
      exact List.pairwise_cons.mpr ⟨seam,tail⟩
    · simp only [offer,if_neg adj,Desc,List.pairwise_cons]
      refine ⟨?_,seam,tail⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact Int.lt_of_not_ge adj
      · have before := seam y mem
        have bound := p.nonempty
        unfold Piece.Before at before ⊢
        omega

private theorem offer_read (out : List Piece) (q : Piece)
    (order : ∀ p ∈ out, p.lo ≤ q.lo) (i : Int) :
    listSeed (offer out q) i = (listSeed out i || q.seed i) := by
  cases out with
  | nil => simp [offer,listSeed]
  | cons p ps =>
    have older := order p List.mem_cons_self
    by_cases adj : q.lo ≤ p.hi+1
    · have cover : (spanTo p q).seed i = (p.seed i || q.seed i) := by
        apply Bool.eq_iff_iff.mpr
        simp [Piece.seed,spanTo,interval]; omega
      simp [offer,adj,listSeed,cover,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
    · simp [offer,adj,listSeed,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

private theorem offer_older (out xs : List Piece) (q : Piece)
    (old : Older out (q::xs)) (next : ∀ r ∈ xs, q.lo ≤ r.lo) :
    Older (offer out q) xs := by
  intro s mem r hr
  have yes : ∀ t ∈ out, t.lo ≤ r.lo := fun t h => old t h r (List.mem_cons_of_mem _ hr)
  cases out with
  | nil => obtain rfl := List.mem_singleton.mp mem; exact next r hr
  | cons p ps =>
    by_cases adj : q.lo ≤ p.hi+1 <;> simp only [offer,adj,if_true,if_false,List.mem_cons] at mem
    · rcases mem with rfl|h
      · exact yes p List.mem_cons_self
      · exact yes s (List.mem_cons_of_mem _ h)
    · rcases mem with rfl|rfl|h
      · exact next r hr
      · exact yes _ List.mem_cons_self
      · exact yes s (List.mem_cons_of_mem _ h)

private theorem fold_correct (xs out : List Piece) (good : Desc out)
    (sorted : xs.Pairwise (fun a b => a.lo ≤ b.lo)) (old : Older out xs) :
    Desc (xs.foldl offer out) ∧ ∀ i, listSeed (xs.foldl offer out) i = (listSeed out i || listSeed xs i) := by
  induction xs generalizing out with
  | nil => exact ⟨good,fun _ => by simp [listSeed]⟩
  | cons q xs ih =>
    obtain ⟨next,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨g,sem⟩ := ih _ (offer_desc out good q) tail (offer_older out xs q old next)
    refine ⟨g,fun i => ?_⟩
    rw [List.foldl_cons,sem,offer_read _ _ (fun p hp => old p hp q List.mem_cons_self)]
    simp [listSeed,Bool.or_assoc]

private theorem union_spec (a b : Slice n) (ha : a.runs.Pairwise Piece.Before) (hb : b.runs.Pairwise Piece.Before) :
    (unionRuns a b).runs.Pairwise Piece.Before ∧ ∀ i, member (unionRuns a b) i = (member a i || member b i) := by
  have ordered (ps : List Piece) (h : ps.Pairwise Piece.Before) : ps.Pairwise (fun x y => leftLE x y = true) :=
    h.imp fun {x y} e => by have b := x.nonempty; simp [leftLE]; unfold Piece.Before at e; omega
  have sorted := List.sorted_merge (le := leftLE) (fun _ _ _ => by simp [leftLE]; omega)
    (fun _ _ => by simp [leftLE]; omega) a.runs b.runs (ordered _ ha) (ordered _ hb)
  obtain ⟨g,sem⟩ := fold_correct (a.runs.merge b.runs leftLE) [] List.Pairwise.nil
    (sorted.imp (fun h => of_decide_eq_true h)) (by simp [Older])
  refine ⟨?_,fun i => ?_⟩
  · simpa only [unionRuns,sweep_fold,List.pairwise_reverse] using g
  · have mergeRead : listSeed (a.runs.merge b.runs leftLE) i.val = (member a i || member b i) := by
      apply Bool.eq_iff_iff.mpr
      simp only [listSeed,member,List.any_eq_true,List.mem_merge,or_and_right,exists_or,Bool.or_eq_true]
    simpa only [unionRuns,member,sweep_fold,List.any_reverse,listSeed,List.any_nil,Bool.false_or,mergeRead] using
      (sem i.val).trans (by simpa [listSeed] using mergeRead)

theorem unionRuns_separated (a b : Slice n) (ha : a.runs.Pairwise Piece.Before) (hb : b.runs.Pairwise Piece.Before) :
    (unionRuns a b).runs.Pairwise Piece.Before := (union_spec a b ha hb).1

theorem unionRuns_member (a b : Slice n) (ha : a.runs.Pairwise Piece.Before) (hb : b.runs.Pairwise Piece.Before) (i : Fin n) :
    member (unionRuns a b) i = (member a i || member b i) := (union_spec a b ha hb).2 i

private theorem offer_all (valid : Piece → Prop) (xs : List Piece) (q : Piece)
    (acc : ∀ p ∈ xs, valid p) (yes : valid q)
    (join : ∀ p, valid p → valid q → valid (spanTo p q)) :
    ∀ r ∈ offer xs q, valid r := by
  cases xs with
  | nil => simpa [offer] using yes
  | cons p ps =>
    by_cases adj : q.lo ≤ p.hi+1 <;> simp only [offer,adj,if_true,if_false,List.mem_cons]
    · rintro r (rfl|mem)
      · exact join p (acc p List.mem_cons_self) yes
      · exact acc r (List.mem_cons_of_mem _ mem)
    · rintro r (rfl|rfl|mem)
      · exact yes
      · exact acc _ List.mem_cons_self
      · exact acc r (List.mem_cons_of_mem _ mem)

private theorem sweep_all (valid : Piece → Prop) (a b : Slice n)
    (ha : ∀ p ∈ a.runs, valid p) (hb : ∀ p ∈ b.runs, valid p)
    (join : ∀ p q, valid p → valid q → valid (spanTo p q)) :
    ∀ p ∈ (unionRuns a b).runs, valid p := by
  have fold (xs acc : List Piece) (h : ∀ x ∈ xs, valid x) (old : ∀ x ∈ acc, valid x) :
      ∀ x ∈ xs.foldl offer acc, valid x := by
    induction xs generalizing acc with
    | nil => exact old
    | cons q qs ih =>
      exact ih _ (fun p hp => h p (List.mem_cons_of_mem _ hp))
        (offer_all valid acc q old (h q List.mem_cons_self) (fun p => join p q))
  intro p hp
  rw [unionRuns,List.mem_reverse,sweep_fold] at hp
  exact fold _ [] (fun q h => (List.mem_merge.mp h).elim (ha q) (hb q)) (by simp) p hp

theorem unionRuns_clipped (a b : Slice n)
    (ha : ∀ p ∈ a.runs, 0 ≤ p.lo ∧ p.hi < (n : Int)) (hb : ∀ p ∈ b.runs, 0 ≤ p.lo ∧ p.hi < (n : Int)) :
    ∀ p ∈ (unionRuns a b).runs, 0 ≤ p.lo ∧ p.hi < (n : Int) :=
  sweep_all _ a b ha hb (fun _ _ hp hq => ⟨hp.1,by dsimp [spanTo]; omega⟩)

theorem unionRuns_starts (a b : Slice n) (p : Piece) (hp : p ∈ (unionRuns a b).runs) :
    ∃ q ∈ a.runs ++ b.runs, p.lo = q.lo := by
  let valid (s : Piece) := ∃ q ∈ a.runs ++ b.runs, s.lo = q.lo
  exact sweep_all valid a b (fun q h => ⟨q,List.mem_append_left _ h,rfl⟩)
    (fun q h => ⟨q,List.mem_append_right _ h,rfl⟩) (fun _ _ hx _ => hx) p hp

private theorem offer_length (acc : List Piece) (q : Piece) :
    (offer acc q).length ≤ acc.length+1 := by
  cases acc with
  | nil => exact Nat.le_refl _
  | cons p ps => by_cases adj : q.lo ≤ p.hi+1 <;> simp [offer,adj]

theorem unionRuns_length_le (a b : Slice n) :
    (unionRuns a b).runs.length ≤ a.runs.length + b.runs.length := by
  have fold (xs acc : List Piece) : (xs.foldl offer acc).length ≤ xs.length+acc.length := by
    induction xs generalizing acc with
    | nil => simp
    | cons q qs ih =>
      have len := offer_length acc q
      have bound := ih (offer acc q)
      simp only [List.foldl_cons,List.length_cons]
      omega
  simpa only [unionRuns,List.length_reverse,sweep_fold,List.length_merge,List.length_nil,Nat.add_zero] using
    (fold (a.runs.merge b.runs leftLE) [])

private def chooseHeads : List Piece → List Piece → Nat
  | [],_ | _,[] => 0
  | x::xs,y::ys =>
    (if leftLE x y then chooseHeads xs (y::ys) else chooseHeads (x::xs) ys) + 1
termination_by xs ys => xs.length + ys.length

private theorem chooseHeads_le (xs ys : List Piece) : chooseHeads xs ys ≤ xs.length + ys.length := by
  cases xs with
  | nil => simp [chooseHeads]
  | cons x xs => cases ys with
    | nil => simp [chooseHeads]
    | cons y ys =>
      have left := chooseHeads_le xs (y::ys)
      have right := chooseHeads_le (x::xs) ys
      simp only [List.length_cons] at left right ⊢
      rw [chooseHeads]; split <;> omega
termination_by xs.length + ys.length

/-- Count head comparisons, charge two endpoint comparisons per offered run
    (one gap check and at most one max), and charge one visit per output
    component in the final reversal. This cost query is not run by unionRuns. -/
def unionRunWork (a b : Slice n) :=
  chooseHeads a.runs b.runs + 2*(a.runs.length+b.runs.length) + (unionRuns a b).runs.length

theorem unionRunWork_le (a b : Slice n) : unionRunWork a b ≤ 4*(a.runs.length+b.runs.length) := by
  unfold unionRunWork
  have select := chooseHeads_le a.runs b.runs
  have output := unionRuns_length_le a b
  omega

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover
