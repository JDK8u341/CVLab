import CVLab.DelayedBlockRectangleRuns

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

open CausalColumnSeam.ExteriorCut.BlankWestRuns (Piece listSeed listSeed_read)

private def headHit (n : Nat) (x y : Piece) : Bool :=
  let lo := max 0 (max x.lo y.lo)
  decide (lo ≤ min x.hi y.hi ∧ lo < (n : Int))

private def Coincide (n : Nat) (x y : Piece) : Prop :=
  ∃ i : Fin n, x.lo ≤ (i.val : Int) ∧ (i.val : Int) ≤ x.hi ∧
    y.lo ≤ (i.val : Int) ∧ (i.val : Int) ≤ y.hi

private theorem headHit_iff (n : Nat) (x y : Piece) : headHit n x y = true ↔ Coincide n x y := by
  simp only [headHit,decide_eq_true_eq,Coincide]
  constructor
  · rintro ⟨hi,top⟩
    let lo := max 0 (max x.lo y.lo)
    exact ⟨⟨lo.toNat,by dsimp [lo]; omega⟩,by dsimp [lo]; omega⟩
  · rintro ⟨i,ends⟩
    have bound := i.isLt
    omega

private def Meet (n : Nat) (xs ys : List Piece) : Prop :=
  ∃ x ∈ xs, ∃ y ∈ ys, Coincide n x y

private theorem meet_swap (n : Nat) (xs ys : List Piece) : Meet n xs ys ↔ Meet n ys xs := by
  constructor <;> rintro ⟨x,hx,y,hy,i,xl,xr,yl,yr⟩ <;> exact ⟨y,hy,x,hx,i,yl,yr,xl,xr⟩

/-- If the heads miss, the one ending first cannot meet a later interval
    from the other stream, even if the heads intersect outside the axis. -/
private theorem discard (n : Nat) (x y : Piece) (xs ys : List Piece)
    (miss : ¬ Coincide n x y) (ends : x.hi ≤ y.hi) (right : (y::ys).Pairwise Piece.Before) :
    Meet n (x::xs) (y::ys) ↔ Meet n xs (y::ys) := by
  constructor
  · rintro ⟨a,ha,b,hb,hit⟩
    rcases List.mem_cons.mp ha with rfl|later
    · rcases List.mem_cons.mp hb with rfl|rest
      · exact (miss hit).elim
      · have gap := (List.pairwise_cons.mp right).1 b rest
        obtain ⟨i,h⟩ := hit
        unfold Piece.Before at gap
        omega
    · exact ⟨a,later,b,hb,hit⟩
  · rintro ⟨a,ha,b,hb,hit⟩
    exact ⟨a,List.mem_cons_of_mem _ ha,b,hb,hit⟩

/-- One head-pair test per call with two nonempty lists. The accumulator
    lets the production decision use Unit and the reference cost use Nat. -/
private def scanWith (n : Nat) (visit : σ → σ) (finish : Bool → σ → τ)
    (xs ys : List Piece) (acc : σ) : τ :=
  match xs,ys with
  | [],_ | _,[] => finish false acc
  | x::tail,y::rest =>
    if headHit n x y then finish true (visit acc)
    else if x.hi ≤ y.hi then scanWith n visit finish tail (y::rest) (visit acc)
    else scanWith n visit finish (x::tail) rest (visit acc)
termination_by xs.length + ys.length

def scanOverlap (a b : Slice n) : Bool :=
  scanWith n id (fun hit (_ : Unit) => hit) a.runs b.runs ()

def scanOverlapCost (a b : Slice n) : Nat :=
  scanWith n Nat.succ (fun _ cost => cost) a.runs b.runs 0

private theorem scan_spec (n : Nat) (xs ys : List Piece)
    (hx : xs.Pairwise Piece.Before) (hy : ys.Pairwise Piece.Before) :
    scanWith n id (fun hit (_ : Unit) => hit) xs ys () = true ↔ Meet n xs ys := by
  cases xs with
  | nil => simp [scanWith,Meet]
  | cons x xs =>
    cases ys with
    | nil => simp [scanWith,Meet]
    | cons y ys =>
      rw [scanWith]
      split
      · rename_i hit
        exact ⟨fun _ => ⟨x,List.mem_cons_self,y,List.mem_cons_self,(headHit_iff ..).mp hit⟩, fun _ => rfl⟩
      · rename_i no
        have miss : ¬ Coincide n x y := fun h => no ((headHit_iff ..).mpr h)
        split
        · rename_i ends
          exact (scan_spec n xs (y::ys) (List.pairwise_cons.mp hx).2 hy).trans (discard n x y xs ys miss ends hy).symm
        · rename_i ends
          have flip : ¬ Coincide n y x := fun ⟨i,yl,yr,xl,xr⟩ => miss ⟨i,xl,xr,yl,yr⟩
          exact (scan_spec n (x::xs) ys hx (List.pairwise_cons.mp hy).2).trans
            ((meet_swap ..).trans ((discard n y x ys xs flip (by omega) hx).symm.trans (meet_swap ..)))
termination_by xs.length + ys.length

theorem scanOverlap_eq (a b : Slice n) (ha : a.runs.Pairwise Piece.Before) (hb : b.runs.Pairwise Piece.Before) :
    scanOverlap a b = overlap a b := by
  apply Bool.eq_iff_iff.mpr
  rw [scanOverlap,scan_spec n _ _ ha hb,overlap_exact]
  change Meet n a.runs b.runs ↔ ∃ i : Fin n, listSeed a.runs i.val = true ∧ listSeed b.runs i.val = true
  simp only [listSeed_read,Meet,Coincide]
  exact ⟨fun ⟨x,hx,y,hy,i,xl,xr,yl,yr⟩ => ⟨i,⟨x,hx,xl,xr⟩,y,hy,yl,yr⟩,
    fun ⟨i,⟨x,hx,xl,xr⟩,y,hy,yl,yr⟩ => ⟨x,hx,y,hy,i,xl,xr,yl,yr⟩⟩

private theorem scan_cost_bound (n : Nat) (xs ys : List Piece) (acc : Nat) :
    scanWith n Nat.succ (fun _ cost => cost) xs ys acc ≤ acc + (xs.length + ys.length - 1) := by
  cases xs with
  | nil => simp [scanWith]
  | cons x xs =>
    cases ys with
    | nil => simp [scanWith]
    | cons y ys =>
      rw [scanWith]
      split
      · simp only [List.length_cons]; omega
      · split
        · have bound := scan_cost_bound n xs (y::ys) acc.succ
          simp only [List.length_cons] at bound ⊢
          omega
        · have bound := scan_cost_bound n (x::xs) ys acc.succ
          simp only [List.length_cons] at bound ⊢
          omega
termination_by xs.length + ys.length

theorem scanOverlapCost_le (a b : Slice n) : scanOverlapCost a b ≤ a.runs.length + b.runs.length - 1 := by
  simpa only [scanOverlapCost,Nat.zero_add] using scan_cost_bound n a.runs b.runs 0

private theorem scan_before (n : Nat) (xs : List Piece) (y : Piece) (acc : Nat)
    (before : ∀ x ∈ xs, x.hi < y.lo) :
    scanWith n Nat.succ (fun _ cost => cost) xs [y] acc = acc+xs.length := by
  induction xs generalizing acc with
  | nil => simp [scanWith]
  | cons x xs ih =>
    have gap := before x List.mem_cons_self
    have no : ¬ headHit n x y = true := by
      intro hit
      obtain ⟨i,h⟩ := (headHit_iff ..).mp hit
      omega
    have skip : x.hi ≤ y.hi := Int.le_trans (Int.le_of_lt gap) y.nonempty
    rw [scanWith,if_neg no,if_pos skip,ih (acc+1) (fun z hz => before z (List.mem_cons_of_mem _ hz))]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- The linear bound is attained by a singleton strictly beyond all left intervals. -/
theorem scanOverlapCost_before (a : Slice n) (y : Piece) (before : ∀ x ∈ a.runs, x.hi < y.lo) :
    scanOverlapCost a ⟨[y]⟩ = a.runs.length := by
  simpa only [scanOverlapCost,Nat.zero_add] using scan_before n a.runs y 0 before

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover
