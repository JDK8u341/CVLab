import CVLab.CellQueryPlan
import CVLab.NamedTreeCounts

namespace CVLab.FirstLiveSearch

open CellQueryPlan

/-- Scan a finite ordered address range with the promise of a live site.
    The last address is returned without reading it. -/
def scan (site : Nat → Point) (start : Nat) : Nat → Plan (Option Point)
  | 0 => .done none
  | 1 => .done (some (site start))
  | k+2 => .ask (site start) fun on =>
    if on then .done (some (site start)) else scan site (start+1) (k+1)

theorem scan_depth (site : Nat → Point) (start count : Nat) :
    depth (scan site start count) = count-1 := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    cases count with
    | zero => rfl
    | succ k => simp [scan,depth,ih]

theorem scan_exact (site : Nat → Point) (f : Config) (start count i : Nat)
    (lo : start ≤ i) (hi : i < start+count)
    (before : ∀ j, start ≤ j → j < i → f (site j) = false)
    (live : f (site i) = true) :
    run f (scan site start count) = some (site i) := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    cases count with
    | zero =>
      have same : start = i := by omega
      simp only [scan,run,same]
    | succ k =>
      by_cases same : start = i
      · simp [scan,run,same,live]
      · simpa only [scan,run,before start (Nat.le_refl _) (by omega),Bool.false_eq_true,if_false] using
          ih (start+1) (by omega) (by omega) (fun j low lt => before j (by omega) lt)

def rectSite (corner : Point) (width index : Nat) : Point :=
  add corner ((index%width : Nat),(index/width : Nat))

theorem rectSite_rank (corner : Point) (col : Fin w) (row : Fin h) :
    rectSite corner w (NamedTreeCounts.rankPair row col).val = rectPoint corner col row := by
  have e := NamedTreeCounts.unrankPair_rankPair row col
  exact congrArg (fun pair : Fin h × Fin w => rectPoint corner pair.2 pair.1) e

theorem rectSite_increasing (corner : Point) (w i j : Nat) (lt : i < j) (pos : 0 < w) :
    (rectSite corner w i).2 < (rectSite corner w j).2 ∨
      ((rectSite corner w i).2 = (rectSite corner w j).2 ∧
        (rectSite corner w i).1 < (rectSite corner w j).1) := by
  have q : i/w ≤ j/w := (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans (Nat.div_mul_le_self ..) (Nat.le_of_lt lt))
  by_cases h : i/w = j/w
  · have small : i%w < j%w := by
      have a := Nat.div_add_mod i w
      have b := Nat.div_add_mod j w
      rw [h] at a
      omega
    right
    dsimp [rectSite,add]
    omega
  · left
    dsimp [rectSite,add]
    omega

def rectanglePlan (corner : Point) (w h : Nat) :=
  scan (rectSite corner w) 0 (h*w)

theorem rectanglePlan_depth (corner : Point) (w h : Nat) :
    depth (rectanglePlan corner w h) = h*w-1 :=
  scan_depth ..

/-- Direct entry point for a promised first live site in a rectangle.
    Only the current index and the rectangle parameters are needed between queries. -/
def rectangle (corner : Point) (w h : Nat) (f : Config) : Option Point :=
  run f (rectanglePlan corner w h)

theorem rectangle_exact (corner : Point) (w h : Nat) (f : Config) (p : Point)
    (inside : inRect corner w h p) (live : f p = true)
    (dark : ∀ q, q.2 < p.2 ∨ (q.2 = p.2 ∧ q.1 < p.1) → f q = false) :
    rectangle corner w h f = some p := by
  obtain ⟨col,row,rfl⟩ := represented_in_rect inside
  let i := NamedTreeCounts.rankPair row col
  have here : rectSite corner w i.val = rectPoint corner col row := rectSite_rank corner col row
  unfold rectangle rectanglePlan
  rw [← here]
  apply scan_exact _ _ _ _ i.val (Nat.zero_le _) (by simp) _ (here ▸ live)
  intro j _ earlier
  apply dark
  rw [← here]
  exact rectSite_increasing corner w j i.val earlier (Nat.zero_lt_of_lt col.isLt)

end CVLab.FirstLiveSearch
