import CVLab.MovingBandExtinction

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

def QuietRow (band : MovingBand width) (row : Int) : Prop :=
  ∀ column : Nat, band.read column row = false

def PermanentlyQuiet (rule : Rule) (band : MovingBand width) (row : Int) : Prop :=
  ∀ time, (band.run rule time).QuietRow row

private theorem outside_read (band : MovingBand width) (x : Nat) (y : Int) (outside : width < x) :
    band.read x y = false :=
  dif_neg (by omega)

private theorem no_birth_from_triple (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : Bool) (dark : a = false ∨ b = false ∨ c = false) :
    rule false (tripleCount a b c) = false := by
  rcases supported with rfl|rfl <;> cases a <;> cases b <;> cases c <;>
    simp_all <;> rfl

private theorem advance_quiet (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (x : Nat) (y : Int)
    (left : band.read x (y-1) = false ∨ band.read x y = false ∨ band.read x (y+1) = false)
    (right : ∀ column, x < column → column ≤ x+2 →
      ∀ row, y-1 ≤ row → row ≤ y+1 → band.read column row = false) :
    (band.advance rule).read x y = false := by
  by_cases fits : x < width+1
  · rw [read,dif_pos fits]
    change rule (band.read (x+1) y)
      (verticalCount (band.read x) y + sideCount (band.read (x+1)) y +
        verticalCount (band.read (x+2)) y) = false
    simp only [verticalCount,sideCount,right (x+1) (by omega) (by omega) y (by omega) (by omega),
      right (x+1) (by omega) (by omega) (y-1) (by omega) (by omega),
      right (x+1) (by omega) (by omega) (y+1) (by omega) (by omega),
      right (x+2) (by omega) (by omega) (y-1) (by omega) (by omega),
      right (x+2) (by omega) (by omega) y (by omega) (by omega),
      right (x+2) (by omega) (by omega) (y+1) (by omega) (by omega),Nat.add_zero]
    exact no_birth_from_triple rule supported _ _ _ left
  · exact outside_read _ _ _ (by omega)

/-- Under a quiet center row, darkness widens by erosion. Each column to
    the west delays this widening by at most two generations. -/
theorem quiet_rows_of_prefix (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (horizon : Nat) (row : Int)
    (quiet : ∀ t, t ≤ horizon → (band.run rule t).QuietRow row)
    (time : Nat) (timeFits : time ≤ horizon) (x radius : Nat)
    (waited : 2*(width-x)+radius ≤ time) (y : Int)
    (low : row-(radius : Int) ≤ y) (high : y ≤ row+(radius : Int)) :
    (band.run rule time).read x y = false := by
  induction time generalizing x radius y with
  | zero =>
    have r : radius = 0 := by omega
    have same : y = row := by subst radius; omega
    simpa only [same] using quiet 0 timeFits x
  | succ time prior =>
    cases radius with
    | zero =>
      have same : y = row := by omega
      simpa only [same] using quiet (time+1) timeFits x
    | succ radius =>
      rw [run]
      have columnFits : 2*(width-x)+radius ≤ time := by omega
      have sameColumn (z : Int) (a : row-(radius : Int) ≤ z) (b : z ≤ row+(radius : Int)) :
          (band.run rule time).read x z = false :=
        prior (by omega) x radius columnFits z a b
      apply advance_quiet rule supported
      · by_cases below : y < row-(radius : Int)
        · exact .inr (.inr (sameColumn (y+1) (by omega) (by omega)))
        · by_cases above : row+(radius : Int) < y
          · exact .inl (sameColumn (y-1) (by omega) (by omega))
          · exact .inr (.inl (sameColumn y (by omega) (by omega)))
      · intro column after near z a b
        by_cases beyond : width < column
        · exact outside_read _ _ _ beyond
        · exact prior (by omega) column (radius+2) (by omega) z (by omega) (by omega)

/-- The index of the last layer that must be checked for a permanent quiet row. -/
def separatorHorizon (width : Nat) : Nat := 2*width-1

theorem quiet_forever_iff_prefix (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (row : Int) :
    band.PermanentlyQuiet rule row ↔
      ∀ t, t ≤ separatorHorizon width → (band.run rule t).QuietRow row := by
  constructor
  · intro forever t _
    exact forever t
  · intro early time
    induction time using Nat.strongRecOn with
    | ind time prior =>
      by_cases checked : time ≤ separatorHorizon width
      · exact early time checked
      · match time with
        | 0 => omega
        | t+1 =>
          intro x
          rw [run]
          apply advance_quiet rule supported
          · exact .inr (.inl (prior t (by omega) x))
          · intro column after near y low high
            by_cases beyond : width < column
            · exact outside_read _ _ _ beyond
            · apply quiet_rows_of_prefix rule supported band t row
                (fun k le => prior k (by omega)) t (Nat.le_refl _) column 1
              · unfold separatorHorizon at checked
                omega
              · exact low
              · exact high

/-- Reuse the existing shrinking trace over just the backward row interval. -/
def checkSeparator (rule : Rule) (band : MovingBand width) (row : Int) : Bool :=
  let horizon := separatorHorizon width
  let history := trace rule 1 horizon (sample band (1+2*horizon) (row-(horizon : Int)))
  (List.finRange (horizon+1)).all fun t =>
    (List.finRange (width+1)).all fun x => !(layer history t)[0][x.val]

theorem checkSeparator_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (row : Int) :
    band.checkSeparator rule row = true ↔ band.PermanentlyQuiet rule row := by
  rw [quiet_forever_iff_prefix rule supported]
  let horizon := separatorHorizon width
  let history := trace rule 1 horizon (sample band (1+2*horizon) (row-(horizon : Int)))
  have reads (t : Fin (horizon+1)) (x : Fin (width+1)) :
      (layer history t)[0][x.val] = (band.run rule t.val).read x.val row := by
    dsimp only [history]
    rw [layer_trace_sample,Int.sub_add_cancel]
    simp [sample,read,x.isLt]
  unfold checkSeparator
  change ((List.finRange (horizon+1)).all _) = true ↔ _
  simp only [List.all_eq_true,mem_finRange,true_implies,Bool.not_eq_true']
  constructor
  · intro passed time within x
    by_cases inside : x < width+1
    · let t : Fin (horizon+1) := ⟨time,by change time ≤ horizon at within; omega⟩
      let col : Fin (width+1) := ⟨x,inside⟩
      exact (reads t col).symm.trans (passed t col)
    · exact outside_read _ _ _ (by omega)
  · intro passed t x
    rw [reads]
    exact passed t.val (by have := t.isLt; change t.val ≤ horizon; omega) x.val

def stitch (row : Int) (below above : MovingBand width) : MovingBand width :=
  fun y x => if y ≤ row then below y x else above y x

private theorem advance_read_congr (rule : Rule) (a b : MovingBand width) (x : Nat) (y : Int)
    (same : ∀ j, y-1 ≤ j → j ≤ y+1 → ∀ col, a.read col j = b.read col j) :
    (a.advance rule).read x y = (b.advance rule).read x y := by
  by_cases inside : x < width+1
  · simp only [read,dif_pos inside]
    change rule (a.read (x+1) y)
        (verticalCount (a.read x) y+sideCount (a.read (x+1)) y+verticalCount (a.read (x+2)) y) =
      rule (b.read (x+1) y)
        (verticalCount (b.read x) y+sideCount (b.read (x+1)) y+verticalCount (b.read (x+2)) y)
    simp only [verticalCount,sideCount,same (y-1) (by omega) (by omega),same y (by omega) (by omega),
      same (y+1) (by omega) (by omega)]
  · simp only [read,dif_neg inside]

theorem separator_restrict (rule : Rule) (a b : MovingBand width) (row : Int) (lower : Bool)
    (qa : a.PermanentlyQuiet rule row) (qb : b.PermanentlyQuiet rule row)
    (initial : ∀ y, (if lower then y ≤ row else row ≤ y) → ∀ x, a.read x y = b.read x y) :
    ∀ time y, (if lower then y ≤ row else row ≤ y) → ∀ x,
      (a.run rule time).read x y = (b.run rule time).read x y := by
  intro time
  induction time with
  | zero => exact initial
  | succ time prior =>
    intro y onSide x
    by_cases seam : y = row
    · subst y
      exact (qa (time+1) x).trans (qb (time+1) x).symm
    · rw [run,run]
      apply advance_read_congr
      intro j lo hi col
      apply prior j _ col
      cases lower <;> simp only [Bool.false_eq_true,if_false,if_true] at onSide ⊢ <;> omega

theorem checked_stitch (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (below above : MovingBand width) (row : Int)
    (lowGood : below.checkSeparator rule row = true) (highGood : above.checkSeparator rule row = true)
    (joinedGood : (stitch row below above).checkSeparator rule row = true) :
    (∀ time y, y ≤ row → ∀ x, ((stitch row below above).run rule time).read x y =
      (below.run rule time).read x y) ∧
    (∀ time y, row ≤ y → ∀ x, ((stitch row below above).run rule time).read x y =
      (above.run rule time).read x y) := by
  have lo := (checkSeparator_exact rule supported below row).mp lowGood
  have hi := (checkSeparator_exact rule supported above row).mp highGood
  have joined := (checkSeparator_exact rule supported _ row).mp joinedGood
  constructor
  · apply separator_restrict rule _ below row true joined lo
    intro y side x
    change y ≤ row at side
    by_cases inside : x < width+1
    · simp [stitch,read,inside,side]
    · simp [read,inside]
  · apply separator_restrict rule _ above row false joined hi
    intro y side x
    by_cases seam : y = row
    · subst y
      exact (joined 0 x).trans (hi 0 x).symm
    · have beyond : ¬ y ≤ row := by dsimp at side; omega
      by_cases inside : x < width+1
      · simp [stitch,read,inside,beyond]
      · simp [read,inside]

theorem stitch_exact_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (below above : MovingBand width) (row : Int)
    (lowGood : below.checkSeparator rule row = true) (highGood : above.checkSeparator rule row = true) :
    (stitch row below above).checkSeparator rule row = true ↔
    (∀ time y, y ≤ row → ∀ x, ((stitch row below above).run rule time).read x y =
      (below.run rule time).read x y) ∧
    (∀ time y, row ≤ y → ∀ x, ((stitch row below above).run rule time).read x y =
      (above.run rule time).read x y) := by
  constructor
  · exact checked_stitch rule supported below above row lowGood highGood
  · rintro ⟨same,_⟩
    apply (checkSeparator_exact rule supported _ row).mpr
    intro time x
    rw [same time row (Int.le_refl _) x]
    exact (checkSeparator_exact rule supported below row).mp lowGood time x

theorem checkSeparator_physical {width : Nat} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : Config) (column row : Int)
    (blank : ∀ p, column+(width : Int) < p.1 → grid p = false) :
    (project (width := width) grid column).checkSeparator rule row = true ↔
      ∀ (time x : Nat), evolve rule time grid (column+(time : Int)+(x : Int),row) = false := by
  have quiet : rule false 0 = false := by rcases supported with rfl|rfl <;> decide
  rw [checkSeparator_exact rule supported]
  simp only [PermanentlyQuiet,QuietRow,run_project_exact rule quiet grid column blank]

theorem separator_updates (width : Nat) :
    traceUpdates width 1 (separatorHorizon width) =
      (width+1)*(separatorHorizon width*separatorHorizon width) := by
  rw [traceUpdates_formula]
  congr 1
  cases separatorHorizon width with
  | zero => rfl
  | succ n => simp [Nat.mul_succ,Nat.add_comm]

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand
