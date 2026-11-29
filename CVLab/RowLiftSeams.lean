import CVLab.RowLift
import CVLab.FeedbackLifting

namespace CVLab

def joinRowStates {a b : Nat} (left : RowState a) (right : RowState b) : RowState (a + b) :=
  fun cell => if before : cell.val < a then left ⟨cell.val, before⟩
    else right ⟨cell.val - a, by have := cell.isLt; omega⟩

theorem joinRowStates_left {a b : Nat} (left : RowState a) (right : RowState b) (i : Fin a) :
    joinRowStates left right ⟨i.val, by have := i.isLt; omega⟩ = left i := by
  simp only [joinRowStates, dif_pos i.isLt, Fin.eta]

theorem joinRowStates_right {a b : Nat} (left : RowState a) (right : RowState b) (i : Fin b) :
    joinRowStates left right ⟨i.val + a, by have := i.isLt; omega⟩ = right i := by
  simp only [joinRowStates, dif_neg (show ¬ i.val + a < a by omega), Nat.add_sub_cancel, Fin.eta]

theorem intervalProduct_join {a b : Nat} (window : OddInterval) (left : RowState a) (right : RowState b) :
    intervalProduct window (joinRowStates left right) = (intervalProduct window left && intervalFactor a window right) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, intervalProduct_true, intervalProduct_true, intervalFactor_true]
  constructor
  · intro live
    constructor
    · intro i low high
      rw [← joinRowStates_left left right i]
      exact live ⟨i.val, by have := i.isLt; omega⟩ low high
    · intro i low high
      rw [← joinRowStates_right left right i]
      exact live ⟨i.val + a, by have := i.isLt; omega⟩ low high
  · rintro ⟨first, second⟩ i low high
    by_cases before : i.val < a
    · rw [joinRowStates, dif_pos before]
      exact first ⟨i.val, before⟩ low high
    · rw [joinRowStates, dif_neg before]
      have offset : i.val - a + a = i.val := by omega
      exact second ⟨i.val - a, by have := i.isLt; omega⟩ (offset ▸ low) (offset ▸ high)

def seamIntervals (a b : Nat) : List OddInterval :=
  (rowIntervals (a + b)).filter fun window => decide (window.start < a ∧ a ≤ window.last)

def shiftInterval (offset : Nat) (window : OddInterval) : OddInterval :=
  ⟨window.start + offset, window.radius⟩

private theorem shiftInterval_injective (offset : Nat) {a b : OddInterval}
    (same : shiftInterval offset a = shiftInterval offset b) : a = b := by
  cases a
  cases b
  simp [shiftInterval] at same ⊢
  exact same

private theorem mem_left_or_right (a b : Nat) (window : OddInterval) :
    window ∈ rowIntervals a ++ (rowIntervals b).map (shiftInterval a) ↔
      window.last < a + b ∧ (window.last < a ∨ a ≤ window.start) := by
  rw [List.mem_append, rowIntervals_mem, List.mem_map]
  constructor
  · rintro (left | ⟨old, present, rfl⟩)
    · exact ⟨by omega, Or.inl left⟩
    · have bound := (rowIntervals_mem b old).mp present
      simp only [shiftInterval, OddInterval.last] at *
      exact ⟨by omega, Or.inr (by omega)⟩
  · rintro ⟨valid, left | right⟩
    · exact Or.inl left
    · let old : OddInterval := ⟨window.start - a, window.radius⟩
      have bound : old.last < b := by simp only [old, OddInterval.last] at *; omega
      have image : shiftInterval a old = window := by
        have starts : window.start - a + a = window.start := by omega
        cases window
        simp [shiftInterval, old, starts]
      exact Or.inr ⟨old, (rowIntervals_mem b old).mpr bound, image⟩

private theorem left_or_right_nodup (a b : Nat) :
    (rowIntervals a ++ (rowIntervals b).map (shiftInterval a)).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨rowIntervals_nodup a, List.pairwise_map.mpr ((rowIntervals_nodup b).imp
    fun different same => different (shiftInterval_injective a same)), ?_⟩
  intro left leftMem right rightMem same
  have bound := (rowIntervals_mem a left).mp leftMem
  obtain ⟨old, _, rfl⟩ := List.mem_map.mp rightMem
  rw [same] at bound
  simp only [shiftInterval, OddInterval.last] at bound
  omega

private theorem noncross_length (a b : Nat) :
    ((rowIntervals (a + b)).filter fun window => !decide (window.start < a ∧ a ≤ window.last)).length =
      (rowIntervals a).length + (rowIntervals b).length := by
  let together := (rowIntervals (a + b)).filter fun window => !decide (window.start < a ∧ a ≤ window.last)
  let separate := rowIntervals a ++ (rowIntervals b).map (shiftInterval a)
  have mem (window : OddInterval) : window ∈ together ↔ window ∈ separate := by
    rw [mem_left_or_right]
    simp only [together, List.mem_filter, rowIntervals_mem, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have shorter := nodup_length_of_subset together separate ((rowIntervals_nodup (a + b)).filter _)
    (fun window member => (mem window).mp member)
  have longer := nodup_length_of_subset separate together (left_or_right_nodup a b)
    (fun window member => (mem window).mpr member)
  have lengths := Nat.le_antisymm shorter longer
  simpa only [together, separate, List.length_append, List.length_map] using lengths

private theorem rowIntervals_length_addTwo (w : Nat) :
    (rowIntervals (w + 2)).length = w + 2 + (rowIntervals w).length := by
  simp only [rowIntervals, List.length_append, List.length_map, List.length_range]

private theorem rowIntervals_length_succ (w : Nat) :
    (rowIntervals (w + 1)).length = (rowIntervals w).length + w / 2 + 1 := by
  induction w using rowIntervals.induct with
  | case1 => decide
  | case2 => decide
  | case3 width ih =>
    rw [show width + 2 + 1 = width + 1 + 2 by omega, rowIntervals_length_addTwo, rowIntervals_length_addTwo, ih]
    omega

theorem rowIntervals_join_length (a b : Nat) :
    (rowIntervals (a + b)).length = (rowIntervals a).length + (rowIntervals b).length + a * b / 2 := by
  induction a using rowIntervals.induct with
  | case1 => simp [rowIntervals]
  | case2 => rw [Nat.one_add, ← Nat.add_one, rowIntervals_length_succ]; simp [rowIntervals]; omega
  | case3 a ih =>
    have expand : a.succ.succ * b = a * b + 2 * b := Nat.add_mul a 2 b
    rw [show a + 2 + b = a + b + 2 by omega, rowIntervals_length_addTwo, rowIntervals_length_addTwo, ih, expand]
    omega

/-- Exactly this many independent interval coordinates cross a single seam. -/
theorem seamIntervals_length (a b : Nat) : (seamIntervals a b).length = a * b / 2 := by
  let crosses := fun window : OddInterval => decide (window.start < a ∧ a ≤ window.last)
  have counts := List.length_eq_countP_add_countP crosses (l := rowIntervals (a + b))
  simp only [List.countP_eq_length_filter, decide_not, Bool.decide_coe, crosses] at counts
  rw [noncross_length, rowIntervals_join_length] at counts
  unfold seamIntervals
  omega

abbrev SeamLiftState (a b : Nat) := {window : OddInterval // window ∈ seamIntervals a b} → Bool

def encodeSeamLift {a b : Nat} (left : RowState a) (right : RowState b) : SeamLiftState a b :=
  fun window => intervalProduct window.val left && intervalFactor a window.val right

def mergeRowLift {a b : Nat} (left : RowLiftState a) (right : RowLiftState b) (seam : SeamLiftState a b) :
    RowLiftState (a + b) := fun window =>
  if before : window.val.last < a then
    left ⟨window.val, (rowIntervals_mem _ _).mpr before⟩
  else if after : a ≤ window.val.start then
    right ⟨⟨window.val.start - a, window.val.radius⟩, (rowIntervals_mem _ _).mpr (by
      have bound := (rowIntervals_mem _ _).mp window.property
      simp only [OddInterval.last] at bound ⊢
      omega)⟩
  else
    seam ⟨window.val, List.mem_filter.mpr ⟨window.property, decide_eq_true (by omega)⟩⟩

theorem encodeRowLift_join {a b : Nat} (left : RowState a) (right : RowState b) :
    encodeRowLift (a + b) (joinRowStates left right) =
      mergeRowLift (encodeRowLift a left) (encodeRowLift b right) (encodeSeamLift left right) := by
  funext window
  simp only [encodeRowLift]
  rw [intervalProduct_join]
  by_cases before : window.val.last < a
  · have emptyRight : intervalFactor a window.val right = true := by
      apply (intervalFactor_true _ _ _).mpr
      intro cell _ upper
      omega
    simp only [mergeRowLift, dif_pos before, encodeRowLift, emptyRight, Bool.and_true]
  · by_cases after : a ≤ window.val.start
    · have emptyLeft : intervalProduct window.val left = true := by
        apply (intervalProduct_true _ _).mpr
        intro cell lower _
        have := cell.isLt
        omega
      have shift : intervalFactor a window.val right =
          intervalProduct ⟨window.val.start - a, window.val.radius⟩ right := by
        apply Bool.eq_iff_iff.mpr
        simp only [intervalFactor_true, intervalProduct_true, OddInterval.last]
        constructor <;> intro all cell lower upper
        · exact all cell (by omega) (by omega)
        · exact all cell (by omega) (by omega)
      simp only [mergeRowLift, dif_neg before, dif_pos after, encodeRowLift, emptyLeft, Bool.true_and, shift]
    · simp only [mergeRowLift, dif_neg before, dif_neg after, encodeSeamLift]

theorem seamCounts_assoc (a b c : Nat) :
    (seamIntervals a b).length + (seamIntervals (a + b) c).length =
      (seamIntervals b c).length + (seamIntervals a (b + c)).length := by
  have left := rowIntervals_join_length (a + b) c
  have right := rowIntervals_join_length a (b + c)
  rw [Nat.add_assoc, rowIntervals_join_length a b] at left
  rw [rowIntervals_join_length b c] at right
  simp only [seamIntervals_length]
  omega

private theorem joinRowStates_surjective {a b : Nat} (state : RowState (a + b)) :
    ∃ left : RowState a, ∃ right : RowState b, joinRowStates left right = state := by
  refine ⟨fun i => state ⟨i.val, by have := i.isLt; omega⟩,
    fun i => state ⟨i.val + a, by have := i.isLt; omega⟩, ?_⟩
  funext cell
  by_cases before : cell.val < a
  · rw [joinRowStates, dif_pos before]
  · rw [joinRowStates, dif_neg before]
    exact congrArg state (Fin.ext (by change cell.val - a + a = cell.val; omega))

private theorem seam_factor_vanishes {a b : Nat} (window : OddInterval) (present : window ∈ seamIntervals a b) :
    intervalProduct (width := a) window (fun _ => false) = false ∧
      intervalFactor (width := b) a window (fun _ => false) = false := by
  have parts := List.mem_filter.mp present
  have last := (rowIntervals_mem _ _).mp parts.1
  obtain ⟨first, crosses⟩ := of_decide_eq_true parts.2
  have ordered : window.start ≤ window.last := by simp [OddInterval.last]
  constructor
  · apply Bool.eq_false_iff.mpr
    intro live
    exact Bool.noConfusion ((intervalProduct_true _ _).mp live ⟨window.start, first⟩ (Nat.le_refl _) ordered)
  · apply Bool.eq_false_iff.mpr
    intro live
    let i : Fin b := ⟨window.last - a, by omega⟩
    have index : i.val + a = window.last := by dsimp [i]; omega
    exact Bool.noConfusion ((intervalFactor_true _ _ _).mp live i
      (by rw [index]; exact ordered) (by rw [index]; exact Nat.le_refl _))

/-- A nonzero linear combination of seam coordinates remains nonlocal modulo
    all left-only and right-only observations, regardless of their internal encoding. -/
theorem seamBasis_independent_mod_local (a b : Nat) (flags : List Bool)
    (lengths : flags.length = (seamIntervals a b).length) (nonzero : true ∈ flags) :
    ¬ SeparateObservation (fun state : RowState a × RowState b =>
      intervalCombination (joinRowStates state.1 state.2) (seamIntervals a b) flags) := by
  rintro ⟨leftObs, rightObs, represents⟩
  obtain ⟨state, live⟩ :=
    rowIntervalSubbasis_independent (a + b) _ flags List.filter_sublist lengths nonzero
  obtain ⟨left, right, rfl⟩ := joinRowStates_surjective state
  let emptyL : RowState a := fun _ => false
  let emptyR : RowState b := fun _ => false
  have leftZero (r : RowState b) :
      intervalCombination (joinRowStates emptyL r) (seamIntervals a b) flags = false := by
    apply intervalCombination_zero
    intro window member
    rw [intervalProduct_join, (seam_factor_vanishes window member).1, Bool.false_and]
  have rightZero (l : RowState a) :
      intervalCombination (joinRowStates l emptyR) (seamIntervals a b) flags = false := by
    apply intervalCombination_zero
    intro window member
    rw [intervalProduct_join, (seam_factor_vanishes window member).2, Bool.and_false]
  have corners := separate_observations_four_corners leftObs rightObs emptyL left emptyR right
  rw [← represents emptyL emptyR, ← represents emptyL right, ← represents left emptyR, ← represents left right] at corners
  dsimp only [Prod.fst, Prod.snd] at corners
  change intervalCombination (joinRowStates left right) (seamIntervals a b) flags = true at live
  rw [leftZero emptyR, leftZero right, rightZero left, live] at corners
  contradiction

end CVLab
