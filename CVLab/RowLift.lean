import CVLab.InteractionExamples

namespace CVLab

abbrev RowState (width : Nat) := Fin width → Bool

/-- The one-row dynamics, with zero outside the row at every step. -/
def rowTransition (width : Nat) (state : RowState width) : RowState width :=
  fun cell => rowErode (finiteRow width state) cell.val

theorem finiteRow_inside (width : Nat) (state : RowState width) (cell : Fin width) :
    finiteRow width state cell.val = state cell := by
  have valid : 0 ≤ (cell.val : Int) ∧ (cell.val : Int) < (width : Int) := by exact ⟨by omega, by exact_mod_cast cell.isLt⟩
  have index : (⟨(cell.val : Int).toNat, (Int.toNat_lt valid.1).mpr valid.2⟩ : Fin width) = cell :=
    Fin.ext (by change (cell.val : Int).toNat = cell.val; omega)
  rw [finiteRow, dif_pos valid, index]

theorem finiteRow_transition (width : Nat) (state : RowState width) :
    finiteRow width (rowTransition width state) = rowErode (finiteRow width state) := by
  funext x
  by_cases inside : 0 ≤ x ∧ x < (width : Int)
  · have cast : (x.toNat : Int) = x := Int.toNat_of_nonneg inside.1
    rw [finiteRow, dif_pos inside]
    change rowErode (finiteRow width state) (x.toNat : Int) = _
    rw [cast]
  · have empty : finiteRow width state x = false := dif_neg inside
    simp [finiteRow, inside, rowErode, empty]

theorem rowTransition_physical (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (state : RowState width) :
    maskedEvolve rule (rectMask width 1) 1 (rowConfig (finiteRow width state)) =
      rowConfig (finiteRow width (rowTransition width state)) := by
  funext p
  obtain ⟨x, y⟩ := p
  by_cases inside : inRect (0,0) width 1 (x,y)
  · have vertical : y = 0 := by simp only [inRect, Int.zero_add, Int.natCast_one] at inside; omega
    subst y
    simp only [maskedEvolve, rectMask, decide_eq_true inside, Bool.true_and]
    rw [step_of_row rule supported, finiteRow_transition]
    rfl
  · have masked : decide (inRect (0,0) width 1 (x,y)) = false := decide_eq_false inside
    simp only [maskedEvolve, rectMask, masked, Bool.false_and]
    by_cases vertical : y = 0
    · subst y
      have outside : ¬ (0 ≤ x ∧ x < (width : Int)) := by
        simpa [inRect] using inside
      simp [rowConfig, finiteRow, outside]
    · have no : (y == (0 : Int)) = false := Bool.eq_false_iff.mpr (fun equal => vertical (beq_iff_eq.mp equal))
      simp [rowConfig, oneRow, no]

theorem rowTransition_iterate_physical (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width time : Nat) (state : RowState width) :
    maskedEvolve rule (rectMask width 1) time (rowConfig (finiteRow width state)) =
      rowConfig (finiteRow width (iterate (rowTransition width) time state)) := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change maskedEvolve rule (rectMask width 1) 1
      (maskedEvolve rule (rectMask width 1) time (rowConfig (finiteRow width state))) = _
    rw [ih, rowTransition_physical rule supported]
    rfl

def rowCoordinate (cell : Fin width) : Observation (RowState width) := fun state => state cell

theorem rowCoordinate_evolved (width : Nat) (cell : Fin width) (time : Nat) (state : RowState width) :
    coordAt (rowTransition width) (rowCoordinate cell) time state =
      iterate rowErode time (finiteRow width state) cell.val := by
  have commute (time : Nat) (row : Int → Bool) :
      iterate rowErode time (rowErode row) = rowErode (iterate rowErode time row) := by
    induction time with
    | zero => rfl
    | succ time ih => simp only [iterate, ih]
  induction time generalizing state with
  | zero => exact (finiteRow_inside _ _ _).symm
  | succ time ih =>
    change coordAt (rowTransition width) (rowCoordinate cell) time (rowTransition width state) = _
    rw [ih, finiteRow_transition, commute]
    rfl

structure OddInterval where
  start : Nat
  radius : Nat
  deriving DecidableEq, Repr

def OddInterval.last (window : OddInterval) : Nat := window.start + 2 * window.radius

def intervalFactor (offset : Nat) (window : OddInterval) : Observation (RowState width) :=
  fun state => (List.finRange width).all fun cell =>
    !(decide (window.start ≤ cell.val + offset ∧ cell.val + offset ≤ window.last)) || state cell

def intervalProduct (window : OddInterval) : Observation (RowState width) :=
  intervalFactor 0 window

theorem intervalFactor_true (offset : Nat) (window : OddInterval) (state : RowState width) :
    intervalFactor offset window state = true ↔
      ∀ cell : Fin width, window.start ≤ cell.val + offset →
        cell.val + offset ≤ window.last → state cell = true := by
  rw [intervalFactor, List.all_eq_true]
  constructor
  · intro all cell lower upper
    simpa [lower, upper] using all cell (mem_finRange cell)
  · intro all cell _
    by_cases inside : window.start ≤ cell.val + offset ∧ cell.val + offset ≤ window.last
    · simp [inside, all cell inside.1 inside.2]
    · have outside : decide (window.start ≤ cell.val + offset ∧ cell.val + offset ≤ window.last) = false :=
        decide_eq_false inside
      simp [outside]

theorem intervalProduct_true (window : OddInterval) (state : RowState width) :
    intervalProduct window state = true ↔
      ∀ cell : Fin width, window.start ≤ cell.val → cell.val ≤ window.last → state cell = true :=
  intervalFactor_true 0 window state

theorem rowCoordinate_interval (width : Nat) (cell : Fin width) (time : Nat)
    (left : time ≤ cell.val) (right : cell.val + time < width) :
    coordAt (rowTransition width) (rowCoordinate cell) time =
      intervalProduct ⟨cell.val - time, time⟩ := by
  funext state
  rw [rowCoordinate_evolved]
  apply Bool.eq_iff_iff.mpr
  rw [iterate_rowErode, intervalProduct_true]
  simp only [OddInterval.last]
  constructor
  · intro live i low high
    rw [← finiteRow_inside width state i]
    exact live i.val (by omega) (by omega)
  · intro all x low high
    have valid : 0 ≤ x ∧ x < (width : Int) := by omega
    let index : Fin width := ⟨x.toNat, (Int.toNat_lt valid.1).mpr valid.2⟩
    rw [finiteRow, dif_pos valid]
    exact all index (by dsimp [index]; omega) (by dsimp [index]; omega)

theorem rowCoordinate_outside (width : Nat) (cell : Fin width) (time : Nat)
    (outside : cell.val < time ∨ width ≤ cell.val + time) :
    coordAt (rowTransition width) (rowCoordinate cell) time = zeroObservation := by
  funext state
  rw [rowCoordinate_evolved]
  apply Bool.eq_false_iff.mpr
  intro live
  rw [iterate_rowErode] at live
  rcases outside with left | right
  · have edge := live ((cell.val : Int) - time) (by omega) (by omega)
    have invalid : ¬ (0 ≤ (cell.val : Int) - time ∧ (cell.val : Int) - time < (width : Int)) := by omega
    simp only [finiteRow, dif_neg invalid, Bool.false_eq_true] at edge
  · have edge := live ((cell.val : Int) + time) (by omega) (by omega)
    have invalid : ¬ (0 ≤ (cell.val : Int) + time ∧ (cell.val : Int) + time < (width : Int)) := by omega
    simp only [finiteRow, dif_neg invalid, Bool.false_eq_true] at edge

/-- The list is ordered by length, with equal lengths ordered by their starting position. -/
def rowIntervals : Nat → List OddInterval
  | 0 => []
  | 1 => [⟨0, 0⟩]
  | width + 2 =>
    ((List.range (width + 2)).map fun start => ⟨start, 0⟩) ++
      (rowIntervals width).map fun interval => ⟨interval.start, interval.radius + 1⟩

theorem rowIntervals_mem (width : Nat) (window : OddInterval) :
    window ∈ rowIntervals width ↔ window.last < width := by
  induction width using rowIntervals.induct generalizing window with
  | case1 => simp [rowIntervals]
  | case2 =>
    obtain ⟨start, radius⟩ := window
    simp only [rowIntervals, List.mem_singleton, OddInterval.last]
    constructor
    · intro same
      cases same
      decide
    · intro small
      have h₁ : start = 0 := by omega
      have h₂ : radius = 0 := by omega
      subst start radius
      rfl
  | case3 width ih =>
    obtain ⟨start, radius⟩ := window
    simp only [rowIntervals, List.mem_append, List.mem_map, List.mem_range, OddInterval.last, OddInterval.mk.injEq]
    constructor
    · rintro (⟨_, bound, rfl, rfl⟩ | ⟨item, member, rfl, rfl⟩)
      · omega
      · have inside := (ih item).mp member
        unfold OddInterval.last at inside
        omega
    · intro inside
      cases radius with
      | zero => exact Or.inl ⟨start, by omega, rfl, rfl⟩
      | succ radius =>
        exact Or.inr ⟨⟨start, radius⟩, (ih _).mpr (by simp only [OddInterval.last]; omega), rfl, rfl⟩

theorem rowIntervals_length (width : Nat) :
    (rowIntervals width).length = (width + 1) ^ 2 / 4 := by
  induction width using rowIntervals.induct with
  | case1 => decide
  | case2 => decide
  | case3 width ih =>
    have square : (width + 2 + 1) ^ 2 = (width + 1) ^ 2 + 4 * (width + 2) := by
      simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]
      omega
    rw [rowIntervals, List.length_append, List.length_map, List.length_range, List.length_map, ih, square]
    omega

def IntervalSpan (width : Nat) : Observation (RowState width) → Prop :=
  BoolSpan (fun observation => ∃ window ∈ rowIntervals width, observation = intervalProduct window)

theorem row_orbit_eq_interval_span (width : Nat) (observation : Observation (RowState width)) :
    OrbitSpan (rowTransition width) rowCoordinate observation ↔ IntervalSpan width observation := by
  constructor
  · intro member
    induction member with
    | zero => exact .zero
    | generator seed =>
      obtain ⟨cell, time, rfl⟩ := seed
      by_cases inside : time ≤ cell.val ∧ cell.val + time < width
      · rw [rowCoordinate_interval width cell time inside.1 inside.2]
        apply BoolSpan.generator
        exact ⟨⟨cell.val - time, time⟩, (rowIntervals_mem _ _).mpr (by simp only [OddInterval.last]; omega), rfl⟩
      · rw [rowCoordinate_outside width cell time (by omega)]
        exact .zero
    | add _ _ left right => exact .add left right
  · intro member
    induction member with
    | zero => exact .zero
    | generator seed =>
      obtain ⟨window, present, rfl⟩ := seed
      have valid := (rowIntervals_mem width window).mp present
      unfold OddInterval.last at valid
      let cell : Fin width := ⟨window.start + window.radius, by omega⟩
      have start : cell.val - window.radius = window.start := by dsimp [cell]; omega
      have shape : (⟨cell.val - window.radius, window.radius⟩ : OddInterval) = window := by cases window; simp [start]
      apply BoolSpan.generator
      refine ⟨cell, window.radius, ?_⟩
      rw [rowCoordinate_interval width cell window.radius (by dsimp [cell]; omega) (by dsimp [cell]; omega), shape]
    | add _ _ left right => exact .add left right

private def intervalOrder (a b : OddInterval) : Prop :=
  a.radius ≤ b.radius ∧ (a.radius = b.radius → a.start < b.start)

private theorem rowIntervals_ordered (width : Nat) : (rowIntervals width).Pairwise intervalOrder := by
  induction width using rowIntervals.induct with
  | case1 => simp [rowIntervals]
  | case2 => simp [rowIntervals]
  | case3 width ih =>
    rw [rowIntervals, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨List.pairwise_lt_range.imp (fun before => ⟨Nat.le_refl _, fun _ => before⟩), ?_, ?_⟩
    · exact ih.imp (fun ⟨le, tie⟩ => ⟨Nat.succ_le_succ le, fun equal => tie (Nat.succ.inj equal)⟩)
    · intro a aMem b bMem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp aMem
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp bMem
      unfold intervalOrder
      dsimp
      omega

theorem rowIntervals_nodup (width : Nat) : (rowIntervals width).Nodup := by
  apply (rowIntervals_ordered width).imp
  intro a b ordered same
  subst b
  exact Nat.lt_irrefl _ (ordered.2 rfl)

def intervalIndicator (window : OddInterval) : RowState width :=
  fun cell => decide (window.start ≤ cell.val ∧ cell.val ≤ window.last)

theorem intervalProduct_indicator {width : Nat} (outer inner : OddInterval) (valid : inner.last < width) :
    intervalProduct inner (intervalIndicator (width := width) outer) = true ↔
      outer.start ≤ inner.start ∧ inner.last ≤ outer.last := by
  rw [intervalProduct_true]
  constructor
  · intro product
    have endpoints : inner.start ≤ inner.last := by simp [OddInterval.last]
    have first := product ⟨inner.start, by omega⟩ (Nat.le_refl _) endpoints
    have last := product ⟨inner.last, valid⟩ endpoints (Nat.le_refl _)
    exact ⟨(of_decide_eq_true first).1, (of_decide_eq_true last).2⟩
  · intro contained cell lower upper
    exact decide_eq_true ⟨by omega, by omega⟩

def intervalCombination (state : RowState width) : List OddInterval → List Bool → Bool
  | window :: tail, use :: flags =>
    Bool.xor (use && intervalProduct window state) (intervalCombination state tail flags)
  | _, _ => false

theorem intervalCombination_zero {state : RowState width} (windows : List OddInterval)
    (flags : List Bool) (zero : ∀ window ∈ windows, intervalProduct window state = false) :
    intervalCombination state windows flags = false := by
  induction windows generalizing flags with
  | nil => rfl
  | cons window rest ih =>
    cases flags with
    | nil => rfl
    | cons use tail =>
      simp only [intervalCombination, zero window (by simp), Bool.and_false, Bool.false_xor,
        ih tail (fun item member => zero item (List.mem_cons_of_mem window member))]

private theorem intervals_independent {width : Nat} (windows : List OddInterval) (flags : List Bool)
    (ordered : windows.Pairwise intervalOrder) (valid : ∀ window ∈ windows, window.last < width)
    (lengths : flags.length = windows.length) (nonzero : true ∈ flags) :
    ∃ state : RowState width, intervalCombination state windows flags = true := by
  induction windows generalizing flags with
  | nil =>
    have empty := List.length_eq_zero_iff.mp lengths
    simp [empty] at nonzero
  | cons window rest ih =>
    cases flags with
    | nil => simp at nonzero
    | cons use tail =>
      have restValid (item : OddInterval) (present : item ∈ rest) : item.last < width :=
        valid _ (List.mem_cons_of_mem window present)
      cases use with
      | false =>
        obtain ⟨state, witness⟩ := ih tail (List.pairwise_cons.mp ordered).2 restValid
          (by simpa using lengths) (by simpa using nonzero)
        exact ⟨state, by simpa only [intervalCombination, Bool.false_and, Bool.false_xor] using witness⟩
      | true =>
        refine ⟨intervalIndicator window, ?_⟩
        have head : intervalProduct window (intervalIndicator (width := width) window) = true :=
          (intervalProduct_indicator window window (valid window (by simp))).mpr ⟨Nat.le_refl _, Nat.le_refl _⟩
        have tailZero (item : OddInterval) (present : item ∈ rest) :
            intervalProduct item (intervalIndicator (width := width) window) = false := by
          apply Bool.eq_false_iff.mpr
          intro subset
          obtain ⟨starts, ends⟩ := (intervalProduct_indicator window item (restValid item present)).mp subset
          obtain ⟨monotone, tie⟩ := (List.pairwise_cons.mp ordered).1 item present
          unfold OddInterval.last at ends
          have equal : item.radius = window.radius := by omega
          have strictly := tie equal.symm
          omega
        rw [intervalCombination, head, intervalCombination_zero rest tail tailZero]
        rfl

theorem rowIntervalSubbasis_independent (width : Nat) (windows : List OddInterval) (flags : List Bool)
    (contains : windows.Sublist (rowIntervals width)) (lengths : flags.length = windows.length) (nonzero : true ∈ flags) :
    ∃ state : RowState width, intervalCombination state windows flags = true :=
  intervals_independent _ _ ((rowIntervals_ordered width).sublist contains)
    (fun window present => (rowIntervals_mem width window).mp (contains.subset present)) lengths nonzero

theorem rowIntervalBasis_independent (width : Nat) (flags : List Bool)
    (lengths : flags.length = (rowIntervals width).length) (nonzero : true ∈ flags) :
    ∃ state : RowState width, intervalCombination state (rowIntervals width) flags = true :=
  rowIntervalSubbasis_independent width _ flags (List.Sublist.refl _) lengths nonzero

theorem row_orbit_interval_basis (width : Nat) :
    (rowIntervals width).length = (width + 1) ^ 2 / 4 ∧
      (∀ observation, OrbitSpan (rowTransition width) rowCoordinate observation ↔ IntervalSpan width observation) ∧
      (∀ flags, flags.length = (rowIntervals width).length → true ∈ flags →
        ∃ state : RowState width, intervalCombination state (rowIntervals width) flags = true) :=
  ⟨rowIntervals_length width, row_orbit_eq_interval_span width, rowIntervalBasis_independent width⟩

theorem pullback_interval (width : Nat) (window : OddInterval) (valid : window.last < width) :
    pullback (rowTransition width) (intervalProduct window) =
      if 0 < window.start ∧ window.last + 1 < width then
        intervalProduct ⟨window.start - 1, window.radius + 1⟩ else zeroObservation := by
  have bound : window.start + 2 * window.radius < width := valid
  let cell : Fin width := ⟨window.start + window.radius, by omega⟩
  have center : cell.val = window.start + window.radius := rfl
  have same : (⟨cell.val - window.radius, window.radius⟩ : OddInterval) = window := by
    have start : cell.val - window.radius = window.start := by omega
    cases window
    simp [start]
  have fromCoordinate := rowCoordinate_interval width cell window.radius (by omega) (by omega)
  rw [same] at fromCoordinate
  rw [← fromCoordinate]
  change coordAt (rowTransition width) (rowCoordinate cell) (window.radius + 1) = _
  split
  · rename_i inside
    have edge : window.start + 2 * window.radius + 1 < width := inside.2
    rw [rowCoordinate_interval width cell (window.radius + 1) (by omega) (by omega)]
    have start : cell.val - (window.radius + 1) = window.start - 1 := by omega
    rw [start]
  · rename_i outside
    rw [rowCoordinate_outside width cell (window.radius + 1) (by
      change ¬ (0 < window.start ∧ window.start + 2 * window.radius + 1 < width) at outside
      omega)]

abbrev RowLiftState (width : Nat) := {window : OddInterval // window ∈ rowIntervals width} → Bool

def encodeRowLift (width : Nat) (state : RowState width) : RowLiftState width :=
  fun window => intervalProduct window.val state

def advanceRowLift (width : Nat) (state : RowLiftState width) : RowLiftState width := fun window =>
  if inside : 0 < window.val.start ∧ window.val.last + 1 < width then
    state ⟨⟨window.val.start - 1, window.val.radius + 1⟩, (rowIntervals_mem _ _).mpr
      (by simp only [OddInterval.last] at inside ⊢; omega)⟩
  else false

def decodeRowLift (width : Nat) (state : RowLiftState width) : RowState width := fun cell =>
  state ⟨⟨cell.val, 0⟩, (rowIntervals_mem _ _).mpr (by exact cell.isLt)⟩

theorem advanceRowLift_zero (width : Nat) : advanceRowLift width (fun _ => false) = fun _ => false := by
  funext window
  simp [advanceRowLift]

theorem advanceRowLift_xor (width : Nat) (a b : RowLiftState width) :
    advanceRowLift width (fun window => Bool.xor (a window) (b window)) =
      fun window => Bool.xor (advanceRowLift width a window) (advanceRowLift width b window) := by
  funext window
  simp only [advanceRowLift]
  split <;> rfl

theorem rowLift_readout (width : Nat) (state : RowState width) :
    decodeRowLift width (encodeRowLift width state) = state := by
  funext cell
  change intervalProduct ⟨cell.val, 0⟩ state = state cell
  have same := rowCoordinate_interval width cell 0 (Nat.zero_le _) cell.isLt
  exact (congrFun same state).symm

theorem rowLift_commutes (width : Nat) (state : RowState width) :
    encodeRowLift width (rowTransition width state) = advanceRowLift width (encodeRowLift width state) := by
  funext window
  have formula := congrFun (pullback_interval width window.val ((rowIntervals_mem _ _).mp window.property)) state
  by_cases inside : 0 < window.val.start ∧ window.val.last + 1 < width
  · simpa only [encodeRowLift, advanceRowLift, dif_pos inside, if_pos inside, pullback] using formula
  · simpa only [encodeRowLift, advanceRowLift, dif_neg inside, if_neg inside, pullback, zeroObservation] using formula

theorem rowLift_iterate (width time : Nat) (state : RowState width) :
    decodeRowLift width (iterate (advanceRowLift width) time (encodeRowLift width state)) =
      iterate (rowTransition width) time state := by
  have together : iterate (advanceRowLift width) time (encodeRowLift width state) =
      encodeRowLift width (iterate (rowTransition width) time state) := by
    induction time with
    | zero => rfl
    | succ time ih => simp only [iterate, ih, rowLift_commutes]
  rw [together, rowLift_readout]

end CVLab
