import CVLab.InteractionSpectrum
import CVLab.TwoRowDynamics

namespace CVLab

private theorem degreeOne_detected_on_single_slots {Index : Type} {State : Index → Type} [DecidableEq Index]
    (anchor : ∀ i, State i) (slots : List Index) (covers : ∀ i, i ∈ slots) (distinct : slots.Nodup)
    {f : Observation (∀ i, State i)} (low : SlotDegree 1 f)
    (atAnchor : f anchor = false) (singles : ∀ i v, f (setSlot i v anchor) = false) :
    f = zeroObservation := by
  apply slotDegree_detected_on_sparse_inputs anchor slots covers distinct low
  intro scope state length agrees
  cases scope with
  | nil =>
    rw [show state = anchor from funext fun i => agrees i (by simp)]
    exact atAnchor
  | cons i rest =>
    have empty : rest = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at length
      omega
    subst rest
    have same : state = setSlot i (state i) anchor := by
      funext j
      by_cases equal : j = i
      · subst j
        exact (setSlot_self _ _ _).symm
      · rw [setSlot_other _ _ _ _ equal]
        exact agrees j (by simpa only [List.mem_singleton] using equal)
    exact (congrArg f same).trans (singles i (state i))

def deadColumns (w : Nat) : DoubleRowState w := fun _ => (false, false)

def singleDoubleColumn {w : Nat} (i : Fin w) (column : DoubleColumn) : DoubleRowState w :=
  setSlot i column (deadColumns w)

theorem extend_singleDoubleColumn {w : Nat} (i : Fin w) (column : DoubleColumn) (x : Int) :
    extendColumns w (singleDoubleColumn i column) x =
      if x = (i.val : Int) then column else (false, false) := by
  by_cases equal : x = (i.val : Int)
  · subst x
    simp [extendColumns_at, singleDoubleColumn]
  · by_cases inside : 0 ≤ x ∧ x < (w : Int)
    · let j : Fin w := ⟨x.toNat, (Int.toNat_lt inside.1).mpr inside.2⟩
      have different : j ≠ i := by
        intro same
        have cast : (j.val : Int) = x := Int.toNat_of_nonneg inside.1
        exact equal (cast.symm.trans (congrArg (fun a : Fin w => (a.val : Int)) same))
      simp only [extendColumns, dif_pos inside, if_neg equal]
      exact setSlot_other i column (deadColumns w) j different
    · simp only [extendColumns, dif_neg inside, if_neg equal]

theorem columnPopulation_bound (column : DoubleColumn) : columnPopulation column ≤ 2 := by
  obtain ⟨top, bottom⟩ := column
  cases top <;> cases bottom <;> decide

theorem twoRowStep_single_dead {w : Nat} (i : Fin w) (column : DoubleColumn) :
    twoRowStep w (singleDoubleColumn i column) = deadColumns w := by
  funext j
  have bounded : columnTotal (extendColumns w (singleDoubleColumn i column)) (j.val : Int) ≤ 2 := by
    simp only [columnTotal, extend_singleDoubleColumn]
    have limit := columnPopulation_bound column
    have zero : columnPopulation (false, false) = 0 := rfl
    by_cases before : (j.val : Int) - 1 = (i.val : Int)
    · simp only [before, if_pos rfl, if_neg (show (j.val : Int) ≠ (i.val : Int) by omega),
        if_neg (show (j.val : Int) + 1 ≠ (i.val : Int) by omega), zero, Nat.add_zero]
      exact limit
    · by_cases here : (j.val : Int) = (i.val : Int)
      · simp only [if_neg before, if_pos here, if_neg (show (j.val : Int) + 1 ≠ (i.val : Int) by omega),
          zero, Nat.zero_add, Nat.add_zero]
        exact limit
      · simp only [if_neg before, if_neg here, zero, Nat.zero_add]
        split
        · exact limit
        · decide
  simp only [twoRowStep, stepDoubleColumn, deadColumns,
    if_neg (show columnTotal (extendColumns w (singleDoubleColumn i column)) (j.val : Int) ≠ 3 by omega),
    if_neg (show columnTotal (extendColumns w (singleDoubleColumn i column)) (j.val : Int) ≠ 4 by omega)]

theorem twoRowStep_vacuum (w : Nat) : twoRowStep w (deadColumns w) = deadColumns w := by
  have empty (x : Int) : extendColumns w (deadColumns w) x = (false, false) := by
    unfold extendColumns
    split <;> rfl
  funext i
  simp only [twoRowStep, columnTotal, empty]
  rfl

abbrev DoubleRowCoordinate (w : Nat) := Fin w × Bool

def doubleRowCoordinate {w : Nat} (cell : DoubleRowCoordinate w) : Observation (DoubleRowState w) :=
  fun state => if cell.2 then (state cell.1).2 else (state cell.1).1

def DoubleRowPresent (w : Nat) : Observation (DoubleRowState w) → Prop :=
  BoolSpan (fun f => ∃ cell, f = doubleRowCoordinate cell)

def DoubleRowOrbit (w : Nat) : Observation (DoubleRowState w) → Prop :=
  OrbitSpan (twoRowStep w) doubleRowCoordinate

def DoubleRowFuture (w : Nat) : Observation (DoubleRowState w) → Prop :=
  BoolSpan (fun f => ∃ cell t, f = coordAt (twoRowStep w) (doubleRowCoordinate cell) (t + 1))

theorem doubleRowFuture_equal_after_step {w : Nat} {f : Observation (DoubleRowState w)}
    (future : DoubleRowFuture w f) (a b : DoubleRowState w) (coalesce : twoRowStep w a = twoRowStep w b) :
    f a = f b := by
  induction future with
  | zero => rfl
  | generator seed =>
    obtain ⟨cell, t, rfl⟩ := seed
    exact congrArg (coordAt (twoRowStep w) (doubleRowCoordinate cell) t) coalesce
  | add _ _ left right => simp only [addObservation, left, right]

private theorem coordinate_vacuum {w : Nat} (i : DoubleRowCoordinate w) (time : Nat) :
    coordAt (twoRowStep w) (doubleRowCoordinate i) time (deadColumns w) = false := by
  induction time with
  | zero => simp [coordAt, doubleRowCoordinate, deadColumns]
  | succ time ih => simpa only [coordAt, pullback, twoRowStep_vacuum] using ih

theorem doubleRowFuture_vacuum {w : Nat} {f : Observation (DoubleRowState w)} (future : DoubleRowFuture w f) :
    f (deadColumns w) = false := by
  induction future with
  | zero => rfl
  | generator seed =>
    obtain ⟨cell, t, rfl⟩ := seed
    exact coordinate_vacuum cell (t + 1)
  | add _ _ left right => simp only [addObservation, left, right, Bool.false_xor]

theorem doubleRowFuture_single {w : Nat} {f : Observation (DoubleRowState w)} (future : DoubleRowFuture w f)
    (i : Fin w) (column : DoubleColumn) : f (singleDoubleColumn i column) = false :=
  (doubleRowFuture_equal_after_step future _ _
    ((twoRowStep_single_dead i column).trans (twoRowStep_vacuum w).symm)).trans
    (doubleRowFuture_vacuum future)

theorem doubleRowFuture_lowDegree_trivial {w : Nat} {f : Observation (DoubleRowState w)}
    (future : DoubleRowFuture w f) (low : SlotDegree 1 f) : f = zeroObservation :=
  degreeOne_detected_on_single_slots (deadColumns w) (List.finRange w) mem_finRange (finRange_distinct w)
    low (doubleRowFuture_vacuum future) (doubleRowFuture_single future)

theorem doubleRowPresent_slotDegree {w : Nat} {f : Observation (DoubleRowState w)}
    (present : DoubleRowPresent w f) : SlotDegree 1 f := by
  induction present with
  | zero => exact .zero
  | generator seed =>
    obtain ⟨cell, rfl⟩ := seed
    refine .generator ⟨[cell.1], by simp, ?_⟩
    intro a b agrees
    simp only [doubleRowCoordinate, agrees cell.1 (by simp)]
  | add _ _ left right => exact .add left right

theorem doubleRow_orbit_decomposition {w : Nat} {f : Observation (DoubleRowState w)} (orbit : DoubleRowOrbit w f) :
    ∃ present future, DoubleRowPresent w present ∧ DoubleRowFuture w future ∧ f = addObservation present future := by
  induction orbit with
  | zero => exact ⟨zeroObservation, zeroObservation, .zero, .zero, rfl⟩
  | generator seed =>
    obtain ⟨cell, time, rfl⟩ := seed
    cases time with
    | zero =>
      exact ⟨doubleRowCoordinate cell, zeroObservation, .generator ⟨cell, rfl⟩, .zero,
        funext fun _ => (Bool.xor_false _).symm⟩
    | succ time =>
      exact ⟨zeroObservation, _, .zero, .generator ⟨cell, time, rfl⟩,
        funext fun _ => (Bool.false_xor _).symm⟩
  | add _ _ left right =>
    obtain ⟨a, b, aPresent, bFuture, rfl⟩ := left
    obtain ⟨c, d, cPresent, dFuture, rfl⟩ := right
    refine ⟨addObservation a c, addObservation b d, .add aPresent cPresent, .add bFuture dFuture, ?_⟩
    funext state
    exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

theorem doubleRow_present_future_trivial {w : Nat} {f : Observation (DoubleRowState w)}
    (present : DoubleRowPresent w f) (future : DoubleRowFuture w f) : f = zeroObservation :=
  doubleRowFuture_lowDegree_trivial future (doubleRowPresent_slotDegree present)

theorem doubleRow_first_order_exact (w : Nat) (f : Observation (DoubleRowState w)) :
    DoubleRowOrbit w f ∧ SlotDegree 1 f ↔ DoubleRowPresent w f := by
  constructor
  · rintro ⟨orbit, low⟩
    obtain ⟨now, future, nowMem, futureMem, same⟩ := doubleRow_orbit_decomposition orbit
    have separate : addObservation f now = future := by
      funext state
      rw [same]
      exact (by decide : ∀ a b : Bool, ((a ^^ b) ^^ a) = b) _ _
    have futureLow : SlotDegree 1 future := separate ▸ BoolSpan.add low (doubleRowPresent_slotDegree nowMem)
    rw [doubleRowFuture_lowDegree_trivial futureMem futureLow] at same
    have eliminated : addObservation now zeroObservation = now := by funext state; exact Bool.xor_false _
    rw [same, eliminated]
    exact nowMem
  · intro present
    refine ⟨?_, doubleRowPresent_slotDegree present⟩
    induction present with
    | zero => exact .zero
    | generator seed =>
      obtain ⟨cell, rfl⟩ := seed
      exact orbitSpan_coord _ _ cell
    | add _ _ left right => exact .add left right

def coordinateProbe (cell : DoubleRowCoordinate w) : DoubleRowState w :=
  singleDoubleColumn cell.1 (!cell.2, cell.2)

theorem coordinateProbe_kronecker (read write : DoubleRowCoordinate w) :
    doubleRowCoordinate read (coordinateProbe write) = decide (read = write) := by
  rcases read with ⟨i, upper⟩
  rcases write with ⟨j, lower⟩
  by_cases same : i = j
  · subst j
    cases upper <;> cases lower <;> simp [doubleRowCoordinate, coordinateProbe, singleDoubleColumn]
  · have different : (i, upper) ≠ (j, lower) := fun equal => same (congrArg Prod.fst equal)
    cases upper <;> simp [doubleRowCoordinate, coordinateProbe, singleDoubleColumn, setSlot_other _ _ _ _ same,
      deadColumns, different, same]

def doubleRowCoordinates (w : Nat) : List (DoubleRowCoordinate w) :=
  (List.finRange w).flatMap fun i => [(i, false), (i, true)]

theorem doubleRowCoordinates_length (w : Nat) : (doubleRowCoordinates w).length = 2 * w := by
  have count (columns : List (Fin w)) :
      (columns.flatMap fun i => [(i, false), (i, true)]).length = 2 * columns.length := by
    induction columns with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  simp only [doubleRowCoordinates, count, List.length_finRange]

theorem mem_doubleRowCoordinates (cell : DoubleRowCoordinate w) : cell ∈ doubleRowCoordinates w := by
  obtain ⟨column, bottom⟩ := cell
  apply List.mem_flatMap.mpr
  refine ⟨column, mem_finRange _, ?_⟩
  cases bottom <;> simp

theorem doubleRowCoordinates_distinct (w : Nat) : (doubleRowCoordinates w).Nodup := by
  unfold doubleRowCoordinates
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    simp
  · apply (finRange_distinct w).imp
    intro i j distinct a left b right equal
    have first : a.1 = i := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at left
      rcases left with rfl | rfl <;> rfl
    have second : b.1 = j := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at right
      rcases right with rfl | rfl <;> rfl
    exact distinct (first.symm.trans ((congrArg Prod.fst equal).trans second))

theorem doubleRow_first_order_basis (w : Nat) :
    (doubleRowCoordinates w).length = 2 * w ∧
      (∀ f : Observation (DoubleRowState w), DoubleRowOrbit w f ∧ SlotDegree 1 f ↔
        BoolSpan (fun g => ∃ cell ∈ doubleRowCoordinates w, g = doubleRowCoordinate cell) f) ∧
      (∀ read write : DoubleRowCoordinate w, doubleRowCoordinate read (coordinateProbe write) = decide (read = write)) := by
  refine ⟨doubleRowCoordinates_length w, ?_, coordinateProbe_kronecker⟩
  intro f
  rw [doubleRow_first_order_exact]
  unfold DoubleRowPresent
  simp only [mem_doubleRowCoordinates, true_and]

def doubleColumnBlock (w start : Nat) : DoubleRowState w :=
  fun j => if start ≤ j.val ∧ j.val ≤ start + 1 then (true, true) else (false, false)

private theorem extend_doubleColumnBlock (w start : Nat) (fits : start + 1 < w) (x : Int) :
    extendColumns w (doubleColumnBlock w start) x =
      if (start : Int) ≤ x ∧ x ≤ (start : Int) + 1 then (true, true) else (false, false) := by
  by_cases inside : 0 ≤ x ∧ x < (w : Int)
  · have same : (start ≤ x.toNat ∧ x.toNat ≤ start + 1) ↔
        ((start : Int) ≤ x ∧ x ≤ (start : Int) + 1) := by omega
    simp only [extendColumns, dif_pos inside, doubleColumnBlock, same]
  · have away : ¬ ((start : Int) ≤ x ∧ x ≤ (start : Int) + 1) := by omega
    simp only [extendColumns, dif_neg inside, if_neg away]

theorem doubleColumnBlock_fixed (w start : Nat) (fits : start + 1 < w) :
    twoRowStep w (doubleColumnBlock w start) = doubleColumnBlock w start := by
  funext j
  let s : Int := start
  let x : Int := j.val
  have population (cell : Int) : columnPopulation (extendColumns w (doubleColumnBlock w start) cell) =
      if s ≤ cell ∧ cell ≤ s + 1 then 2 else 0 := by
    rw [extend_doubleColumnBlock w start fits]
    change columnPopulation (if s ≤ cell ∧ cell ≤ s + 1 then (true,true) else (false,false)) = _
    split <;> rfl
  have total : columnTotal (extendColumns w (doubleColumnBlock w start)) x =
      (if s ≤ x - 1 ∧ x - 1 ≤ s + 1 then 2 else 0) +
      (if s ≤ x ∧ x ≤ s + 1 then 2 else 0) +
      (if s ≤ x + 1 ∧ x + 1 ≤ s + 1 then 2 else 0) := by
    simp only [columnTotal, population]
  by_cases inside : start ≤ j.val ∧ j.val ≤ start + 1
  · have mid : s ≤ x ∧ x ≤ s + 1 := by dsimp [s, x]; omega
    have sum : columnTotal (extendColumns w (doubleColumnBlock w start)) x = 4 := by
      rw [total, if_pos mid]
      split <;> split <;> omega
    simp only [twoRowStep, stepDoubleColumn, show (j.val : Int) = x by rfl, sum,
      show ¬ (4 : Nat) = 3 by decide, if_false, if_pos rfl, if_true]
  · have outside : ¬ (s ≤ x ∧ x ≤ s + 1) := by dsimp [s, x]; omega
    have sum : columnTotal (extendColumns w (doubleColumnBlock w start)) x ≤ 2 := by
      rw [total, if_neg outside]
      split <;> split <;> omega
    simp only [twoRowStep, stepDoubleColumn, show (j.val : Int) = x by rfl,
      if_neg (show columnTotal (extendColumns w (doubleColumnBlock w start)) x ≠ 3 by omega),
      if_neg (show columnTotal (extendColumns w (doubleColumnBlock w start)) x ≠ 4 by omega),
      doubleColumnBlock, if_neg inside]

theorem twoRow_next_depends {w : Nat} (cell : DoubleRowCoordinate w) (slots : List (Fin w))
    (covers : ∀ j : Fin w, (cell.1.val : Int) - 1 ≤ j.val → (j.val : Int) ≤ (cell.1.val : Int) + 1 → j ∈ slots) :
    DependsOnSlots slots (coordAt (twoRowStep w) (doubleRowCoordinate cell) 1) := by
  intro a b agrees
  let x : Int := cell.1.val
  have near (z : Int) (left : x - 1 ≤ z) (right : z ≤ x + 1) :
      extendColumns w a z = extendColumns w b z := by
    by_cases inside : 0 ≤ z ∧ z < (w : Int)
    · let j : Fin w := ⟨z.toNat, (Int.toNat_lt inside.1).mpr inside.2⟩
      have cast : (j.val : Int) = z := Int.toNat_of_nonneg inside.1
      simp only [extendColumns, dif_pos inside]
      exact agrees j (covers j (by rwa [cast]) (by rwa [cast]))
    · simp only [extendColumns, dif_neg inside]
  have totals : columnTotal (extendColumns w a) x = columnTotal (extendColumns w b) x := by
    rw [columnTotal, columnTotal, near (x - 1) (by omega) (by omega),
      near x (by omega) (by omega), near (x + 1) (by omega) (by omega)]
  have here := agrees cell.1 (covers cell.1 (by omega) (by omega))
  simp only [coordAt, pullback, doubleRowCoordinate, twoRowStep, show (cell.1.val : Int) = x by rfl,
    totals, here]

theorem separatedPair_dead {w : Nat} (state : DoubleRowState w) (first second : Fin w)
    (separated : first.val + 2 < second.val)
    (supported : ∀ i, i ≠ first → i ≠ second → state i = (false, false)) :
    twoRowStep w state = deadColumns w := by
  funext j
  let near : List (Fin w) := (List.finRange w).filter fun i =>
    decide ((j.val : Int) - 1 ≤ i.val ∧ (i.val : Int) ≤ (j.val : Int) + 1)
  have reads (b : Bool) : DependsOnSlots near (coordAt (twoRowStep w) (doubleRowCoordinate (j, b)) 1) := by
    apply twoRow_next_depends
    intro i lower upper
    exact List.mem_filter.mpr ⟨mem_finRange i, decide_eq_true ⟨lower, upper⟩⟩
  have atMost : first ∉ near ∨ second ∉ near := by
    by_cases firstMem : first ∈ near
    · refine Or.inr (fun secondMem => ?_)
      have firstBound := of_decide_eq_true (List.mem_filter.mp firstMem).2
      have secondBound := of_decide_eq_true (List.mem_filter.mp secondMem).2
      omega
    · exact Or.inl firstMem
  have output (keep omitColumn : Fin w) (absent : omitColumn ∉ near)
      (elsewhere : ∀ i, i ≠ keep → i ≠ omitColumn → state i = (false, false)) :
      twoRowStep w state j = (false, false) := by
    have equal (i : Fin w) (present : i ∈ near) : state i = singleDoubleColumn keep (state keep) i := by
      by_cases isKeep : i = keep
      · subst i
        exact (setSlot_self keep (state keep) (deadColumns w)).symm
      · have other : i ≠ omitColumn := fun same => absent (same ▸ present)
        change state i = setSlot keep (state keep) (deadColumns w) i
        rw [setSlot_other keep (state keep) (deadColumns w) i isKeep]
        exact elsewhere i isKeep other
    apply Prod.ext
    · have same := reads false state (singleDoubleColumn keep (state keep)) equal
      simpa only [coordAt, pullback, doubleRowCoordinate, if_false, twoRowStep_single_dead, deadColumns]
        using same
    · have same := reads true state (singleDoubleColumn keep (state keep)) equal
      simpa only [coordAt, pullback, doubleRowCoordinate, if_true, twoRowStep_single_dead, deadColumns]
        using same
  rcases atMost with noFirst | noSecond
  · exact output second first noFirst (fun i other original => supported i original other)
  · exact output first second noSecond supported

def leftEnd (w : Nat) : DoubleRowCoordinate (w + 3) := (⟨0, by omega⟩, false)
def rightEnd (w : Nat) : DoubleRowCoordinate (w + 3) := (⟨w + 2, by omega⟩, false)

def endObservations (w : Nat) (a b : Bool) : Observation (DoubleRowState (w + 3)) :=
  addObservation (if a then coordAt (twoRowStep _) (doubleRowCoordinate (leftEnd w)) 1 else zeroObservation)
    (if b then coordAt (twoRowStep _) (doubleRowCoordinate (rightEnd w)) 1 else zeroObservation)

theorem endObservations_orbit (w : Nat) (a b : Bool) : DoubleRowOrbit (w + 3) (endObservations w a b) := by
  unfold endObservations
  apply BoolSpan.add
  · cases a
    · exact .zero
    · exact .generator ⟨leftEnd w, 1, rfl⟩
  · cases b
    · exact .zero
    · exact .generator ⟨rightEnd w, 1, rfl⟩

theorem endObservations_degree_two (w : Nat) (a b : Bool) :
    SlotDegree 2 (endObservations w a b) := by
  have left : SlotDegree 2 (coordAt (twoRowStep _) (doubleRowCoordinate (leftEnd w)) 1) := by
    apply slotDegree_of_support (slots := [⟨0, by omega⟩, ⟨1, by omega⟩])
    apply twoRow_next_depends
    intro j _ upper
    change (j.val : Int) ≤ 0 + 1 at upper
    have cases : j.val = 0 ∨ j.val = 1 := by omega
    rcases cases with first | second
    · exact List.mem_cons.mpr (Or.inl (Fin.ext first))
    · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (Fin.ext second)))
  have right : SlotDegree 2 (coordAt (twoRowStep _) (doubleRowCoordinate (rightEnd w)) 1) := by
    apply slotDegree_of_support (slots := [⟨w + 1, by omega⟩, ⟨w + 2, by omega⟩])
    apply twoRow_next_depends
    intro j lower _
    change ((w + 2 : Nat) : Int) - 1 ≤ (j.val : Int) at lower
    have valid := j.isLt
    have cases : j.val = w + 1 ∨ j.val = w + 2 := by omega
    rcases cases with first | second
    · exact List.mem_cons.mpr (Or.inl (Fin.ext first))
    · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (Fin.ext second)))
  unfold endObservations
  apply BoolSpan.add
  · cases a
    · exact .zero
    · exact left
  · cases b
    · exact .zero
    · exact right

/-- The two one-step endpoint observations are independent modulo degree one. -/
theorem endObservations_independent_mod_one (w : Nat) (a b : Bool) (nonzero : a = true ∨ b = true) :
    ¬ SlotDegree 1 (endObservations w a b) := by
  intro low
  have vanish := degreeOne_detected_on_single_slots (deadColumns (w + 3)) (List.finRange (w + 3))
    mem_finRange (finRange_distinct _) low
    (by simp only [endObservations, addObservation]; cases a <;> cases b <;>
      simp [coordinate_vacuum, zeroObservation])
    (by
      intro i column
      change endObservations w a b (singleDoubleColumn i column) = false
      simp only [endObservations, addObservation]
      cases a <;> cases b <;> simp [coordAt, pullback, twoRowStep_single_dead, doubleRowCoordinate, deadColumns, zeroObservation])
  have left := congrFun vanish (doubleColumnBlock (w + 3) 0)
  have right := congrFun vanish (doubleColumnBlock (w + 3) (w + 1))
  have firstFixed := doubleColumnBlock_fixed (w + 3) 0 (by omega)
  have lastFixed := doubleColumnBlock_fixed (w + 3) (w + 1) (by omega)
  simp only [endObservations, addObservation, coordAt, pullback, firstFixed, lastFixed,
    zeroObservation] at left right
  have leftHere : doubleRowCoordinate (leftEnd w) (doubleColumnBlock (w + 3) 0) = true := rfl
  have rightHere : doubleRowCoordinate (rightEnd w) (doubleColumnBlock (w + 3) (w + 1)) = true := by
    have inside : w + 1 ≤ w + 2 ∧ w + 2 ≤ w + 1 + 1 := by omega
    simp [doubleRowCoordinate, rightEnd, doubleColumnBlock, inside]
  have leftAway : doubleRowCoordinate (leftEnd w) (doubleColumnBlock (w + 3) (w + 1)) = false := by
    simp [doubleRowCoordinate, leftEnd, doubleColumnBlock]
  have rightAway : doubleRowCoordinate (rightEnd w) (doubleColumnBlock (w + 3) 0) = false := by
    have outside : ¬ (w + 2 ≤ 1) := by omega
    simp [doubleRowCoordinate, rightEnd, doubleColumnBlock, outside]
  cases a <;> cases b <;> simp_all [pullback, zeroObservation]

end CVLab
