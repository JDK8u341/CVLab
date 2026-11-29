import CVLab.TwoRowPairBasis
import CVLab.Certificates.TwoRowLift

namespace CVLab

private def tripleLeft (i : Fin (w + 1)) : Fin (w + 3) := ⟨i.val, by have := i.isLt; omega⟩
private def tripleCenter (i : Fin (w + 1)) : Fin (w + 3) := ⟨i.val + 1, by have := i.isLt; omega⟩
private def tripleRight (i : Fin (w + 1)) : Fin (w + 3) := ⟨i.val + 2, by have := i.isLt; omega⟩

private def tripleChanges (i : Fin (w + 1)) (a b c : DoubleColumn) :
    List (SlotChange (fun _ : Fin (w + 3) => DoubleColumn)) :=
  [⟨tripleLeft i, collisionZero, a⟩, ⟨tripleCenter i, collisionZero, b⟩, ⟨tripleRight i, collisionZero, c⟩]

private theorem tripleChanges_distinct (i : Fin (w + 1)) (a b c : DoubleColumn) :
    ((tripleChanges i a b c).map SlotChange.slot).Nodup := by
  have leftCenter : tripleLeft i ≠ tripleCenter i := fun equal => by
    have values := congrArg Fin.val equal
    simp only [tripleLeft, tripleCenter] at values
    omega
  have leftRight : tripleLeft i ≠ tripleRight i := fun equal => by
    have values := congrArg Fin.val equal
    simp only [tripleLeft, tripleRight] at values
    omega
  have centerRight : tripleCenter i ≠ tripleRight i := fun equal => by
    have values := congrArg Fin.val equal
    simp only [tripleCenter, tripleRight] at values
    omega
  simp [tripleChanges, leftCenter, leftRight, centerRight]

private def tripleUpdate (a b c : DoubleColumn) : DoubleColumn :=
  stepDoubleColumn (columnPopulation a + columnPopulation b + columnPopulation c) b

private def tripleBit (bottom : Bool) (a b c : DoubleColumn) : Bool :=
  let next := tripleUpdate a b c
  if bottom then next.2 else next.1

private theorem inside_step (i : Fin (w + 1)) (s : DoubleRowState (w + 3)) :
    twoRowStep (w + 3) s (tripleCenter i) =
      tripleUpdate (s (tripleLeft i)) (s (tripleCenter i)) (s (tripleRight i)) := by
  have left : ((tripleCenter i).val : Int) - 1 = ((tripleLeft i).val : Int) := by
    simp only [tripleCenter, tripleLeft, Int.natCast_add, Int.natCast_one]
    omega
  have right : ((tripleCenter i).val : Int) + 1 = ((tripleRight i).val : Int) := by
    simp only [tripleCenter, tripleRight, Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int]
    omega
  simp only [twoRowStep, columnTotal, left, right, extendColumns_at, tripleUpdate]

private theorem inside_firstStep (i : Fin (w + 1)) (bottom : Bool) (s : DoubleRowState (w + 3)) :
    coordAt (twoRowStep (w + 3)) (doubleRowCoordinate (tripleCenter i, bottom)) 1 s =
      tripleBit bottom (s (tripleLeft i)) (s (tripleCenter i)) (s (tripleRight i)) := by
  change (if bottom then (twoRowStep (w + 3) s (tripleCenter i)).2 else (twoRowStep (w + 3) s (tripleCenter i)).1) = _
  rw [inside_step]
  rfl

private def difference3 (f : DoubleColumn → DoubleColumn → DoubleColumn → Bool) (a b c : DoubleColumn) : Bool :=
  let z := collisionZero
  Bool.xor (Bool.xor (Bool.xor (f z z z) (f z z c)) (Bool.xor (f z b z) (f z b c)))
    (Bool.xor (Bool.xor (f a z z) (f a z c)) (Bool.xor (f a b z) (f a b c)))

private theorem tripleDifference_eval (i : Fin (w + 1)) (a b c : DoubleColumn)
    (f : Observation (DoubleRowState (w + 3))) (g : DoubleColumn → DoubleColumn → DoubleColumn → Bool)
    (locality : ∀ s, f s = g (s (tripleLeft i)) (s (tripleCenter i)) (s (tripleRight i))) :
    slotDifferences (tripleChanges i a b c) f (deadColumns (w + 3)) = difference3 g a b c := by
  have leftCenter : tripleLeft i ≠ tripleCenter i := by
    intro same
    have values := congrArg Fin.val same
    simp only [tripleLeft, tripleCenter] at values
    omega
  have leftRight : tripleLeft i ≠ tripleRight i := by
    intro same
    have values := congrArg Fin.val same
    simp only [tripleLeft, tripleRight] at values
    omega
  have centerRight : tripleCenter i ≠ tripleRight i := by
    intro same
    have values := congrArg Fin.val same
    simp only [tripleCenter, tripleRight] at values
    omega
  simp only [tripleChanges, slotDifferences, List.foldr_cons, List.foldr_nil, slotDifference, locality,
    setSlot_other _ _ _ _ leftCenter, setSlot_other _ _ _ _ leftRight,
    setSlot_other _ _ _ _ centerRight, setSlot_other _ _ _ _ (Ne.symm leftCenter),
    setSlot_other _ _ _ _ (Ne.symm leftRight), setSlot_other _ _ _ _ (Ne.symm centerRight),
    setSlot_self, difference3]

private def stencil (i : Fin n) : List (Fin n) :=
  i :: (if first : 0 < i.val then [⟨i.val - 1, by have := i.isLt; omega⟩] else []) ++
    (if next : i.val + 1 < n then [⟨i.val + 1, next⟩] else [])

private theorem stencil_mem (i j : Fin n) :
    j ∈ stencil i ↔ (i.val : Int) - 1 ≤ j.val ∧ (j.val : Int) ≤ (i.val : Int) + 1 := by
  have proof (m : Nat) (bound : m < n) : j = (⟨m, bound⟩ : Fin n) ↔ j.val = m :=
    ⟨congrArg Fin.val, fun same => Fin.ext same⟩
  have validJ := j.isLt
  unfold stencil
  have same : j = i ↔ j.val = i.val := ⟨congrArg Fin.val, Fin.ext⟩
  simp only [List.mem_cons, List.mem_append, same]
  split <;> split <;> simp only [List.mem_singleton, List.not_mem_nil, proof, or_false, false_or] <;> omega

private theorem stencil_length (i : Fin n) : (stencil i).length ≤ 3 := by
  unfold stencil
  simp only [List.length_cons, List.length_append]
  split <;> split <;> simp

theorem twoRow_oneStep_degree_three (i : DoubleRowCoordinate n) :
    SlotDegree 3 (coordAt (twoRowStep n) (doubleRowCoordinate i) 1) := by
  apply BoolSpan.generator
  exact ⟨stencil i.1, stencil_length i.1, twoRow_next_depends i _ (fun j low high => (stencil_mem _ _).mpr ⟨low, high⟩)⟩

private theorem tripleDifference_other_center (i : Fin (w + 1)) (j : Fin (w + 3)) (bottom : Bool)
    (different : j ≠ tripleCenter i) (a b c : DoubleColumn) :
    slotDifferences (tripleChanges i a b c)
      (coordAt (twoRowStep (w + 3)) (doubleRowCoordinate (j,bottom)) 1) = zeroObservation := by
  apply slotDifferences_zero_of_absent
    (twoRow_next_depends (j,bottom) (stencil j) (fun k low high => (stencil_mem j k).mpr ⟨low, high⟩))
  have unequal : j.val ≠ i.val + 1 := fun eq => different (Fin.ext eq)
  by_cases before : j.val < i.val + 1
  · refine ⟨⟨tripleRight i, collisionZero, c⟩, by simp [tripleChanges], ?_⟩
    rw [stencil_mem]
    simp only [tripleRight, Int.natCast_add]
    omega
  · refine ⟨⟨tripleLeft i, collisionZero, a⟩, by simp [tripleChanges], ?_⟩
    rw [stencil_mem]
    simp only [tripleLeft]
    omega

def interiorCell (i : Fin (w + 1) × Bool) : DoubleRowCoordinate (w + 3) :=
  (tripleCenter i.1, i.2)

private theorem inside_tripleDelta (i : Fin (w + 1)) (read : Fin (w + 1) × Bool) (bottom : Bool) :
    slotDifferences (tripleChanges i collisionOne (if bottom then (false,true) else collisionOne) collisionTwo)
      (coordAt (twoRowStep (w + 3)) (doubleRowCoordinate (interiorCell read)) 1) (deadColumns (w + 3)) =
      decide (read = (i, bottom)) := by
  rcases read with ⟨j, side⟩
  by_cases same : j = i
  · subst j
    unfold interiorCell
    rw [tripleDifference_eval i _ _ _ _ (tripleBit side) (inside_firstStep i side)]
    cases side <;> cases bottom <;>
      simp only [Prod.mk.injEq, true_and, Bool.false_eq_true, if_true, if_false] <;> decide +kernel
  · have other : tripleCenter j ≠ tripleCenter i := by
      intro equal
      have centers := congrArg Fin.val equal
      simp only [tripleCenter] at centers
      exact same (Fin.ext (by omega))
    have zero := congrFun (tripleDifference_other_center i (tripleCenter j) side other collisionOne
      (if bottom then (false,true) else collisionOne) collisionTwo) (deadColumns (w + 3))
    change slotDifferences _ (coordAt _ (doubleRowCoordinate (interiorCell (j,side))) 1) _ = _ at zero
    rw [zero]
    simp [zeroObservation, same]

def interiorOneStepCombination (coefficients : Fin (w + 1) × Bool → Bool)
    (cells : List (Fin (w + 1) × Bool)) : Observation (DoubleRowState (w + 3)) :=
  cells.foldr (fun cell rest => addObservation
    (if coefficients cell then coordAt (twoRowStep (w + 3)) (doubleRowCoordinate (interiorCell cell)) 1
      else zeroObservation) rest) zeroObservation

private theorem interiorCombination_delta (coefs : Fin (w + 1) × Bool → Bool) (i : Fin (w + 1)) (bottom : Bool)
    (cells : List (Fin (w + 1) × Bool)) (noDuplicates : cells.Nodup) :
    slotDifferences (tripleChanges i collisionOne (if bottom then (false,true) else collisionOne) collisionTwo)
      (interiorOneStepCombination coefs cells) (deadColumns (w + 3)) =
      if (i, bottom) ∈ cells then coefs (i, bottom) else false := by
  induction cells with
  | nil => rw [interiorOneStepCombination, List.foldr_nil, slotDifferences_zero]; rfl
  | cons cell rest ih =>
    let changes := tripleChanges i collisionOne (if bottom then (false,true) else collisionOne) collisionTwo
    let term := if coefs cell then coordAt (twoRowStep (w + 3)) (doubleRowCoordinate (interiorCell cell)) 1 else zeroObservation
    change slotDifferences changes (addObservation term (interiorOneStepCombination coefs rest)) _ = _
    rw [slotDifferences_add]
    change (slotDifferences changes term (deadColumns (w + 3)) ^^
      slotDifferences changes (interiorOneStepCombination coefs rest) (deadColumns (w + 3))) = _
    rw [ih (List.nodup_cons.mp noDuplicates).2]
    have localTerm : slotDifferences changes term (deadColumns (w + 3)) =
        (coefs cell && decide (cell = (i,bottom))) := by
      cases equal : coefs cell
      · dsimp [term]; rw [if_neg (by simp [equal]), slotDifferences_zero]; rfl
      · dsimp [term]; rw [if_pos equal, inside_tripleDelta]; rfl
    rw [localTerm]
    by_cases equal : cell = (i,bottom)
    · subst cell
      simp [(List.nodup_cons.mp noDuplicates).1]
    · simp [equal, Ne.symm equal]

theorem interiorOneStep_independent_mod_two (coefs : Fin (w + 1) × Bool → Bool)
    (cells : List (Fin (w + 1) × Bool)) (noDuplicates : cells.Nodup)
    (low : SlotDegree 2 (interiorOneStepCombination coefs cells)) :
    ∀ cell ∈ cells, coefs cell = false := by
  rintro ⟨i, bottom⟩ present
  have vanishes := slotDegree_annihilated low
    (tripleChanges i collisionOne (if bottom then (false,true) else collisionOne) collisionTwo)
    (tripleChanges_distinct i _ _ _) (by simp [tripleChanges])
  have atEmpty := congrFun vanishes (deadColumns (w + 3))
  rw [interiorCombination_delta coefs i bottom cells noDuplicates, if_pos present] at atEmpty
  exact atEmpty

theorem interiorOneStepCombination_cubic (coefs : Fin (w + 1) × Bool → Bool)
    (cells : List (Fin (w + 1) × Bool)) :
    DoubleRowOrbit (w + 3) (interiorOneStepCombination coefs cells) ∧
      SlotDegree 3 (interiorOneStepCombination coefs cells) := by
  induction cells with
  | nil => exact ⟨.zero, .zero⟩
  | cons cell rest ih =>
    have current :
        DoubleRowOrbit (w + 3) (if coefs cell then
          coordAt (twoRowStep (w + 3)) (doubleRowCoordinate (interiorCell cell)) 1 else zeroObservation) ∧
        SlotDegree 3 (if coefs cell then
          coordAt (twoRowStep (w + 3)) (doubleRowCoordinate (interiorCell cell)) 1 else zeroObservation) := by
      cases values : coefs cell
      · exact ⟨by rw [if_neg (by simp [values])]; exact .zero, by rw [if_neg (by simp [values])]; exact .zero⟩
      · exact ⟨.generator ⟨interiorCell cell, 1, rfl⟩, twoRow_oneStep_degree_three _⟩
    exact ⟨.add current.1 ih.1, .add current.2 ih.2⟩

private def leftSecondBit (a b c : DoubleColumn) : Bool :=
  (tripleUpdate collisionZero (tripleUpdate collisionZero a b) (tripleUpdate a b c)).1

private def rightSecondBit (a b c : DoubleColumn) : Bool :=
  (tripleUpdate (tripleUpdate a b c) (tripleUpdate b c collisionZero) collisionZero).1

private theorem left_step (w : Nat) (s : DoubleRowState (w + 3)) :
    twoRowStep (w + 3) s (tripleLeft 0) =
      tripleUpdate collisionZero (s (tripleLeft 0)) (s (tripleCenter 0)) := by
  have below : extendColumns (w + 3) s (-1) = collisionZero := by
    unfold extendColumns
    rw [dif_neg (by omega)]
    rfl
  have here := extendColumns_at (w + 3) s (tripleLeft 0)
  have after := extendColumns_at (w + 3) s (tripleCenter 0)
  change extendColumns (w + 3) s 0 = s (tripleLeft 0) at here
  change extendColumns (w + 3) s 1 = s (tripleCenter 0) at after
  change stepDoubleColumn (columnTotal (extendColumns (w + 3) s) 0) (s (tripleLeft 0)) = _
  rw [columnTotal, show (0 : Int) - 1 = -1 by decide, show (0 : Int) + 1 = 1 by decide, below, here, after]
  rfl

private theorem right_step (w : Nat) (s : DoubleRowState (w + 3)) :
    twoRowStep (w + 3) s (tripleRight (Fin.last w)) =
      tripleUpdate (s (tripleCenter (Fin.last w))) (s (tripleRight (Fin.last w))) collisionZero := by
  let endPos : Int := (↑(w + 2) : Int)
  have leftPos : endPos - 1 = ((tripleCenter (Fin.last w)).val : Int) := by
    simp only [endPos, tripleCenter, Fin.val_last, Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int]
    omega
  have after : extendColumns (w + 3) s (endPos + 1) = collisionZero := by
    unfold extendColumns
    rw [dif_neg (by dsimp [endPos]; omega)]
    rfl
  change stepDoubleColumn (columnTotal (extendColumns (w + 3) s) endPos) (s (tripleRight (Fin.last w))) = _
  rw [columnTotal, leftPos, after, extendColumns_at, show endPos = ((tripleRight (Fin.last w)).val : Int) from rfl,
    extendColumns_at]
  rfl

private def endSecond (w : Nat) (right : Bool) : Observation (DoubleRowState (w + 3)) :=
  coordAt (twoRowStep _) (doubleRowCoordinate (if right then rightEnd w else leftEnd w)) 2

private theorem endSecond_left_formula (w : Nat) (s : DoubleRowState (w + 3)) :
    endSecond w false s = leftSecondBit (s (tripleLeft 0)) (s (tripleCenter 0)) (s (tripleRight 0)) := by
  change (twoRowStep (w + 3) (twoRowStep (w + 3) s) (tripleLeft 0)).1 = _
  rw [left_step, left_step, inside_step]
  rfl

private theorem endSecond_right_formula (w : Nat) (s : DoubleRowState (w + 3)) :
    endSecond w true s = rightSecondBit (s (tripleLeft (Fin.last w))) (s (tripleCenter (Fin.last w)))
      (s (tripleRight (Fin.last w))) := by
  change (twoRowStep (w + 3) (twoRowStep (w + 3) s) (tripleRight (Fin.last w))).1 = _
  rw [right_step, right_step, inside_step]
  rfl

private def endTriple (w : Nat) (right : Bool) : Fin (w + 1) := if right then Fin.last w else 0

private def tripleScope (i : Fin (w + 1)) : List (Fin (w + 3)) :=
  [tripleLeft i, tripleCenter i, tripleRight i]

private theorem endSecond_depends (w : Nat) (right : Bool) :
    DependsOnSlots (tripleScope (endTriple w right)) (endSecond w right) := by
  intro a b agree
  have first := agree (tripleLeft (endTriple w right)) (by simp [tripleScope])
  have center := agree (tripleCenter (endTriple w right)) (by simp [tripleScope])
  have last := agree (tripleRight (endTriple w right)) (by simp [tripleScope])
  cases right
  · rw [endSecond_left_formula, endSecond_left_formula]
    rw [show a (tripleLeft 0) = b (tripleLeft 0) from first,
      show a (tripleCenter 0) = b (tripleCenter 0) from center,
      show a (tripleRight 0) = b (tripleRight 0) from last]
  · rw [endSecond_right_formula, endSecond_right_formula]
    rw [show a (tripleLeft (Fin.last w)) = b (tripleLeft (Fin.last w)) from first,
      show a (tripleCenter (Fin.last w)) = b (tripleCenter (Fin.last w)) from center,
      show a (tripleRight (Fin.last w)) = b (tripleRight (Fin.last w)) from last]

private theorem endSecond_degree_three (w : Nat) (right : Bool) : SlotDegree 3 (endSecond w right) :=
  slotDegree_of_support (endSecond_depends w right)

private theorem tripleDifference_other_window (i j : Fin (w + 1)) (different : i ≠ j)
    (a b c : DoubleColumn) {f : Observation (DoubleRowState (w + 3))} (locality : DependsOnSlots (tripleScope j) f) :
    slotDifferences (tripleChanges i a b c) f = zeroObservation := by
  apply slotDifferences_zero_of_absent locality
  have unequal : i.val ≠ j.val := fun eq => different (Fin.ext eq)
  by_cases before : i.val < j.val
  · refine ⟨⟨tripleLeft i, collisionZero, a⟩, by simp [tripleChanges], ?_⟩
    simp only [tripleScope, List.mem_cons, List.not_mem_nil, or_false]
    rintro (eq | eq | eq) <;> have vals := congrArg Fin.val eq <;>
      simp only [tripleLeft, tripleCenter, tripleRight] at vals <;> omega
  · refine ⟨⟨tripleRight i, collisionZero, c⟩, by simp [tripleChanges], ?_⟩
    simp only [tripleScope, List.mem_cons, List.not_mem_nil, or_false]
    rintro (eq | eq | eq) <;> have vals := congrArg Fin.val eq <;>
      simp only [tripleLeft, tripleCenter, tripleRight] at vals <;> omega

private theorem endSecond_triple_eval (w : Nat) (right : Bool) (a b c : DoubleColumn) :
    slotDifferences (tripleChanges (endTriple w right) a b c) (endSecond w right) (deadColumns (w + 3)) =
      difference3 (if right then rightSecondBit else leftSecondBit) a b c := by
  cases right
  · exact tripleDifference_eval 0 a b c (endSecond w false) leftSecondBit (endSecond_left_formula w)
  · exact tripleDifference_eval (Fin.last w) a b c (endSecond w true) rightSecondBit (endSecond_right_formula w)

private def singleOrientation (bottom : Bool) : DoubleColumn := if bottom then (false, true) else collisionOne

private theorem endSecond_zero_on_orientation (i : Fin (w + 1)) (side bottom : Bool) :
    slotDifferences (tripleChanges i collisionOne (singleOrientation bottom) collisionTwo)
      (endSecond w side) (deadColumns (w + 3)) = false := by
  by_cases same : i = endTriple w side
  · subst i
    rw [endSecond_triple_eval]
    cases side <;> cases bottom <;> decide +kernel
  · exact congrFun (tripleDifference_other_window i _ same _ _ _ (endSecond_depends w side)) _

private theorem endSecond_block_probe (w : Nat) (i : Fin (w + 1)) (side : Bool) :
    slotDifferences (tripleChanges i collisionTwo collisionOne collisionTwo)
      (endSecond w side) (deadColumns (w + 3)) = decide (i = endTriple w side) := by
  by_cases same : i = endTriple w side
  · subst i
    rw [endSecond_triple_eval, decide_eq_true (Eq.refl (endTriple w side))]
    cases side <;> decide +kernel
  · rw [tripleDifference_other_window _ _ same _ _ _ (endSecond_depends w side)]
    simp [zeroObservation, same]

private theorem inside_zero_on_block (i : Fin (w + 1)) (read : Fin (w + 1) × Bool) :
    slotDifferences (tripleChanges i collisionTwo collisionOne collisionTwo)
      (coordAt (twoRowStep (w + 3)) (doubleRowCoordinate (interiorCell read)) 1) (deadColumns (w + 3)) = false := by
  obtain ⟨j, side⟩ := read
  by_cases same : i = j
  · subst j
    unfold interiorCell
    rw [tripleDifference_eval i _ _ _ _ (tripleBit side) (inside_firstStep i side)]
    cases side <;> decide +kernel
  · have unequal : tripleCenter j ≠ tripleCenter i := by
      intro eq
      have centers := congrArg Fin.val eq
      simp only [tripleCenter] at centers
      exact same (Fin.ext (by omega))
    exact congrFun (tripleDifference_other_center i _ side unequal _ _ _) _

private theorem interiorCombination_zero_on_block (coefs : Fin (w + 1) × Bool → Bool) (i : Fin (w + 1))
    (cells : List (Fin (w + 1) × Bool)) :
    slotDifferences (tripleChanges i collisionTwo collisionOne collisionTwo)
      (interiorOneStepCombination coefs cells) (deadColumns (w + 3)) = false := by
  induction cells with
  | nil => rw [interiorOneStepCombination, List.foldr_nil, slotDifferences_zero]; rfl
  | cons cell rest ih =>
    let changes := tripleChanges i collisionTwo collisionOne collisionTwo
    let term := if coefs cell then coordAt (twoRowStep (w + 3)) (doubleRowCoordinate (interiorCell cell)) 1 else zeroObservation
    change slotDifferences changes (addObservation term (interiorOneStepCombination coefs rest)) _ = _
    rw [slotDifferences_add]
    change (slotDifferences changes term (deadColumns (w + 3)) ^^
      slotDifferences changes (interiorOneStepCombination coefs rest) (deadColumns (w + 3))) = _
    rw [ih, Bool.xor_false]
    dsimp [term]
    by_cases includeCell : coefs cell = true
    · rw [if_pos includeCell, inside_zero_on_block]
    · rw [if_neg includeCell, slotDifferences_zero]
      rfl

def cubicCoordinatesCombination (coefs : Fin (w + 1) × Bool → Bool)
    (cells : List (Fin (w + 1) × Bool)) (left right : Bool) : Observation (DoubleRowState (w + 3)) :=
  addObservation (interiorOneStepCombination coefs cells)
    (addObservation (if left then endSecond w false else zeroObservation)
      (if right then endSecond w true else zeroObservation))

theorem cubicCoordinatesCombination_orbit_degree (coefs : Fin (w + 1) × Bool → Bool)
    (cells : List (Fin (w + 1) × Bool)) (left right : Bool) :
    DoubleRowOrbit (w + 3) (cubicCoordinatesCombination coefs cells left right) ∧
      SlotDegree 3 (cubicCoordinatesCombination coefs cells left right) := by
  have inside := interiorOneStepCombination_cubic coefs cells
  have endpoint (take side : Bool) :
      DoubleRowOrbit (w + 3) (if take then endSecond w side else zeroObservation) ∧
        SlotDegree 3 (if take then endSecond w side else zeroObservation) := by
    cases take
    · exact ⟨.zero, .zero⟩
    · exact ⟨.generator ⟨if side then rightEnd w else leftEnd w, 2, rfl⟩, endSecond_degree_three w side⟩
  exact ⟨.add inside.1 (.add (endpoint left false).1 (endpoint right true).1),
    .add inside.2 (.add (endpoint left false).2 (endpoint right true).2)⟩

private theorem endTriple_ne (w : Nat) (positive : 0 < w) :
    endTriple w false ≠ endTriple w true := by
  intro eq
  have values := congrArg Fin.val eq
  change 0 = w at values
  omega

theorem cubicCoordinates_independent_mod_two {w : Nat} (positive : 0 < w) (coefs : Fin (w + 1) × Bool → Bool)
    (cells : List (Fin (w + 1) × Bool)) (noDuplicates : cells.Nodup) (left right : Bool)
    (low : SlotDegree 2 (cubicCoordinatesCombination coefs cells left right)) :
    (∀ cell ∈ cells, coefs cell = false) ∧ left = false ∧ right = false := by
  have cancel (i : Fin (w + 1)) (a b c : DoubleColumn) :
      slotDifferences (tripleChanges i a b c) (cubicCoordinatesCombination coefs cells left right)
        (deadColumns (w + 3)) = false :=
    congrFun (slotDegree_annihilated low _ (tripleChanges_distinct i a b c) (by simp [tripleChanges])) _
  have termDelta (take side : Bool) (i : Fin (w + 1)) (a b c : DoubleColumn) :
      slotDifferences (tripleChanges i a b c) (if take then endSecond w side else zeroObservation) (deadColumns (w + 3)) =
        (take && slotDifferences (tripleChanges i a b c) (endSecond w side) (deadColumns (w + 3))) := by
    cases take
    · rw [show (if false then endSecond w side else zeroObservation : Observation (DoubleRowState (w + 3))) = zeroObservation
          from rfl, slotDifferences_zero]
      rfl
    · rfl
  have display (i : Fin (w + 1)) (a b c : DoubleColumn) :
      ((slotDifferences (tripleChanges i a b c) (interiorOneStepCombination coefs cells) (deadColumns (w + 3))) ^^
        ((left && slotDifferences (tripleChanges i a b c) (endSecond w false) (deadColumns (w + 3))) ^^
          (right && slotDifferences (tripleChanges i a b c) (endSecond w true) (deadColumns (w + 3))))) = false := by
    have zero := cancel i a b c
    simp only [cubicCoordinatesCombination, slotDifferences_add, addObservation, termDelta] at zero
    exact zero
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, bottom⟩ mem
    have zero := display i collisionOne (singleOrientation bottom) collisionTwo
    rw [endSecond_zero_on_orientation, endSecond_zero_on_orientation] at zero
    simp only [singleOrientation, interiorCombination_delta coefs i bottom cells noDuplicates, if_pos mem,
      Bool.and_false, Bool.false_xor, Bool.xor_false] at zero
    exact zero
  · have zero := display (endTriple w false) collisionTwo collisionOne collisionTwo
    simpa only [interiorCombination_zero_on_block, endSecond_block_probe,
      decide_eq_true (Eq.refl (endTriple w false)), decide_true, decide_eq_false (endTriple_ne w positive),
      Bool.and_true, Bool.and_false, Bool.false_xor, Bool.xor_false] using zero
  · have zero := display (endTriple w true) collisionTwo collisionOne collisionTwo
    simpa only [interiorCombination_zero_on_block, endSecond_block_probe,
      decide_eq_true (Eq.refl (endTriple w true)), decide_true, decide_eq_false (Ne.symm (endTriple_ne w positive)),
      Bool.and_true, Bool.and_false, Bool.false_xor, Bool.xor_false] using zero

theorem twoRow_cubic_lower_basis (w : Nat) (positive : 0 < w) :
    (doubleRowCoordinates (w + 1)).length + 2 = 2 * (w + 2) ∧
      ∀ (coefs : Fin (w + 1) × Bool → Bool) (left right : Bool),
      let f := cubicCoordinatesCombination coefs (doubleRowCoordinates (w + 1)) left right
      DoubleRowOrbit (w + 3) f ∧ SlotDegree 3 f ∧
        (SlotDegree 2 f → (∀ cell, coefs cell = false) ∧ left = false ∧ right = false) := by
  constructor
  · rw [doubleRowCoordinates_length]
    omega
  · intro coefs left right
    have inOrbit := cubicCoordinatesCombination_orbit_degree coefs (doubleRowCoordinates (w + 1)) left right
    refine ⟨inOrbit.1, inOrbit.2, fun low => ?_⟩
    have independent :=
      cubicCoordinates_independent_mod_two positive coefs _ (doubleRowCoordinates_distinct _) left right low
    exact ⟨fun cell => independent.1 cell (mem_doubleRowCoordinates cell), independent.2⟩

theorem threeColumn_cubic_pullback_outside_orbit (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∃ readout : Observation (InteriorBits 3 2), readout 0 = false ∧
      SlotDegree 3 (fun state => pullback (packedTwoRowStep rule 3) readout (packDoubleRow 3 state)) ∧
      ¬ SlotDegree 2 (fun state => pullback (packedTwoRowStep rule 3) readout (packDoubleRow 3 state)) ∧
      ¬ OrbitSpan (packedTwoRowStep rule 3) packedTwoRowCoord (pullback (packedTwoRowStep rule 3) readout) := by
  have same : packedTwoRowStep rule 3 = packedTwoRowStep life 3 := by
    rcases supported with rfl | rfl
    · rfl
    · exact packedTwoRowStep_same_rule _
  rw [same]
  let readout : Observation (InteriorBits 3 2) := fun board => decide (board = 11)
  refine ⟨readout, rfl, slotDegree_of_complete_support (List.finRange 3) mem_finRange _, ?_,
    TwoByThreeClosed.specific_next_outside_orbit⟩
  intro low
  let changes := tripleChanges (0 : Fin (0 + 1)) collisionTwo collisionOne collisionOne
  have zero := congrFun (slotDegree_annihilated low changes (tripleChanges_distinct _ _ _ _)
    (by decide : 2 < changes.length)) (deadColumns 3)
  have one : slotDifferences changes
      (fun state => pullback (packedTwoRowStep life 3) readout (packDoubleRow 3 state)) (deadColumns 3) = true := by
    decide +kernel
  rw [one] at zero
  contradiction

private theorem next_readout_zero_step (w : Nat)
    (onlyZero : ∀ state, packedTwoRowStep life w state = 0)
    (readout : Observation (InteriorBits w 2)) (vacuum : readout 0 = false) :
    OrbitSpan (packedTwoRowStep life w) packedTwoRowCoord (pullback (packedTwoRowStep life w) readout) := by
  have zero : pullback (packedTwoRowStep life w) readout = zeroObservation := by
    funext state
    simp [pullback, onlyZero, vacuum, zeroObservation]
  rw [zero]
  exact .zero

theorem next_readout_small_width (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (w : Nat) (small : w < 3) (readout : Observation (InteriorBits w 2)) (vacuum : readout 0 = false) :
    OrbitSpan (packedTwoRowStep rule w) packedTwoRowCoord (pullback (packedTwoRowStep rule w) readout) := by
  have same : packedTwoRowStep rule w = packedTwoRowStep life w := by
    rcases supported with rfl | rfl
    · rfl
    · exact packedTwoRowStep_same_rule _
  rw [same]
  rcases (show w = 0 ∨ w = 1 ∨ w = 2 by omega) with rfl | rfl | rfl
  · exact next_readout_zero_step 0 (by decide +kernel) readout vacuum
  · exact next_readout_zero_step 1 (by decide +kernel) readout vacuum
  · have possible : ∀ state : InteriorBits 2 2,
        packedTwoRowStep life 2 state = 0 ∨ packedTwoRowStep life 2 state = 15 := by decide +kernel
    cases full : readout 15
    · have zero : pullback (packedTwoRowStep life 2) readout = zeroObservation := by
        funext state
        rcases possible state with empty | filled
        · simpa only [pullback, empty, zeroObservation] using vacuum
        · simpa only [pullback, filled, zeroObservation] using full
      rw [zero]
      exact .zero
    · have coordinate : pullback (packedTwoRowStep life 2) readout =
          coordAt (packedTwoRowStep life 2) (packedTwoRowCoord 0) 1 := by
        funext state
        rcases possible state with empty | filled
        · simpa only [coordAt, pullback, empty] using vacuum
        · simpa only [coordAt, pullback, filled] using full
      rw [coordinate]
      exact .generator ⟨0, 1, rfl⟩

end CVLab
