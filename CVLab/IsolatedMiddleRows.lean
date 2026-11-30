import CVLab.MiddleRowInterface
import CVLab.GuardedRowWindows

namespace CVLab

abbrev BinaryRowPairColumn := Fin 4

private def pairColumnLower (column : BinaryRowPairColumn) : Bool := column.val.testBit 0
private def pairColumnUpper (column : BinaryRowPairColumn) : Bool := column.val.testBit 1

private def pairColumnCount (column : BinaryRowPairColumn) : Nat :=
  bit (pairColumnLower column) + bit (pairColumnUpper column)

def rowLiveTriple (a b c : Bool) : Bool := a && b && c

/-- A shared-row birth is allowed only when neither source row can survive or
    produce a birth on its outward side. -/
def isolatedMiddleEdge (a b c : BinaryRowPairColumn) (label : Bool) : Bool :=
  !(rowLiveTriple (pairColumnLower a) (pairColumnLower b) (pairColumnLower c)) &&
    !(rowLiveTriple (pairColumnUpper a) (pairColumnUpper b) (pairColumnUpper c)) &&
    ((pairColumnCount a + pairColumnCount b + pairColumnCount c == 3) == label)

private theorem isolatedEdge_sound (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : BinaryRowPairColumn) (label : Bool) (accepted : isolatedMiddleEdge a b c label = true) :
    rule false (pairColumnCount a + pairColumnCount b + pairColumnCount c) = label ∧
      rowLiveTriple (pairColumnLower a) (pairColumnLower b) (pairColumnLower c) = false ∧
      rowLiveTriple (pairColumnUpper a) (pairColumnUpper b) (pairColumnUpper c) = false := by
  have checked (r : Rule) (identity : r = life ∨ r = highLife) :
      ∀ (a b c : Fin 4) (label : Bool), isolatedMiddleEdge a b c label = true →
        r false (pairColumnCount a + pairColumnCount b + pairColumnCount c) = label ∧
          rowLiveTriple (pairColumnLower a) (pairColumnLower b) (pairColumnLower c) = false ∧
          rowLiveTriple (pairColumnUpper a) (pairColumnUpper b) (pairColumnUpper c) = false := by
    rcases identity with rfl | rfl <;> decide +kernel
  exact checked rule supported a b c label accepted

private def isolatedMiddlePools : List (List (WindowPair 4)) :=
  [6014,8190,27615,28398,28670,28671,30590,31711,32494,32752,32758,
    32760,32766,32767,38783,40959,64479,65520,65527,65529,65535].map (windowMaskPairs 4)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
private theorem isolatedMiddlePools_verified :
    windowPoolsCheck isolatedMiddleEdge 0 isolatedMiddlePools = true := by decide +kernel

theorem rowTriple_dynamics (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : Bool) :
    rule b (bit a + bit c) = rowLiveTriple a b c ∧
      rule false (bit a + bit b + bit c) = rowLiveTriple a b c := by
  rcases supported with rfl | rfl <;> cases a <;> cases b <;> cases c <;> decide

/-- Under two-row initial support, a dead public snapshot forces every other row
    outside the shared one to be dead as well. -/
theorem quietVisibleRows_isolate (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (lower upper : Int → Bool)
    (public : ∀ x, step rule (separatedRows lower upper) (x,0) = false ∧
      step rule (separatedRows lower upper) (x,2) = false) :
    step rule (separatedRows lower upper) =
      middleRows (fun _ => false) (fun x => step rule (separatedRows lower upper) (x,1)) (fun _ => false) := by
  funext p
  rcases p with ⟨x,y⟩
  have left := (public x).1
  have right := (public x).2
  rw [separatedRows_lower_step, (rowTriple_dynamics rule supported ..).1] at left
  rw [separatedRows_upper_step, (rowTriple_dynamics rule supported ..).1] at right
  have layers : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y < -1 ∨ 3 < y := by omega
  rcases layers with rfl | rfl | rfl | rfl | rfl | far
  · rw [separatedRows_below_step, (rowTriple_dynamics rule supported ..).2, left]
    rfl
  · exact (public x).1
  · rfl
  · exact (public x).2
  · rw [separatedRows_above_step, (rowTriple_dynamics rule supported ..).2, right]
    rfl
  · rw [separatedRows_offBand_step rule lower upper (x,y) far]
    have outside : y ≠ 0 ∧ y ≠ 1 ∧ y ≠ 2 := by omega
    simp only [middleRows, outside.1, outside.2.1, outside.2.2, if_false]
    rcases supported with rfl | rfl <;> decide

def isolatedMiddleTarget (word : List Bool) : Config :=
  fun p => if p.2 = 1 then finiteRowWord word 0 false p.1 else false

private def columnsToRows (amounts : List BinaryRowPairColumn) : (Int → Bool) × (Int → Bool) :=
  let columns := finiteRowWord (0 :: 0 :: amounts) (-3) (0 : BinaryRowPairColumn)
  (fun x => pairColumnLower (columns x), fun x => pairColumnUpper (columns x))

def synthIsolatedMiddleRows (word : List Bool) : Option ((Int → Bool) × (Int → Bool)) :=
  (guardedWindowSolve isolatedMiddleEdge 0 word).map columnsToRows

/-- All supported binary rows can be produced with every other site dead after one step.
    The synthesis is common to Conway Life and HighLife. -/
theorem synthIsolatedMiddleRows_correct (word : List Bool) :
    ∃ lower upper : Int → Bool, synthIsolatedMiddleRows word = some (lower,upper) ∧
      (∀ x : Int, x < -1 ∨ (word.length : Int) < x → lower x = false ∧ upper x = false) ∧
      ∀ (rule : Rule), (rule = life ∨ rule = highLife) →
        step rule (separatedRows lower upper) = isolatedMiddleTarget word := by
  obtain ⟨amounts,synthesized,path⟩ := guardedWindowSolve_correct isolatedMiddleEdge 0 isolatedMiddlePools_verified word
  let columns := finiteRowWord (0 :: 0 :: amounts) (-3) (0 : BinaryRowPairColumn)
  let lower := fun x => pairColumnLower (columns x)
  let upper := fun x => pairColumnUpper (columns x)
  refine ⟨lower,upper,?_,?_,?_⟩
  · simp only [synthIsolatedMiddleRows, synthesized, Option.map_some]
    rfl
  · intro x outside
    have zero : columns x = 0 := guardedWindowColumns_support 0 word path x outside
    change pairColumnLower (columns x) = false ∧ pairColumnUpper (columns x) = false
    rw [zero]
    decide
  · intro rule supported
    funext p
    rcases p with ⟨x,y⟩
    have edge := guardedWindowColumns_exact 0 (by decide) word path x
    have facts := isolatedEdge_sound rule supported (columns (x-1)) (columns x) (columns (x+1))
      (finiteRowWord word 0 false x) edge
    have lowerQuiet : rowLiveTriple (lower (x-1)) (lower x) (lower (x+1)) = false := facts.2.1
    have upperQuiet : rowLiveTriple (upper (x-1)) (upper x) (upper (x+1)) = false := facts.2.2
    have layers : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y < -1 ∨ 3 < y := by omega
    rcases layers with rfl | rfl | rfl | rfl | rfl | far
    · rw [separatedRows_below_step, (rowTriple_dynamics rule supported ..).2, lowerQuiet]
      rfl
    · rw [separatedRows_lower_step, (rowTriple_dynamics rule supported ..).1, lowerQuiet]
      rfl
    · rw [separatedRows_middle_step]
      exact facts.1
    · rw [separatedRows_upper_step, (rowTriple_dynamics rule supported ..).1, upperQuiet]
      rfl
    · rw [separatedRows_above_step, (rowTriple_dynamics rule supported ..).2, upperQuiet]
      rfl
    · rw [separatedRows_offBand_step rule lower upper (x,y) far]
      have outside : y ≠ 1 := by omega
      simp only [isolatedMiddleTarget, outside, if_false]
      rcases supported with rfl | rfl <;> decide

end CVLab
