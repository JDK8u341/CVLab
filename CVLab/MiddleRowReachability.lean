import CVLab.MiddleRowBirthPaths

namespace CVLab

/-- A finite column word with a stated origin and a constant value off its support. -/
def finiteRowWord (cells : List α) (origin : Int) (outside : α) (column : Int) : α :=
  if origin ≤ column then cells[(column-origin).toNat]?.getD outside else outside

private theorem finiteRowWord_padding (cells : List α) (origin : Int) (outside : α) (left right : Nat) :
    finiteRowWord (List.replicate left outside ++ cells ++ List.replicate right outside)
      (origin-left) outside = finiteRowWord cells origin outside := by
  rw [List.append_assoc]
  funext column
  by_cases afterOrigin : origin ≤ column
  · have afterPadding : origin - left ≤ column := by omega
    have idx : (column - (origin-left)).toNat = (column-origin).toNat + left := by omega
    simp only [finiteRowWord, if_pos afterPadding, if_pos afterOrigin, idx]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_replicate, Nat.add_sub_cancel]
    by_cases within : (column-origin).toNat < cells.length
    · rw [List.getElem?_append_left within]
    · have absent : cells[(column-origin).toNat]? = none := List.getElem?_eq_none (by omega)
      rw [List.getElem?_append_right (by omega), absent, List.getElem?_replicate]
      split <;> rfl
  · simp only [finiteRowWord, if_neg afterOrigin]
    by_cases afterPadding : origin - left ≤ column
    · rw [if_pos afterPadding, List.getElem?_append_left (by simp only [List.length_replicate]; omega),
        List.getElem?_replicate, if_pos (by omega)]
      rfl
    · rw [if_neg afterPadding]

private theorem finiteRowWord_dead (cells : List α) (origin column : Int) (outside : α)
    (far : column < origin ∨ origin + cells.length ≤ column) :
    finiteRowWord cells origin outside column = outside := by
  by_cases after : origin ≤ column
  · rw [finiteRowWord, if_pos after, List.getElem?_eq_none (by omega)]
    rfl
  · rw [finiteRowWord, if_neg after]

private theorem guardedMiddleLabels_length (word : List Bool) :
    (guardedMiddleLabels word).length = word.length + 4 := by
  change ([false,false] ++ word ++ [false,false]).length = _
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem guardedMiddleLabels_plane (word : List Bool) :
    finiteRowWord (guardedMiddleLabels word) (-2) false = finiteRowWord word 0 false :=
  finiteRowWord_padding word 0 false 2 2

private theorem MiddleBirthPath.amounts_length {start finish : MiddleBirthPair} {labels : List Bool}
    {amounts : List MiddleColumnHeight} (path : MiddleBirthPath start labels amounts finish) :
    amounts.length = labels.length := by
  induction path with
  | done => rfl
  | extend _ _ ih => simp only [List.length_cons, ih]

private theorem MiddleBirthPath.finish_columns {start finish : MiddleBirthPair} {labels : List Bool}
    {amounts : List MiddleColumnHeight} (path : MiddleBirthPath start labels amounts finish) :
    (start.1 :: start.2 :: amounts)[labels.length]? = some finish.1 ∧
      (start.1 :: start.2 :: amounts)[labels.length + 1]? = some finish.2 := by
  induction path with
  | done => exact ⟨rfl,rfl⟩
  | extend _ _ ih =>
    simpa only [List.length_cons, List.getElem?_cons_succ] using ih

private theorem MiddleBirthPath.edge_at {start finish : MiddleBirthPair} {labels : List Bool}
    {amounts : List MiddleColumnHeight} (path : MiddleBirthPath start labels amounts finish)
    {index : Nat} (inside : index < labels.length) :
    let heights := start.1 :: start.2 :: amounts
    middleBirthEdge (heights[index]?.getD 0) (heights[index+1]?.getD 0) (heights[index+2]?.getD 0)
      (labels[index]?.getD false) = true := by
  induction path generalizing index with
  | done => simp at inside
  | extend edge path ih =>
    cases index with
    | zero => exact edge
    | succ index =>
      exact ih (Nat.lt_of_succ_lt_succ inside)

private theorem guardedMiddleAmounts_zero (word : List Bool) {amounts : List MiddleColumnHeight}
    (path : MiddleBirthPath (0,0) (guardedMiddleLabels word) amounts (0,0)) (column : Int)
    (outside : column < -1 ∨ (word.length : Int) < column) :
    finiteRowWord (0 :: 0 :: amounts) (-3) (0 : MiddleColumnHeight) column = 0 := by
  by_cases inside : (-3 : Int) ≤ column
  · rw [finiteRowWord, if_pos inside]
    let index := (column-(-3)).toNat
    change (0 :: 0 :: amounts)[index]?.getD 0 = 0
    rcases outside with before | after
    · have small : index = 0 ∨ index = 1 := by dsimp [index]; omega
      rcases small with h | h <;> rw [h] <;> rfl
    · have length := guardedMiddleLabels_length word
      have beyond : (guardedMiddleLabels word).length ≤ index := by dsimp [index]; omega
      have endColumns := path.finish_columns
      have first : (0 :: 0 :: amounts)[(guardedMiddleLabels word).length]? = some 0 := endColumns.1
      have second : (0 :: 0 :: amounts)[(guardedMiddleLabels word).length+1]? = some 0 := endColumns.2
      by_cases atFirst : index = (guardedMiddleLabels word).length
      · rw [atFirst, first]
        rfl
      · by_cases atSecond : index = (guardedMiddleLabels word).length+1
        · rw [atSecond, second]
          rfl
        · have lengthAmounts := path.amounts_length
          have out : (0 :: 0 :: amounts).length ≤ index := by
            simp only [List.length_cons]
            omega
          rw [List.getElem?_eq_none out]
          rfl
  · rw [finiteRowWord, if_neg inside]

private theorem columnHeight_split (height : MiddleColumnHeight) :
    bit (decide (1 ≤ height.val)) + bit (decide (2 ≤ height.val)) = height.val :=
  (by decide : ∀ h : Fin 3, bit (decide (1 ≤ h.val)) + bit (decide (2 ≤ h.val)) = h.val) height

private def middleInputRows (amounts : List MiddleColumnHeight) : (Int → Bool) × (Int → Bool) :=
  let height := finiteRowWord (0 :: 0 :: amounts) (-3) (0 : MiddleColumnHeight)
  (fun x => decide (1 ≤ (height x).val), fun x => decide (2 ≤ (height x).val))

def synthGuardedMiddleRows (word : List Bool) : Option ((Int → Bool) × (Int → Bool)) :=
  (guardedMiddleSolve word).map middleInputRows

/-- Every finite binary middle row is born in one step from a pair of visible rows.
    The same pair realizes it in Life and HighLife and uses just one extra input column
    at either end. The middle row is correct on the entire plane. -/
theorem synthGuardedMiddleRows_correct (word : List Bool) :
    ∃ lower upper : Int → Bool, synthGuardedMiddleRows word = some (lower,upper) ∧
      (∀ x : Int, x < -1 ∨ (word.length : Int) < x → lower x = false ∧ upper x = false) ∧
      ∀ (rule : Rule), (rule = life ∨ rule = highLife) → ∀ x : Int,
        step rule (separatedRows lower upper) (x,1) = finiteRowWord word 0 false x := by
  obtain ⟨amounts,solved,path⟩ := guardedMiddleSolve_correct word
  let heights : List MiddleColumnHeight := 0 :: 0 :: amounts
  let height := finiteRowWord heights (-3) (0 : MiddleColumnHeight)
  let lower : Int → Bool := fun x => decide (1 ≤ (height x).val)
  let upper : Int → Bool := fun x => decide (2 ≤ (height x).val)
  have vanishes (x : Int) (outside : x < -1 ∨ (word.length : Int) < x) : height x = 0 :=
    guardedMiddleAmounts_zero word path x outside
  refine ⟨lower,upper,?_,?_,?_⟩
  · simp only [synthGuardedMiddleRows, solved, Option.map_some]
    rfl
  · intro x outside
    simp [lower, upper, vanishes x outside]
  · intro rule supported x
    have count (i : Int) : bit (lower i) + bit (upper i) = (height i).val := columnHeight_split (height i)
    rw [separatedRows_middle_step]
    dsimp only
    rw [count, count, count]
    by_cases within : (-2 : Int) ≤ x ∧ x ≤ (word.length : Int)+1
    · let idx := (x-(-2)).toNat
      have length := guardedMiddleLabels_length word
      have fits : idx < (guardedMiddleLabels word).length := by dsimp [idx]; omega
      have aligned (offset : Nat) :
          height (x-1+offset) = heights[idx+offset]?.getD 0 := by
        have nonneg : (-3 : Int) ≤ x-1+offset := by omega
        have location : (x-1+offset-(-3)).toNat = idx+offset := by dsimp [idx]; omega
        simp only [height, finiteRowWord, if_pos nonneg, location]
      have left : height (x-1) = heights[idx]?.getD 0 := by simpa using aligned 0
      have center : height x = heights[idx+1]?.getD 0 := by
        have here : x-1+((1 : Nat) : Int) = x := by omega
        simpa only [here] using aligned 1
      have right : height (x+1) = heights[idx+2]?.getD 0 := by
        have near : x-1+((2 : Nat) : Int) = x+1 := by omega
        simpa only [near] using aligned 2
      rw [left, center, right, ← guardedMiddleLabels_plane word, finiteRowWord, if_pos within.1]
      exact middleBirthEdge_plane rule supported _ _ _ _ (path.edge_at fits)
    · have far : x < -2 ∨ (word.length : Int)+1 < x := by omega
      rw [vanishes (x-1) (by omega), vanishes x (by omega), vanishes (x+1) (by omega),
        finiteRowWord_dead _ _ _ _ (by omega)]
      rcases supported with rfl | rfl <;> decide

theorem guardedMiddle_reachable (word : List Bool) :
    ∃ lower upper : Int → Bool,
      (∀ x : Int, x < -1 ∨ (word.length : Int) < x → lower x = false ∧ upper x = false) ∧
      ∀ (rule : Rule), (rule = life ∨ rule = highLife) → ∀ x : Int,
        step rule (separatedRows lower upper) (x,1) = finiteRowWord word 0 false x := by
  obtain ⟨lower,upper,_,supported,replayed⟩ := synthGuardedMiddleRows_correct word
  exact ⟨lower,upper,supported,replayed⟩

private theorem finiteRowWord_mask {width : Nat} (state : MiddleRowState width) :
    finiteRowWord (List.ofFn fun i : Fin width => state.val.testBit i.val) 0 false = readBits state.val := by
  funext x
  by_cases nonneg : 0 ≤ x
  · simp only [finiteRowWord, readBits, if_pos nonneg, Int.sub_zero, List.getElem?_ofFn]
    by_cases within : x.toNat < width
    · rw [dif_pos within]
      rfl
    · rw [dif_neg within]
      have bigger : 2^width ≤ 2^x.toNat :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le state.isLt bigger)]
      rfl
  · simp [finiteRowWord, readBits, nonneg]

/-- All 2^width interface states in the exact one-step code are physically reachable as
    middle rows. The visible rows at the next step may be correlated with the reached state. -/
theorem middleRowState_reachable {width : Nat} (state : MiddleRowState width) :
    ∃ lower upper : Int → Bool,
      (∀ x : Int, x < -1 ∨ (width : Int) < x → lower x = false ∧ upper x = false) ∧
      ∀ (rule : Rule), (rule = life ∨ rule = highLife) → ∀ x : Int,
        step rule (separatedRows lower upper) (x,1) = readBits state.val x := by
  let word := List.ofFn fun i : Fin width => state.val.testBit i.val
  obtain ⟨lower,upper,within,replayed⟩ := guardedMiddle_reachable word
  refine ⟨lower,upper,?_,?_⟩
  · simpa [word] using within
  · intro rule supported x
    rw [replayed rule supported x]
    exact congrFun (finiteRowWord_mask state) x

/-- With no input padding, a target consisting of a single born site is impossible. -/
theorem middle_single_needs_padding (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (lower upper : Int → Bool) (outside : ∀ x ≠ 0, lower x = false ∧ upper x = false) :
    step rule (separatedRows lower upper) (0,1) = false := by
  rw [separatedRows_middle_step]
  have west := outside (-1) (by decide)
  have east := outside 1 (by decide)
  simp only [Int.zero_sub, Int.zero_add, west.1, west.2, east.1, east.2, bit, Bool.false_eq_true,
    if_false, Nat.zero_add, Nat.add_zero]
  generalize lower 0 = a
  generalize upper 0 = b
  rcases supported with rfl | rfl <;> cases a <;> cases b <;> decide

end CVLab
