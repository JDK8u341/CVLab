import CVLab.WindowPreimage

namespace CVLab

/-- A finite column word with a stated origin and a constant value off its support. -/
def finiteRowWord (cells : List α) (origin : Int) (outside : α) (column : Int) : α :=
  if origin ≤ column then cells[(column-origin).toNat]?.getD outside else outside

theorem finiteRowWord_padding (cells : List α) (origin : Int) (outside : α) (left right : Nat) :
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

private theorem guardedWindowWord_length (word : List Bool) :
    (guardedWindowWord word).length = word.length + 4 := by
  change ([false,false] ++ word ++ [false,false]).length = _
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem guardedWindowWord_plane (word : List Bool) :
    finiteRowWord (guardedWindowWord word) (-2) false = finiteRowWord word 0 false :=
  finiteRowWord_padding word 0 false 2 2

theorem guardedWindowColumns_support {columns : Nat} {accepts : ColumnWindowConstraint columns}
    (blank : Fin columns) (word : List Bool) {amounts : List (Fin columns)}
    (path : WindowPath accepts (blank,blank) (guardedWindowWord word) amounts (blank,blank)) (column : Int)
    (outside : column < -1 ∨ (word.length : Int) < column) :
    finiteRowWord (blank :: blank :: amounts) (-3) blank column = blank := by
  by_cases inside : (-3 : Int) ≤ column
  · rw [finiteRowWord, if_pos inside]
    let index := (column-(-3)).toNat
    change (blank :: blank :: amounts)[index]?.getD blank = blank
    rcases outside with before | after
    · have small : index = 0 ∨ index = 1 := by dsimp [index]; omega
      rcases small with h | h <;> rw [h] <;> rfl
    · have length := guardedWindowWord_length word
      have beyond : (guardedWindowWord word).length ≤ index := by dsimp [index]; omega
      have endColumns := path.finish_columns
      have first : (blank :: blank :: amounts)[(guardedWindowWord word).length]? = some blank := endColumns.1
      have second : (blank :: blank :: amounts)[(guardedWindowWord word).length+1]? = some blank := endColumns.2
      by_cases atFirst : index = (guardedWindowWord word).length
      · rw [atFirst, first]
        rfl
      · by_cases atSecond : index = (guardedWindowWord word).length+1
        · rw [atSecond, second]
          rfl
        · have lengthAmounts := path.amounts_length
          have out : (blank :: blank :: amounts).length ≤ index := by
            simp only [List.length_cons]
            omega
          rw [List.getElem?_eq_none out]
          rfl
  · rw [finiteRowWord, if_neg inside]

/-- The formal path reads the whole integer line, including outside its finitely supported columns. -/
theorem guardedWindowColumns_exact {columns : Nat} {accepts : ColumnWindowConstraint columns}
    (blank : Fin columns) (quiet : accepts blank blank blank false = true)
    (word : List Bool) {amounts : List (Fin columns)}
    (path : WindowPath accepts (blank,blank) (guardedWindowWord word) amounts (blank,blank)) (x : Int) :
    let row := finiteRowWord (blank :: blank :: amounts) (-3) blank
    accepts (row (x-1)) (row x) (row (x+1)) (finiteRowWord word 0 false x) = true := by
  let heights := blank :: blank :: amounts
  let row := finiteRowWord heights (-3) blank
  change accepts (row (x-1)) (row x) (row (x+1)) (finiteRowWord word 0 false x) = true
  by_cases within : (-2 : Int) ≤ x ∧ x ≤ (word.length : Int)+1
  · let idx := (x-(-2)).toNat
    have length := guardedWindowWord_length word
    have fits : idx < (guardedWindowWord word).length := by dsimp [idx]; omega
    have aligned (offset : Nat) :
        row (x-1+offset) = heights[idx+offset]?.getD blank := by
      have nonneg : (-3 : Int) ≤ x-1+offset := by omega
      have location : (x-1+offset-(-3)).toNat = idx+offset := by dsimp [idx]; omega
      simp only [row, finiteRowWord, if_pos nonneg, location]
    have left : row (x-1) = heights[idx]?.getD blank := by simpa using aligned 0
    have center : row x = heights[idx+1]?.getD blank := by
      have here : x-1+((1 : Nat) : Int) = x := by omega
      simpa only [here] using aligned 1
    have right : row (x+1) = heights[idx+2]?.getD blank := by
      have near : x-1+((2 : Nat) : Int) = x+1 := by omega
      simpa only [near] using aligned 2
    rw [left, center, right, ← guardedWindowWord_plane word, finiteRowWord, if_pos within.1]
    exact path.edge_at blank fits
  · have far : x < -2 ∨ (word.length : Int)+1 < x := by omega
    have empty (i : Int) (outside : i < -1 ∨ (word.length : Int) < i) : row i = blank :=
      guardedWindowColumns_support blank word path i outside
    rwa [empty (x-1) (by omega), empty x (by omega), empty (x+1) (by omega),
      finiteRowWord_dead _ _ _ _ (by omega)]

end CVLab
