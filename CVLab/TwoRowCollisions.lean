import CVLab.TwoRowLowDegree

namespace CVLab

def columnWord (columns : List DoubleColumn) (x : Int) : DoubleColumn :=
  if 0 ≤ x then columns[x.toNat]?.getD (false, false) else (false, false)

theorem columnWord_outside (columns : List DoubleColumn) (x : Int)
    (outside : x < 0 ∨ (columns.length : Int) ≤ x) : columnWord columns x = (false, false) := by
  rcases outside with low | high
  · exact if_neg (by omega)
  · have beyond : columns.length ≤ x.toNat := by omega
    simp [columnWord, List.getElem?_eq_none beyond, show 0 ≤ x by omega]

def columnWordAdvance (columns : List DoubleColumn) (x : Int) : DoubleColumn :=
  stepDoubleColumn (columnTotal (columnWord columns) x) (columnWord columns x)

private theorem columnWordAdvance_outside (columns : List DoubleColumn) (x : Int)
    (outside : x < -1 ∨ (columns.length : Int) < x) :
    columnWordAdvance columns x = (false, false) := by
  have previous := columnWord_outside columns (x - 1) (by omega)
  have here := columnWord_outside columns x (by omega)
  have next := columnWord_outside columns (x + 1) (by omega)
  simp only [columnWordAdvance, columnTotal, previous, here, next]
  rfl

private theorem finite_collision (first second : List DoubleColumn) (equalLength : first.length = second.length)
    (inside : ∀ i : Fin (first.length + 2),
      columnWordAdvance first ((i.val : Int) - 1) = columnWordAdvance second ((i.val : Int) - 1)) :
    ∀ x : Int, columnWordAdvance first x = columnWordAdvance second x := by
  intro x
  by_cases see : -1 ≤ x ∧ x ≤ (first.length : Int)
  · let i : Fin (first.length + 2) := ⟨(x + 1).toNat, by omega⟩
    have point : (i.val : Int) - 1 = x := by dsimp [i]; omega
    simpa only [point] using inside i
  · rw [columnWordAdvance_outside first x (by omega), columnWordAdvance_outside second x (by omega)]

def placeColumnWord (width offset : Nat) (columns : List DoubleColumn) : DoubleRowState width :=
  fun i => columnWord columns ((i.val : Int) - offset)

theorem extend_placeColumnWord (width offset : Nat) (columns : List DoubleColumn)
    (fits : offset + columns.length ≤ width) (x : Int) :
    extendColumns width (placeColumnWord width offset columns) x = columnWord columns (x - offset) := by
  by_cases onBoard : 0 ≤ x ∧ x < (width : Int)
  · have cast : (x.toNat : Int) = x := Int.toNat_of_nonneg onBoard.1
    simp only [extendColumns, dif_pos onBoard, placeColumnWord, cast]
  · rw [extendColumns, dif_neg onBoard, columnWord_outside columns _]
    omega

theorem placeColumnWord_step (width offset : Nat) (columns : List DoubleColumn)
    (fits : offset + columns.length ≤ width) (i : Fin width) :
    twoRowStep width (placeColumnWord width offset columns) i = columnWordAdvance columns ((i.val : Int) - offset) := by
  simp only [twoRowStep, columnWordAdvance, columnTotal, extend_placeColumnWord width offset columns fits]
  rw [show (i.val : Int) - 1 - offset = (i.val : Int) - offset - 1 by omega,
    show (i.val : Int) + 1 - offset = (i.val : Int) - offset + 1 by omega]
  rfl

def collisionZero : DoubleColumn := (false, false)
def collisionOne : DoubleColumn := (true, false)
def collisionTwo : DoubleColumn := (true, true)

def adjacentCollisionA : List DoubleColumn := [collisionZero, collisionOne, collisionTwo, collisionZero]
def adjacentCollisionB : List DoubleColumn := [collisionOne, collisionOne, collisionOne, collisionOne]
def gapCollisionA : List DoubleColumn := [collisionOne, collisionZero, collisionTwo]
def gapCollisionB : List DoubleColumn := [collisionOne, collisionOne, collisionOne]

private theorem place_collision (width offset : Nat) (a b : List DoubleColumn)
    (fitsA : offset + a.length ≤ width) (fitsB : offset + b.length ≤ width)
    (same : ∀ x : Int, columnWordAdvance a x = columnWordAdvance b x) :
    twoRowStep width (placeColumnWord width offset a) = twoRowStep width (placeColumnWord width offset b) := by
  funext i
  rw [placeColumnWord_step _ _ _ fitsA, placeColumnWord_step _ _ _ fitsB, same]

theorem adjacent_word_collision (width offset : Nat) (fits : offset + 4 ≤ width) :
    twoRowStep width (placeColumnWord width offset adjacentCollisionA) =
      twoRowStep width (placeColumnWord width offset adjacentCollisionB) := by
  apply place_collision width offset adjacentCollisionA adjacentCollisionB fits fits
  apply finite_collision _ _ (by decide)
  decide +kernel

theorem gap_word_collision (width offset : Nat) (fits : offset + 3 ≤ width) :
    twoRowStep width (placeColumnWord width offset gapCollisionA) =
      twoRowStep width (placeColumnWord width offset gapCollisionB) := by
  apply place_collision width offset gapCollisionA gapCollisionB fits fits
  apply finite_collision _ _ (by decide)
  decide +kernel

theorem adjacent_word_same_future (width offset : Nat) (fits : offset + 4 ≤ width)
    (f : Observation (DoubleRowState width)) (future : DoubleRowFuture width f) :
    f (placeColumnWord width offset adjacentCollisionA) = f (placeColumnWord width offset adjacentCollisionB) :=
  doubleRowFuture_equal_after_step future _ _ (adjacent_word_collision width offset fits)

theorem gap_word_same_future (width offset : Nat) (fits : offset + 3 ≤ width)
    (f : Observation (DoubleRowState width)) (future : DoubleRowFuture width f) :
    f (placeColumnWord width offset gapCollisionA) = f (placeColumnWord width offset gapCollisionB) :=
  doubleRowFuture_equal_after_step future _ _ (gap_word_collision width offset fits)

def adjacentPairResult (a b : DoubleColumn) : List DoubleColumn :=
  let next := if 3 ≤ columnPopulation a + columnPopulation b then collisionTwo else collisionZero
  [next, next]

def gapPairResult (a b : DoubleColumn) : List DoubleColumn :=
  [collisionZero, if columnPopulation a + columnPopulation b = 3 then collisionTwo else collisionZero,
    collisionZero]

private theorem wordAdvance_matches (first result : List DoubleColumn) (equalLength : first.length = result.length)
    (inside : ∀ i : Fin (first.length + 2),
      columnWordAdvance first ((i.val : Int) - 1) = columnWord result ((i.val : Int) - 1)) :
    ∀ x : Int, columnWordAdvance first x = columnWord result x := by
  intro x
  by_cases see : -1 ≤ x ∧ x ≤ (first.length : Int)
  · let i : Fin (first.length + 2) := ⟨(x + 1).toNat, by omega⟩
    have point : (i.val : Int) - 1 = x := by dsimp [i]; omega
    simpa only [point] using inside i
  · rw [columnWordAdvance_outside first x (by omega), columnWord_outside result x (by omega)]

theorem adjacentPair_step (width offset : Nat) (fits : offset + 2 ≤ width) (a b : DoubleColumn) :
    twoRowStep width (placeColumnWord width offset [a,b]) =
      placeColumnWord width offset (adjacentPairResult a b) := by
  have formula : ∀ p q : Bool, ∀ r s : Bool, ∀ i : Fin 4,
      columnWordAdvance [(p,q),(r,s)] ((i.val : Int) - 1) =
        columnWord (adjacentPairResult (p,q) (r,s)) ((i.val : Int) - 1) := by decide +kernel
  funext i
  rw [placeColumnWord_step width offset [a,b] fits]
  exact wordAdvance_matches [a,b] (adjacentPairResult a b) rfl (formula a.1 a.2 b.1 b.2) _

theorem gapPair_step (width offset : Nat) (fits : offset + 3 ≤ width) (a b : DoubleColumn) :
    twoRowStep width (placeColumnWord width offset [a,collisionZero,b]) =
      placeColumnWord width offset (gapPairResult a b) := by
  have formula : ∀ p q : Bool, ∀ r s : Bool, ∀ i : Fin 5,
      columnWordAdvance [(p,q),collisionZero,(r,s)] ((i.val : Int) - 1) =
        columnWord (gapPairResult (p,q) (r,s)) ((i.val : Int) - 1) := by decide +kernel
  funext i
  rw [placeColumnWord_step width offset [a,collisionZero,b] fits]
  exact wordAdvance_matches [a,collisionZero,b] (gapPairResult a b) rfl (formula a.1 a.2 b.1 b.2) _

end CVLab
