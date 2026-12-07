import CVLab.PeriodicSeventhSeam
import CVLab.PeriodicSixthPiece

namespace CVLab.PeriodicColumns

def SeventhColumn.blank : SeventhColumn := ⟨SixthColumn.blank,false⟩

theorem seventh_column_hole (high : Bool) (row : Int → Bool) (x : Int) (hole : row x = false)
    (age : Nat) (late : seventhHoleSettled high ≤ age) :
    (seventhReplay (planarRule high) row age).column x = SeventhColumn.blank := by
  have sixth : (sixthReplay (planarRule high) row age).column x = SixthColumn.blank := by
    cases high
    · have nine : 9 ≤ age := late
      have empty : (sixthReplay (planarRule false) row age).2 x = false :=
        sixth_life_hole_after_eight row x hole age nine
      simp only [SixthRows.column,sixth_prefix,fifth_column_hole false row x hole age,
        if_neg (by omega : age ≠ 5),empty]
      rfl
    · exact sixth_hole_column true row x hole age (by have h : 11 ≤ age := late; omega)
  unfold SeventhRows.column
  rw [seventh_prefix,sixth,seventh_hole_settled high row x hole age late]
  rfl

/-- Column snapshots are ordinary finite values. Their decoders are
total, and advancing two saved clocks is associative. -/
structure SeventhPiece (width : Nat) where
  high : Bool
  columns : Vector SeventhColumn width

def SeventhPiece.advance (piece : SeventhPiece width) (elapsed : Nat) : SeventhPiece width :=
  { piece with columns := iterate (stepColumnPiece (SeventhColumn.next (planarRule piece.high))
      SeventhColumn.blank) elapsed piece.columns }

theorem SeventhPiece.advance_add (piece : SeventhPiece width) (first second : Nat) :
    (piece.advance first).advance second = piece.advance (first+second) := by
  simp only [SeventhPiece.advance,iterate_split]

private def seventhSnapshot (high : Bool) (row : Int → Bool) (a : Int) (width : Nat) :
    SeventhPiece width :=
  let clock := seventhHoleSettled high
  ⟨high,runColumnWindow (SeventhColumn.next (planarRule high)) width clock
    (Vector.ofFn fun i => ⟨⟨FifthColumn.seed (row (a-clock+i.val)),false⟩,false⟩)⟩

/-- Install a cut only when both required seed guards are dead. The
accepted snapshot retains no reference to either side of the seed. -/
def compileSeventhPiece (high : Bool) (row : Int → Bool) (a : Int) (width : Nat) :
    Option (SeventhPiece width) :=
  if row (a-1) || row (a+width) then none
  else some (seventhSnapshot high row a width)

theorem compileSeventhPiece_exists (high : Bool) (row : Int → Bool) (a : Int) (width : Nat) :
    (∃ piece, compileSeventhPiece high row a width = some piece) ↔
      row (a-1) = false ∧ row (a+width) = false := by
  cases left : row (a-1) <;> cases right : row (a+width) <;>
    simp [compileSeventhPiece,left,right]

theorem compileSeventhPiece_congr (high : Bool) (row other : Int → Bool) (a : Int) (width : Nat)
    (agree : ∀ x, a-seventhHoleSettled high ≤ x → x < a+width+seventhHoleSettled high →
      row x = other x) :
    compileSeventhPiece high row a width = compileSeventhPiece high other a width := by
  let clock := seventhHoleSettled high
  have positive : 1 ≤ clock := by cases high <;> decide
  have equal : seventhSnapshot high row a width = seventhSnapshot high other a width := by
    unfold seventhSnapshot
    change SeventhPiece.mk high (runColumnWindow _ width clock _) =
      SeventhPiece.mk high (runColumnWindow _ width clock _)
    apply congrArg (SeventhPiece.mk high)
    apply congrArg (runColumnWindow (SeventhColumn.next (planarRule high)) width clock)
    apply Vector.ext
    intro i fits
    simp only [Vector.getElem_ofFn]
    exact congrArg (fun bit => SeventhColumn.mk (SixthColumn.mk (FifthColumn.seed bit) false) false)
      (agree (a-clock+i) (by omega) (by omega))
  simp only [compileSeventhPiece,agree (a-1) (by omega) (by omega),
    agree (a+width) (by omega) (by omega),equal]

theorem SeventhPiece.advance_exact (high : Bool) (row : Int → Bool) (a : Int) (width elapsed : Nat)
    (piece : SeventhPiece width) (accepted : compileSeventhPiece high row a width = some piece) :
    (piece.advance elapsed).columns =
      cropColumnPiece SeventhRows.column
        (seventhReplay (planarRule high) row (seventhHoleSettled high+elapsed)) a width := by
  let clock := seventhHoleSettled high
  let rule := planarRule high
  have guards := (compileSeventhPiece_exists high row a width).mp ⟨piece,accepted⟩
  have accept : seventhSnapshot high row a width = piece := by
    simpa only [compileSeventhPiece,guards.1,guards.2,Bool.false_or,Bool.false_eq_true,if_false,
      Option.some.injEq] using accepted
  subst piece
  have snapshot : (seventhSnapshot high row a width).columns =
      cropColumnPiece SeventhRows.column (seventhReplay rule row clock) a width :=
    runColumnWindow_exact (seventhTick rule) SeventhRows.column (SeventhColumn.next rule)
      (seventhTick_column rule) width clock (seventhSeed row) a
  have state (n : Nat) : iterate (seventhTick rule) n (seventhReplay rule row clock) =
      seventhReplay rule row (clock+n) := (iterate_split _ clock n _).symm
  change iterate (stepColumnPiece (SeventhColumn.next rule) SeventhColumn.blank) elapsed
    (seventhSnapshot high row a width).columns = _
  rw [snapshot,iterateColumnPiece_exact (seventhTick rule) _ _ _ (seventhTick_column rule),state]
  · intro n
    rw [state]
    exact seventh_column_hole high row (a-1) guards.1 (clock+n) (by dsimp [clock]; omega)
  · intro n
    rw [state]
    exact seventh_column_hole high row (a+width) guards.2 (clock+n) (by dsimp [clock]; omega)

theorem SeventhPiece.read_planar (high : Bool) (row : Int → Bool) (a origin : Int) (width elapsed : Nat)
    (piece : SeventhPiece width) (accepted : compileSeventhPiece high row a width = some piece) (i : Fin width) :
    ((piece.advance elapsed).columns[i.val]).seventh =
      evolve (planarRule high) (seventhHoleSettled high+elapsed) (rowSeed origin row)
        (a+i.val,origin-((seventhHoleSettled high+elapsed : Nat) : Int)+6) := by
  rw [SeventhPiece.advance_exact high row a width elapsed piece accepted]
  simpa only [cropColumnPiece,Vector.getElem_ofFn,SeventhRows.column] using
    seventh_exact (planarRule high) (ruleChoice high) row origin (seventhHoleSettled high+elapsed) (a+i.val)

end CVLab.PeriodicColumns
