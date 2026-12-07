import CVLab.PeriodicEighthSeam
import CVLab.PeriodicSeventhPiece

namespace CVLab.PeriodicColumns

def EighthColumn.blank : EighthColumn := ⟨SeventhColumn.blank,false⟩

theorem eighth_column_hole (high : Bool) (row : Int → Bool) (x : Int) (hole : row x = false)
    (age : Nat) (late : eighthHoleSettled high ≤ age) :
    (eighthReplay (planarRule high) row age).column x = EighthColumn.blank := by
  have earlier : seventhHoleSettled high ≤ eighthHoleSettled high := by cases high <;> decide
  unfold EighthRows.column
  rw [eighth_prefix,seventh_column_hole high row x hole age (Nat.le_trans earlier late),
    eighth_hole_settled high row x hole age late]
  rfl

/-- Column snapshots are ordinary finite values. Their decoders are
total, and advancing two saved clocks is associative. -/
structure EighthPiece (width : Nat) where
  high : Bool
  columns : Vector EighthColumn width

def EighthPiece.advance (piece : EighthPiece width) (elapsed : Nat) : EighthPiece width :=
  { piece with columns := iterate (stepColumnPiece (EighthColumn.next (planarRule piece.high))
      EighthColumn.blank) elapsed piece.columns }

theorem EighthPiece.advance_add (piece : EighthPiece width) (first second : Nat) :
    (piece.advance first).advance second = piece.advance (first+second) := by
  simp only [EighthPiece.advance,iterate_split]

private def eighthSnapshot (high : Bool) (row : Int → Bool) (a : Int) (width : Nat) :
    EighthPiece width :=
  let clock := eighthHoleSettled high
  ⟨high,runColumnWindow (EighthColumn.next (planarRule high)) width clock
    (Vector.ofFn fun i => ⟨⟨⟨FifthColumn.seed (row (a-clock+i.val)),false⟩,false⟩,false⟩)⟩

/-- Install a cut only when both required seed guards are dead. The
accepted snapshot retains no reference to either side of the seed. -/
def compileEighthPiece (high : Bool) (row : Int → Bool) (a : Int) (width : Nat) :
    Option (EighthPiece width) :=
  if row (a-1) || row (a+width) then none
  else some (eighthSnapshot high row a width)

theorem compileEighthPiece_exists (high : Bool) (row : Int → Bool) (a : Int) (width : Nat) :
    (∃ piece, compileEighthPiece high row a width = some piece) ↔
      row (a-1) = false ∧ row (a+width) = false := by
  cases left : row (a-1) <;> cases right : row (a+width) <;>
    simp [compileEighthPiece,left,right]

theorem compileEighthPiece_congr (high : Bool) (row other : Int → Bool) (a : Int) (width : Nat)
    (agree : ∀ x, a-eighthHoleSettled high ≤ x → x < a+width+eighthHoleSettled high →
      row x = other x) :
    compileEighthPiece high row a width = compileEighthPiece high other a width := by
  let clock := eighthHoleSettled high
  have positive : 1 ≤ clock := by cases high <;> decide
  have equal : eighthSnapshot high row a width = eighthSnapshot high other a width := by
    unfold eighthSnapshot
    change EighthPiece.mk high (runColumnWindow _ width clock _) =
      EighthPiece.mk high (runColumnWindow _ width clock _)
    apply congrArg (EighthPiece.mk high)
    apply congrArg (runColumnWindow (EighthColumn.next (planarRule high)) width clock)
    apply Vector.ext
    intro i fits
    simp only [Vector.getElem_ofFn]
    exact congrArg (fun bit => EighthColumn.mk (SeventhColumn.mk (SixthColumn.mk (FifthColumn.seed bit) false) false) false)
      (agree (a-clock+i) (by omega) (by omega))
  simp only [compileEighthPiece,agree (a-1) (by omega) (by omega),
    agree (a+width) (by omega) (by omega),equal]

theorem EighthPiece.advance_exact (high : Bool) (row : Int → Bool) (a : Int) (width elapsed : Nat)
    (piece : EighthPiece width) (accepted : compileEighthPiece high row a width = some piece) :
    (piece.advance elapsed).columns =
      cropColumnPiece EighthRows.column
        (eighthReplay (planarRule high) row (eighthHoleSettled high+elapsed)) a width := by
  let clock := eighthHoleSettled high
  let rule := planarRule high
  have guards := (compileEighthPiece_exists high row a width).mp ⟨piece,accepted⟩
  have accept : eighthSnapshot high row a width = piece := by
    simpa only [compileEighthPiece,guards.1,guards.2,Bool.false_or,Bool.false_eq_true,if_false,
      Option.some.injEq] using accepted
  subst piece
  have snapshot : (eighthSnapshot high row a width).columns =
      cropColumnPiece EighthRows.column (eighthReplay rule row clock) a width :=
    runColumnWindow_exact (eighthTick rule) EighthRows.column (EighthColumn.next rule)
      (eighthTick_column rule) width clock (eighthSeed row) a
  have state (n : Nat) : iterate (eighthTick rule) n (eighthReplay rule row clock) =
      eighthReplay rule row (clock+n) := (iterate_split _ clock n _).symm
  change iterate (stepColumnPiece (EighthColumn.next rule) EighthColumn.blank) elapsed
    (eighthSnapshot high row a width).columns = _
  rw [snapshot,iterateColumnPiece_exact (eighthTick rule) _ _ _ (eighthTick_column rule),state]
  · intro n
    rw [state]
    exact eighth_column_hole high row (a-1) guards.1 (clock+n) (by dsimp [clock]; omega)
  · intro n
    rw [state]
    exact eighth_column_hole high row (a+width) guards.2 (clock+n) (by dsimp [clock]; omega)

theorem EighthPiece.read_planar (high : Bool) (row : Int → Bool) (a origin : Int) (width elapsed : Nat)
    (piece : EighthPiece width) (accepted : compileEighthPiece high row a width = some piece) (i : Fin width) :
    ((piece.advance elapsed).columns[i.val]).eighth =
      evolve (planarRule high) (eighthHoleSettled high+elapsed) (rowSeed origin row)
        (a+i.val,origin-((eighthHoleSettled high+elapsed : Nat) : Int)+7) := by
  rw [EighthPiece.advance_exact high row a width elapsed piece accepted]
  simpa only [cropColumnPiece,Vector.getElem_ofFn,EighthRows.column] using
    eighth_exact (planarRule high) (ruleChoice high) row origin (eighthHoleSettled high+elapsed) (a+i.val)

end CVLab.PeriodicColumns
