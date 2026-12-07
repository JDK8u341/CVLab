import CVLab.PeriodicSixthSeam

namespace CVLab.PeriodicColumns

def SixthColumn.blank : SixthColumn := ⟨FifthColumn.seed false,false⟩

theorem sixth_hole_column (high : Bool) (row : Int → Bool) (x : Int)
    (hole : row x = false) (t : Nat) (late : 10 ≤ t) :
    (sixthReplay (planarRule high) row t).column x = SixthColumn.blank := by
  unfold SixthRows.column
  rw [sixth_prefix,fifth_column_hole high row x hole t,if_neg (by omega),
    sixth_hole_after_nine high row x hole t late]
  rfl

private def readSixthColumn (columns : Vector SixthColumn width) (i : Int) : SixthColumn :=
  if fits : 0 ≤ i ∧ i < width then columns[i.toNat]'((Int.toNat_lt fits.1).mpr fits.2) else SixthColumn.blank

private def cropSixth (band : SixthRows) (a : Int) (width : Nat) : Vector SixthColumn width :=
  Vector.ofFn fun i => band.column (a+i.val)

def stepSixthPiece (high : Bool) (columns : Vector SixthColumn width) : Vector SixthColumn width :=
  Vector.ofFn fun i => SixthColumn.next (planarRule high)
    (readSixthColumn columns ((i.val : Int)-1)) columns[i.val]
    (readSixthColumn columns ((i.val : Int)+1))

private theorem stepSixthPiece_exact (high : Bool) (band : SixthRows) (a : Int) (width : Nat)
    (left : band.column (a-1) = SixthColumn.blank) (right : band.column (a+width) = SixthColumn.blank) :
    stepSixthPiece high (cropSixth band a width) = cropSixth (sixthTick (planarRule high) band) a width := by
  have read (j : Int) (lo : -1 ≤ j) (hi : j ≤ width) :
      readSixthColumn (cropSixth band a width) j = band.column (a+j) := by
    unfold readSixthColumn
    split
    · rename_i fits
      simp only [cropSixth,Vector.getElem_ofFn,Int.toNat_of_nonneg fits.1]
    · rename_i outside
      rcases (show j = -1 ∨ j = width by omega) with before | after
      · rw [before,show a+(-1) = a-1 by omega,left]
      · rw [after,right]
  apply Vector.ext
  intro i fits
  simp only [stepSixthPiece,cropSixth,Vector.getElem_ofFn,sixthTick_column]
  change SixthColumn.next (planarRule high)
    (readSixthColumn (cropSixth band a width) ((i : Int)-1)) (band.column (a+i))
    (readSixthColumn (cropSixth band a width) ((i : Int)+1)) = _
  rw [read _ (by omega) (by omega),read _ (by omega) (by omega),
    show a+((i : Int)-1) = a+i-1 by omega,show a+((i : Int)+1) = a+i+1 by omega]

/-- Compile the generation-ten snapshot from one shared shrinking halo. -/
private def prepareSixth (high : Bool) (row : Int → Bool) (a : Int) (width : Nat) :
    Vector SixthColumn width :=
  runColumnWindow (SixthColumn.next (planarRule high)) width 10
    (Vector.ofFn fun i => ⟨FifthColumn.seed (row (a-10+i.val)),false⟩)

private theorem prepareSixth_exact (high : Bool) (row : Int → Bool) (a : Int) (width : Nat) :
    prepareSixth high row a width = cropSixth (sixthReplay (planarRule high) row 10) a width := by
  exact runColumnWindow_exact (sixthTick (planarRule high)) SixthRows.column
    (SixthColumn.next (planarRule high)) (sixthTick_column (planarRule high)) width 10 (sixthSeed row) a

/-- Run a saved generation-ten window with its two original seed holes
held at zero. A query window shares every update of the old columns. -/
def replaySixthPiece (high : Bool) (row : Int → Bool) (a : Int) (width : Nat) (elapsed : Nat) :
    Vector SixthColumn width :=
  iterate (stepSixthPiece high) elapsed (prepareSixth high row a width)

/-- The same finite input halo can be shared by every query clock. -/
theorem replaySixthPiece_congr (high : Bool) (row other : Int → Bool) (a : Int) (width elapsed : Nat)
    (agree : ∀ x, a-10 ≤ x → x < a+width+10 → row x = other x) :
    replaySixthPiece high row a width elapsed = replaySixthPiece high other a width elapsed := by
  unfold replaySixthPiece prepareSixth
  congr 2
  apply Vector.ext
  intro i within
  simp only [Vector.getElem_ofFn,agree (a-10+(i : Int)) (by omega) (by omega)]

theorem replaySixthPiece_exact (high : Bool) (row : Int → Bool) (a : Int) (width elapsed : Nat)
    (left : row (a-1) = false) (right : row (a+width) = false) :
    replaySixthPiece high row a width elapsed =
      cropSixth (sixthReplay (planarRule high) row (10+elapsed)) a width := by
  induction elapsed with
  | zero => exact prepareSixth_exact high row a width
  | succ n ih =>
    change stepSixthPiece high (replaySixthPiece high row a width n) =
      cropSixth (sixthTick (planarRule high) (sixthReplay (planarRule high) row (10+n))) a width
    rw [ih,stepSixthPiece_exact]
    · exact sixth_hole_column high row _ left _ (by omega)
    · exact sixth_hole_column high row _ right _ (by omega)

theorem replaySixthPiece_planar (high : Bool) (row : Int → Bool) (a origin : Int) (width elapsed : Nat)
    (left : row (a-1) = false) (right : row (a+width) = false) (i : Fin width) :
    ((replaySixthPiece high row a width elapsed).get i).sixth =
      evolve (planarRule high) (10+elapsed) (rowSeed origin row) (a+i.val,origin-(10+elapsed : Nat)+5) := by
  rw [replaySixthPiece_exact high row a width elapsed left right]
  change ((cropSixth _ a width)[i.val]).sixth = _
  simpa only [cropSixth,Vector.getElem_ofFn,SixthRows.column] using
    sixth_exact (planarRule high) (ruleChoice high) row origin (10+elapsed) (a+i.val)

end CVLab.PeriodicColumns
