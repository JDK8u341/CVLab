import CVLab.PeriodicColumnCone

namespace CVLab.PeriodicColumns

private def columnWithGuard (empty : α) (columns : Vector α width) (i : Int) : α :=
  if fits : 0 ≤ i ∧ i < width then columns[i.toNat]'((Int.toNat_lt fits.1).mpr fits.2)
  else empty

def stepColumnPiece (step : α → α → α → α) (empty : α) (columns : Vector α width) :
    Vector α width :=
  Vector.ofFn fun i => step (columnWithGuard empty columns ((i.val : Int)-1)) columns[i.val]
    (columnWithGuard empty columns ((i.val : Int)+1))

def cropColumnPiece (column : β → Int → α) (band : β) (a : Int) (width : Nat) : Vector α width :=
  Vector.ofFn fun i => column band (a+i.val)

theorem stepColumnPiece_exact (tick : β → β) (column : β → Int → α) (step : α → α → α → α)
    (empty : α) (locality : ∀ band x, column (tick band) x =
      step (column band (x-1)) (column band x) (column band (x+1)))
    (band : β) (a : Int) (width : Nat)
    (left : column band (a-1) = empty) (right : column band (a+width) = empty) :
    stepColumnPiece step empty (cropColumnPiece column band a width) =
      cropColumnPiece column (tick band) a width := by
  have read (j : Int) (lo : -1 ≤ j) (hi : j ≤ width) :
      columnWithGuard empty (cropColumnPiece column band a width) j = column band (a+j) := by
    unfold columnWithGuard
    split
    · rename_i fits
      simp only [cropColumnPiece,Vector.getElem_ofFn,Int.toNat_of_nonneg fits.1]
    · rename_i outside
      rcases (show j = -1 ∨ j = width by omega) with before | after
      · rw [before,show a+(-1) = a-1 by omega,left]
      · rw [after,right]
  apply Vector.ext
  intro i fits
  simp only [stepColumnPiece,cropColumnPiece,Vector.getElem_ofFn,locality]
  change step (columnWithGuard empty (cropColumnPiece column band a width) ((i : Int)-1))
    (column band (a+i)) (columnWithGuard empty (cropColumnPiece column band a width) ((i : Int)+1)) = _
  rw [read _ (by omega) (by omega),read _ (by omega) (by omega),
    show a+((i : Int)-1) = a+i-1 by omega,show a+((i : Int)+1) = a+i+1 by omega]

/-- After the guards have settled, a saved window suffices for every
subsequent step, even if its interior has additional holes. -/
theorem iterateColumnPiece_exact (tick : β → β) (column : β → Int → α) (step : α → α → α → α)
    (empty : α) (locality : ∀ band x, column (tick band) x =
      step (column band (x-1)) (column band x) (column band (x+1)))
    (band : β) (a : Int) (width : Nat)
    (left : ∀ n, column (iterate tick n band) (a-1) = empty)
    (right : ∀ n, column (iterate tick n band) (a+width) = empty) (elapsed : Nat) :
    iterate (stepColumnPiece step empty) elapsed (cropColumnPiece column band a width) =
      cropColumnPiece column (iterate tick elapsed band) a width := by
  induction elapsed with
  | zero => rfl
  | succ n ih =>
    simp only [iterate,ih,stepColumnPiece_exact tick column step empty locality _ _ _ (left n) (right n)]

end CVLab.PeriodicColumns
