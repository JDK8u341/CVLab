import CVLab.PeriodicNinthSeam
import CVLab.PeriodicColumnPiece

namespace CVLab.PeriodicColumns

/-- A saved nine-line interval in Life, with two implicit blank guards. -/
structure NinthLifePiece (width : Nat) where
  columns : Vector (Vector Bool 9) width

def NinthLifePiece.advance (piece : NinthLifePiece width) (time : Nat) : NinthLifePiece width :=
  ⟨iterate (stepColumnPiece (layerColumnStep false) (Vector.replicate 9 false)) time piece.columns⟩

theorem NinthLifePiece.advance_add (piece : NinthLifePiece width) (first second : Nat) :
    (piece.advance first).advance second = piece.advance (first+second) := by
  simp only [advance,iterate_split]

private def ninthLifeSnapshot (row : Int → Bool) (a : Int) (width : Nat) : NinthLifePiece width :=
  ⟨runColumnWindow (layerColumnStep false) width 13
    (Vector.ofFn fun i => erodedLayers 9 false (rowErode row (a-13+i.val)))⟩

def compileNinthLifePiece (row : Int → Bool) (a : Int) (width : Nat) : Option (NinthLifePiece width) :=
  if row (a-1) || row (a+width) then none else some (ninthLifeSnapshot row a width)

theorem compileNinthLifePiece_exists (row : Int → Bool) (a : Int) (width : Nat) :
    (∃ piece, compileNinthLifePiece row a width = some piece) ↔
      row (a-1) = false ∧ row (a+width) = false := by
  cases left : row (a-1) <;> cases right : row (a+width) <;>
    simp [compileNinthLifePiece,left,right]

/-- The compiled interval reads only the fixed halo. Later queries can
reuse the snapshot after all input outside that halo is replaced. -/
theorem compileNinthLifePiece_congr (row other : Int → Bool) (a : Int) (width : Nat)
    (same : ∀ x, a-14 ≤ x → x < a+width+14 → row x = other x) :
    compileNinthLifePiece row a width = compileNinthLifePiece other a width := by
  have columns :
      (Vector.ofFn (fun i : Fin (width+2*13) => erodedLayers 9 false (rowErode row (a-13+i.val)))) =
      Vector.ofFn (fun i : Fin (width+2*13) => erodedLayers 9 false (rowErode other (a-13+i.val))) := by
    apply Vector.ext
    intro i fits
    have left := same (a-13+i-1) (by omega) (by omega)
    have middle := same (a-13+i) (by omega) (by omega)
    have right := same (a-13+i+1) (by omega) (by omega)
    simp only [Vector.getElem_ofFn,rowErode,left,middle,right]
  have sameSnapshot : ninthLifeSnapshot row a width = ninthLifeSnapshot other a width := by
    unfold ninthLifeSnapshot
    rw [columns]
  simp only [compileNinthLifePiece,sameSnapshot,same (a-1) (by omega) (by omega),
    same (a+width) (by omega) (by omega)]

set_option maxHeartbeats 1000000 in
theorem NinthLifePiece.advance_exact (row : Int → Bool) (origin a : Int) (width elapsed : Nat)
    (piece : NinthLifePiece width) (accepted : compileNinthLifePiece row a width = some piece) :
    (piece.advance elapsed).columns = cropColumnPiece (movingLayerColumn false row origin 9)
      (14+elapsed) a width := by
  let atTime := movingLayerColumn false row origin 9
  let blank := Vector.replicate 9 false
  have guards := (compileNinthLifePiece_exists row a width).mp ⟨piece,accepted⟩
  have eq : ninthLifeSnapshot row a width = piece := by
    simpa only [compileNinthLifePiece,guards.1,guards.2,Bool.false_or,Bool.false_eq_true,if_false,
      Option.some.injEq] using accepted
  subst piece
  have snap : (ninthLifeSnapshot row a width).columns = cropColumnPiece atTime 14 a width := by
    unfold ninthLifeSnapshot cropColumnPiece
    exact erodedLayerWindow_exact false row origin 9 13 width a
  have clock (n : Nat) : iterate Nat.succ n 14 = 14+n := by
    induction n with
    | zero => rfl
    | succ t ih => rw [iterate,ih,Nat.add_succ]
  have guard (z : Int) (hole : row z = false) (age : Nat) (past : 14 ≤ age) :
      atTime age z = blank := by
    apply Vector.ext
    intro i fits
    have read := movingLayerColumn_read false row origin 9 age z ⟨i,fits⟩
    have dark := ninthLife_column_blank row origin z hole age past i (by omega)
    change (movingLayerColumn false row origin 9 age z)[i] = (Vector.replicate 9 false)[i]
    rw [Vector.getElem_replicate,read]
    exact dark
  change iterate (stepColumnPiece (layerColumnStep false) blank) elapsed
    (ninthLifeSnapshot row a width).columns = _
  rw [snap,iterateColumnPiece_exact Nat.succ atTime _ _ (movingLayerColumn_step false row origin 9),clock]
  · intro n
    rw [clock]
    exact guard (a-1) guards.1 _ (by omega)
  · intro n
    rw [clock]
    exact guard (a+width) guards.2 _ (by omega)

theorem NinthLifePiece.read_planar (row : Int → Bool) (origin a : Int) (width elapsed : Nat)
    (piece : NinthLifePiece width) (accepted : compileNinthLifePiece row a width = some piece)
    (j : Fin width) (i : Fin 9) :
    ((piece.advance elapsed).columns[j.val])[i.val] =
      evolve life (14+elapsed) (rowSeed origin row)
        (a+j.val,origin-((14+elapsed : Nat) : Int)+i.val) := by
  rw [NinthLifePiece.advance_exact row origin a width elapsed piece accepted]
  simp only [cropColumnPiece,Vector.getElem_ofFn]
  exact movingLayerColumn_read false row origin 9 (14+elapsed) (a+j.val) i

end CVLab.PeriodicColumns
