import CVLab.PeriodicNinthSeam
import CVLab.PeriodicColumnPiece

namespace CVLab.PeriodicColumns

/-- A saved nine-line interval with two implicit blank guards. The rule
is an index of the snapshot type. -/
structure NinthPiece (high : Bool) (width : Nat) where
  columns : Vector (Vector Bool 9) width

def NinthPiece.advance (piece : NinthPiece high width) (time : Nat) : NinthPiece high width :=
  ⟨iterate (stepColumnPiece (layerColumnStep high) (Vector.replicate 9 false)) time piece.columns⟩

theorem NinthPiece.advance_add (piece : NinthPiece high width) (first second : Nat) :
    (piece.advance first).advance second = piece.advance (first+second) := by
  simp only [advance,iterate_split]

private def ninthSnapshot (high : Bool) (row : Int → Bool) (a : Int) (width : Nat) :
    NinthPiece high width :=
  let steps := ninthCutClock high 8-1
  ⟨runColumnWindow (layerColumnStep high) width steps
    (Vector.ofFn fun i => erodedLayers 9 false (rowErode row (a-steps+i.val)))⟩

def compileNinthPiece (high : Bool) (row : Int → Bool) (a : Int) (width : Nat) :
    Option (NinthPiece high width) :=
  if row (a-1) || row (a+width) then none else some (ninthSnapshot high row a width)

theorem compileNinthPiece_exists (high : Bool) (row : Int → Bool) (a : Int) (width : Nat) :
    (∃ piece, compileNinthPiece high row a width = some piece) ↔
      row (a-1) = false ∧ row (a+width) = false := by
  cases left : row (a-1) <;> cases right : row (a+width) <;>
    simp [compileNinthPiece,left,right]

private theorem ninthClock_step (high : Bool) : (ninthCutClock high 8-1)+1 = ninthCutClock high 8 := by
  cases high <;> decide

/-- The compiled interval reads only the fixed halo. Later queries can
reuse the snapshot after all input outside that halo is replaced. -/
theorem compileNinthPiece_congr (high : Bool) (row other : Int → Bool) (a : Int) (width : Nat)
    (same : ∀ x, a-ninthCutClock high 8 ≤ x → x < a+width+ninthCutClock high 8 → row x = other x) :
    compileNinthPiece high row a width = compileNinthPiece high other a width := by
  let steps := ninthCutClock high 8-1
  have count : steps+1 = ninthCutClock high 8 := ninthClock_step high
  have columns :
      (Vector.ofFn (fun i : Fin (width+2*steps) => erodedLayers 9 false (rowErode row (a-steps+i.val)))) =
      Vector.ofFn (fun i : Fin (width+2*steps) => erodedLayers 9 false (rowErode other (a-steps+i.val))) := by
    apply Vector.ext
    intro i fits
    have left := same (a-steps+i-1) (by omega) (by omega)
    have middle := same (a-steps+i) (by omega) (by omega)
    have right := same (a-steps+i+1) (by omega) (by omega)
    simp only [Vector.getElem_ofFn,rowErode,left,middle,right]
  have sameSnapshot : ninthSnapshot high row a width = ninthSnapshot high other a width := by
    change NinthPiece.mk (runColumnWindow (layerColumnStep high) width steps _) = NinthPiece.mk _
    rw [columns]
  simp only [compileNinthPiece,sameSnapshot,same (a-1) (by omega) (by omega),
    same (a+width) (by omega) (by omega)]

/-- Local certification supplies guards for one rule. Exact interval
semantics is independent of how that guard theorem was obtained. -/
def NinthGuardsSettle (high : Bool) : Prop :=
  ∀ (row : Int → Bool) (origin z : Int), row z = false →
    ∀ t, ninthCutClock high 8 ≤ t → ∀ d : Nat, d ≤ 8 →
      evolve (planarRule high) t (rowSeed origin row) (z,origin-t+d) = false

set_option maxHeartbeats 1000000 in
theorem NinthPiece.advance_exact (high : Bool) (settled : NinthGuardsSettle high)
    (row : Int → Bool) (origin a : Int) (width elapsed : Nat)
    (piece : NinthPiece high width) (accepted : compileNinthPiece high row a width = some piece) :
    (piece.advance elapsed).columns = cropColumnPiece (movingLayerColumn high row origin 9)
      (ninthCutClock high 8+elapsed) a width := by
  let atTime := movingLayerColumn high row origin 9
  let blank := Vector.replicate 9 false
  let start := ninthCutClock high 8
  have guards := (compileNinthPiece_exists high row a width).mp ⟨piece,accepted⟩
  have eq : ninthSnapshot high row a width = piece := by
    simpa only [compileNinthPiece,guards.1,guards.2,Bool.false_or,Bool.false_eq_true,if_false,
      Option.some.injEq] using accepted
  subst piece
  have snap : (ninthSnapshot high row a width).columns = cropColumnPiece atTime start a width := by
    unfold ninthSnapshot cropColumnPiece
    have first := erodedLayerWindow_exact high row origin 9 (start-1) width a
    rw [ninthClock_step high] at first
    exact first
  have clock (n : Nat) : iterate Nat.succ n start = start+n := by
    induction n with
    | zero => rfl
    | succ t ih => rw [iterate,ih,Nat.add_succ]
  have guard (z : Int) (hole : row z = false) (age : Nat) (past : start ≤ age) :
      atTime age z = blank := by
    apply Vector.ext
    intro i fits
    have read := movingLayerColumn_read high row origin 9 age z ⟨i,fits⟩
    have dark := settled row origin z hole age past i (by omega)
    change (movingLayerColumn high row origin 9 age z)[i] = (Vector.replicate 9 false)[i]
    rw [Vector.getElem_replicate,read]
    exact dark
  change iterate (stepColumnPiece (layerColumnStep high) blank) elapsed
    (ninthSnapshot high row a width).columns = _
  rw [snap,iterateColumnPiece_exact Nat.succ atTime _ _ (movingLayerColumn_step high row origin 9),clock]
  · intro n
    rw [clock]
    exact guard (a-1) guards.1 _ (by omega)
  · intro n
    rw [clock]
    exact guard (a+width) guards.2 _ (by omega)

theorem NinthPiece.read_planar (high : Bool) (settled : NinthGuardsSettle high)
    (row : Int → Bool) (origin a : Int) (width elapsed : Nat)
    (piece : NinthPiece high width) (accepted : compileNinthPiece high row a width = some piece)
    (j : Fin width) (i : Fin 9) :
    ((piece.advance elapsed).columns[j.val])[i.val] =
      evolve (planarRule high) (ninthCutClock high 8+elapsed) (rowSeed origin row)
        (a+j.val,origin-((ninthCutClock high 8+elapsed : Nat) : Int)+i.val) := by
  rw [NinthPiece.advance_exact high settled row origin a width elapsed piece accepted]
  simp only [cropColumnPiece,Vector.getElem_ofFn]
  exact movingLayerColumn_read high row origin 9 (ninthCutClock high 8+elapsed) (a+j.val) i

private theorem ninthLife_guards_settle : NinthGuardsSettle false := by
  unfold NinthGuardsSettle
  exact ninthLife_column_blank

abbrev NinthLifePiece (width : Nat) := NinthPiece false width
abbrev NinthLifePiece.mk (columns : Vector (Vector Bool 9) width) : NinthLifePiece width := ⟨columns⟩
abbrev NinthLifePiece.columns (piece : NinthLifePiece width) := NinthPiece.columns piece
abbrev NinthLifePiece.advance (piece : NinthLifePiece width) := NinthPiece.advance piece
abbrev NinthLifePiece.advance_add (piece : NinthLifePiece width) := NinthPiece.advance_add piece

abbrev compileNinthLifePiece := compileNinthPiece false
abbrev compileNinthLifePiece_exists := compileNinthPiece_exists false
abbrev compileNinthLifePiece_congr := compileNinthPiece_congr false
abbrev NinthLifePiece.advance_exact := NinthPiece.advance_exact false ninthLife_guards_settle
abbrev NinthLifePiece.read_planar := NinthPiece.read_planar false ninthLife_guards_settle

end CVLab.PeriodicColumns
