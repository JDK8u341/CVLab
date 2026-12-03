import CVLab.DelayedBlockRectangleGliderClock
import CVLab.GliderClockStamp
import CVLab.RectangleGliderEndpointTest

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider

open CausalColumnSeam.ExteriorCut.BlankWestRuns (Piece interval)

/-- Clip the first possible name of each run and stop on the first hit. -/
private def clippedOn (n : Nat) (p : Piece) : Bool :=
  decide (max 0 p.lo < (n : Int) ∧ 0 ≤ p.hi)

private theorem clippedOn_iff (n : Nat) (p : Piece) :
    clippedOn n p = true ↔ ∃ i : Fin n, p.seed i.val = true := by
  simp only [clippedOn,decide_eq_true_eq,Piece.seed,interval]
  constructor
  · intro ⟨h,hi⟩
    have := p.nonempty
    exact ⟨⟨(max 0 p.lo).toNat,by omega⟩,by simp only [Int.toNat_of_nonneg (Int.le_max_left ..)]; omega⟩
  · rintro ⟨i,left,right⟩
    have := i.isLt
    omega

private theorem axisOn_iff (a : Slice n) :
    a.runs.any (clippedOn n) = true ↔ ∃ i, member a i = true := by
  simp only [List.any_eq_true,clippedOn_iff,member]
  constructor
  · rintro ⟨p,hp,i,on⟩; exact ⟨i,p,hp,on⟩
  · rintro ⟨i,p,hp,on⟩; exact ⟨p,hp,i,on⟩

def occupied (c : Cover l r) : Bool :=
  c.any fun b => b.left.runs.any (clippedOn l) && b.right.runs.any (clippedOn r)

theorem occupied_iff (c : Cover l r) : occupied c = true ↔ RelationNonempty c := by
  constructor
  · intro hit
    obtain ⟨b,hb,pair⟩ := List.any_eq_true.mp hit
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pair
    obtain ⟨u,hu⟩ := (axisOn_iff b.left).mp left
    obtain ⟨v,hv⟩ := (axisOn_iff b.right).mp right
    exact ⟨u,v,List.any_eq_true.mpr ⟨b,hb,Bool.and_eq_true_iff.mpr ⟨hu,hv⟩⟩⟩
  · rintro ⟨u,v,hit⟩
    obtain ⟨b,hb,pair⟩ := List.any_eq_true.mp hit
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pair
    exact List.any_eq_true.mpr ⟨b,hb,Bool.and_eq_true_iff.mpr
      ⟨(axisOn_iff b.left).mpr ⟨u,left⟩,(axisOn_iff b.right).mpr ⟨v,right⟩⟩⟩

theorem slot_witness_iff (c : Cover l r) :
    (∃ lane row, slot c lane row = true) ↔ RelationNonempty c := by
  constructor
  · rintro ⟨lane,row,lit⟩
    unfold slot at lit
    split at lit
    · exact ⟨_,_,lit⟩
    · contradiction
  · rintro ⟨u,v,lit⟩
    exact ⟨u.val,v.val,(slot_fin c u v).trans lit⟩

theorem plane_dark_iff (c : Cover l r) (t : Nat) :
    (prepare c t).read = (fun _ => false) ↔ ¬ RelationNonempty c := by
  constructor
  · rintro dark ⟨u,v,lit⟩
    have eq := congrFun dark (marker t u.val v.val)
    rw [marker_slot,slot_fin,lit] at eq
    contradiction
  · intro dark
    funext p
    apply Bool.eq_false_iff.mpr
    intro lit
    obtain ⟨lane,row,_,on,_⟩ := (read_iff_slotPoint c t p).mp lit
    exact dark ((slot_witness_iff c).mp ⟨lane,row,on⟩)

/-- Different finite slot dimensions are permitted. Rows are compared after
    extension by false, so crossing a finite edge cannot hide a live bit. -/
theorem cross_time_equal_iff (a : Cover l r) (b : Cover l' r') (s t : Nat) :
    (prepare a s).read = (prepare b t).read ↔
      (¬ RelationNonempty a ∧ ¬ RelationNonempty b) ∨
      (s%16 = t%16 ∧ ∀ lane row, slot a lane row = slot b lane (row+rowShift s t)) := by
  constructor
  · intro same
    by_cases lit : RelationNonempty a
    · have sync := clock_mod16_of_plane_eq a b s t ((slot_witness_iff a).mpr lit) same
      exact Or.inr ⟨sync,(plane_eq_iff_slot_shift a b s t sync).mp same⟩
    · exact Or.inl ⟨lit,(plane_dark_iff b t).mp (same.symm.trans ((plane_dark_iff a s).mpr lit))⟩
  · rintro (⟨dark,empty⟩|⟨sync,rows⟩)
    · exact ((plane_dark_iff a s).mpr dark).trans ((plane_dark_iff b t).mpr empty).symm
    · exact (plane_eq_iff_slot_shift a b s t sync).mpr rows

/-- Decide equality of infinite absolute planes without enumerating their
    finite slot domains or expanding their live cells. -/
def samePlane (a : Cover l r) (b : Cover l' r') (s t : Nat) : Bool :=
  if s%16 = t%16 then sameSlots a b (rowShift s t)
  else !(occupied a || occupied b)

theorem samePlane_exact (a : Cover l r) (b : Cover l' r') (s t : Nat) :
    samePlane a b s t = true ↔ (prepare a s).read = (prepare b t).read := by
  unfold samePlane
  split
  next sync => exact (sameSlots_iff ..).trans (plane_eq_iff_slot_shift a b s t sync).symm
  next different =>
    rw [cross_time_equal_iff]
    simp [different,Bool.eq_false_iff,occupied_iff]

/-- Each relation program is evaluated once before comparing the views.
    The two inputs may have different matrix dimensions. -/
def sameEvolved (a : Expr [] (.relation l r)) (s : Nat) (b : Expr [] (.relation l' r')) (t : Nat) : Bool :=
  samePlane (compile a) (compile b) s t

theorem sameEvolved_exact (rul : Rule) (supported : rul = life ∨ rul = highLife)
    (a : Expr [] (.relation l r)) (s : Nat) (b : Expr [] (.relation l' r')) (t : Nat) :
    sameEvolved a s b t = true ↔
      evolve rul s ((grid (a.eval (Value := Value) interpret .nil)).decode 0) =
      evolve rul t ((grid (b.eval (Value := Value) interpret .nil)).decode 0) := by
  rw [sameEvolved,samePlane_exact,read_exact rul supported,read_exact rul supported,compile_grid,compile_grid]

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider
