import CVLab.DelayedBlockRectangleGlider
import CVLab.EndpointSamples

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider

open CausalColumnSeam.ExteriorCut.BlankWestRuns (Piece interval)

/-- Breakpoints for a clipped axis read at x + offset. Array bounds are
    included even for an empty list of boxes or raw endpoints outside it. -/
def axisCuts (offset : Int) (axes : List (Slice n)) : List Int :=
  (-offset) :: (↑n-offset) ::
    axes.flatMap (fun a => a.runs.flatMap (fun p => [p.lo-offset,p.hi+1-offset]))

theorem axisCuts_length (offset : Int) (axes : List (Slice n)) :
    (axisCuts offset axes).length = 2 + 2 * (axes.map (fun a => a.runs.length)).sum := by
  have pieces (ps : List Piece) :
      (ps.flatMap (fun p => [p.lo-offset,p.hi+1-offset])).length = 2*ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [ih,Nat.mul_succ]
  unfold axisCuts
  simp only [List.length_cons]
  suffices (axes.flatMap (fun a => a.runs.flatMap (fun p => [p.lo-offset,p.hi+1-offset]))).length =
      2*(axes.map (fun a => a.runs.length)).sum by omega
  induction axes with
  | nil => rfl
  | cons a rest ih => simp [pieces,ih,Nat.mul_add]

private def Covered (a : Slice n) (x : Int) : Prop :=
  0 ≤ x ∧ x < (n : Int) ∧ ∃ p ∈ a.runs, p.lo ≤ x ∧ x ≤ p.hi

private theorem covered_member (a : Slice n) (u : Fin n) :
    Covered a u.val ↔ member a u = true := by
  simp [Covered,member,List.any_eq_true,Piece.seed,interval,u.isLt]

private theorem slot_iff_covered (c : Cover l r) (x y : Int) :
    slot c x y = true ↔ ∃ b ∈ c, Covered b.left x ∧ Covered b.right y := by
  unfold slot
  split
  next inside =>
    let u : Fin l := ⟨x.toNat,inside.2.1⟩
    let v : Fin r := ⟨y.toNat,inside.2.2.2⟩
    have xu : (u.val : Int) = x := Int.toNat_of_nonneg inside.1
    have yv : (v.val : Int) = y := Int.toNat_of_nonneg inside.2.2.1
    change entry c u v = true ↔ _
    simp only [entry,List.any_eq_true,Bool.and_eq_true,← covered_member,xu,yv]
  next outside =>
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨b,_,lx,ly⟩
    obtain ⟨_,_,_⟩ := lx
    obtain ⟨_,_,_⟩ := ly
    omega

private theorem covered_sample {cuts : List Int} {axes : List (Slice n)} {a : Slice n} {offset x y : Int}
    (memberAxis : a ∈ axes) (includeCuts : ∀ z ∈ axisCuts offset axes, z ∈ cuts)
    (sample : EndpointSamples.atOrBelow cuts x = some y) :
    Covered a (x+offset) ↔ Covered a (y+offset) := by
  obtain ⟨_,_,same⟩ := EndpointSamples.some_spec sample
  have low := same (-offset) (includeCuts _ (by simp [axisCuts]))
  have top := same ((n : Int)-offset) (includeCuts _ (by simp [axisCuts]))
  have intervalSame (p : Piece) (hp : p ∈ a.runs) :
      (p.lo ≤ x+offset ∧ x+offset ≤ p.hi) ↔ (p.lo ≤ y+offset ∧ y+offset ≤ p.hi) := by
    have cutOf (z : Int) (listed : z ∈ [p.lo-offset,p.hi+1-offset]) :
        z ∈ cuts := includeCuts _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨a,memberAxis,List.mem_flatMap.mpr ⟨p,hp,listed⟩⟩)))
    have left := same (p.lo-offset) (cutOf _ (by simp))
    have right := same (p.hi+1-offset) (cutOf _ (by simp))
    omega
  constructor
  · rintro ⟨_,_,p,hp,ends⟩; exact ⟨by omega,by omega,p,hp,(intervalSame p hp).mp ends⟩
  · rintro ⟨_,_,p,hp,ends⟩; exact ⟨by omega,by omega,p,hp,(intervalSame p hp).mpr ends⟩

private theorem slot_sample (c : Cover l r) (dx dy : Int) {xs ys : List Int} {x y u v : Int}
    (xl : ∀ z ∈ axisCuts dx (c.map Box.left), z ∈ xs) (yl : ∀ z ∈ axisCuts dy (c.map Box.right), z ∈ ys)
    (xkey : EndpointSamples.atOrBelow xs x = some u) (ykey : EndpointSamples.atOrBelow ys y = some v) :
    slot c (x+dx) (y+dy) = slot c (u+dx) (v+dy) := by
  apply Bool.eq_iff_iff.mpr
  rw [slot_iff_covered,slot_iff_covered]
  constructor
  · rintro ⟨b,hb,left,right⟩
    exact ⟨b,hb,(covered_sample (List.mem_map.mpr ⟨b,hb,rfl⟩) xl xkey).mp left,
      (covered_sample (List.mem_map.mpr ⟨b,hb,rfl⟩) yl ykey).mp right⟩
  · rintro ⟨b,hb,left,right⟩
    exact ⟨b,hb,(covered_sample (List.mem_map.mpr ⟨b,hb,rfl⟩) xl xkey).mpr left,
      (covered_sample (List.mem_map.mpr ⟨b,hb,rfl⟩) yl ykey).mpr right⟩

def laneCuts (a : Cover l r) (b : Cover l' r') :=
  axisCuts 0 (a.map Box.left) ++ axisCuts 0 (b.map Box.left)

def rowCuts (a : Cover l r) (b : Cover l' r') (h : Int) :=
  axisCuts 0 (a.map Box.right) ++ axisCuts h (b.map Box.right)

/-- Check all integer slots using two lists of endpoint representatives.
    The right-axis list is shared across all left endpoints. -/
@[noinline] private def checkGrid (a : Cover l r) (b : Cover l' r') (h : Int)
    (xs ys : List Int) : Bool :=
  xs.all fun x => ys.all fun y => slot a x y == slot b x (y+h)

def sameSlots (a : Cover l r) (b : Cover l' r') (h : Int) : Bool :=
  checkGrid a b h (laneCuts a b) (rowCuts a b h)

theorem sameSlots_iff (a : Cover l r) (b : Cover l' r') (h : Int) :
    sameSlots a b h = true ↔ ∀ lane row, slot a lane row = slot b lane (row+h) := by
  simp only [sameSlots,checkGrid,List.all_eq_true,beq_iff_eq]
  constructor
  · intro finite x y
    let xs := laneCuts a b
    let ys := rowCuts a b h
    have al : ∀ z ∈ axisCuts 0 (a.map Box.left), z ∈ xs := fun _ hz => List.mem_append_left _ hz
    have bl : ∀ z ∈ axisCuts 0 (b.map Box.left), z ∈ xs := fun _ hz => List.mem_append_right _ hz
    have ar : ∀ z ∈ axisCuts 0 (a.map Box.right), z ∈ ys := fun _ hz => List.mem_append_left _ hz
    have br : ∀ z ∈ axisCuts h (b.map Box.right), z ∈ ys := fun _ hz => List.mem_append_right _ hz
    cases ex : EndpointSamples.atOrBelow xs x with
    | none =>
      have below := (EndpointSamples.none_iff xs x).mp ex 0 (al _ (by simp [axisCuts]))
      rw [slot_outside _ _ _ (Or.inl below),slot_outside _ _ _ (Or.inl below)]
    | some u =>
      cases ey : EndpointSamples.atOrBelow ys y with
      | none =>
        have below := (EndpointSamples.none_iff ys y).mp ey
        have aLow := below 0 (ar _ (by simp [axisCuts]))
        have bLow := below (-h) (br _ (by simp [axisCuts]))
        rw [slot_outside _ _ _ (Or.inr (Or.inr (Or.inl aLow))),slot_outside _ _ _ (Or.inr (Or.inr (Or.inl (by omega))))]
      | some v =>
        have ae := slot_sample a 0 0 al ar ex ey
        have be := slot_sample b 0 h bl br ex ey
        simp only [Int.add_zero] at ae be
        exact ae.trans ((finite u (EndpointSamples.some_spec ex).1 v (EndpointSamples.some_spec ey).1).trans be.symm)
  · intro all x _ y _; exact all x y

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider
