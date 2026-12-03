import CVLab.RectangleGliderEquality
import CVLab.RectangleGliderWords

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider

open CausalColumnSeam.ExteriorCut.BlankWestRuns (Piece interval)

private def pieceHeight (n : Nat) (p : Piece) : Nat :=
  let hi := min p.hi ((n : Int)-1)
  if max 0 p.lo ≤ hi then hi.toNat+1 else 0

private theorem pieceHeight_gt (n : Nat) (p : Piece) (y : Nat) :
    y < pieceHeight n p ↔ ∃ v : Fin n, y ≤ v.val ∧ p.seed v.val = true := by
  simp only [pieceHeight,Piece.seed,interval,decide_eq_true_eq]
  split
  next fits =>
    constructor
    · intro lt
      refine ⟨⟨(min p.hi ((n : Int)-1)).toNat,by omega⟩,by dsimp; omega,?_⟩
      simp only; omega
    · rintro ⟨v,above,lo,hi⟩
      have := v.isLt
      omega
  next no =>
    simp only [Nat.not_lt_zero,false_iff]
    rintro ⟨v,_,lo,hi⟩
    have := v.isLt
    omega

private def largest (score : α → Nat) (xs : List α) : Nat :=
  xs.foldl (fun m x => max m (score x)) 0

private theorem largest_gt (score : α → Nat) (xs : List α) (y : Nat) :
    y < largest score xs ↔ ∃ x ∈ xs, y < score x := by
  suffices ∀ acc, y < xs.foldl (fun m x => max m (score x)) acc ↔ y < acc ∨ ∃ x ∈ xs, y < score x by
    simpa [largest] using this 0
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons,ih,List.mem_cons]
    constructor
    · rintro (lt|⟨z,hz,lt⟩)
      · by_cases old : y < acc
        · exact Or.inl old
        · exact Or.inr ⟨x,Or.inl rfl,by omega⟩
      · exact Or.inr ⟨z,Or.inr hz,lt⟩
    · rintro (lt|⟨z,(rfl|hz),lt⟩)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨z,hz,lt⟩

private def axisHeight (a : Slice n) := largest (pieceHeight n) a.runs

private theorem axisHeight_gt (a : Slice n) (y : Nat) :
    y < axisHeight a ↔ ∃ i : Fin n, y ≤ i.val ∧ member a i = true := by
  simp only [axisHeight,largest_gt,pieceHeight_gt,member,List.any_eq_true]
  constructor
  · rintro ⟨p,hp,i,le,lit⟩; exact ⟨i,le,p,hp,lit⟩
  · rintro ⟨i,le,p,hp,lit⟩; exact ⟨p,hp,i,le,lit⟩

/-- One past the highest occupied row, or zero for darkness. Each endpoint
    list of each box is scanned at most once; no rectangle products are formed. -/
def rowHeight (c : Cover l r) := largest (fun b => if axisHeight b.left = 0 then 0 else axisHeight b.right) c

theorem rowHeight_gt (c : Cover l r) (y : Nat) :
    y < rowHeight c ↔ ∃ u v, y ≤ v.val ∧ entry c u v = true := by
  rw [rowHeight,largest_gt]
  constructor
  · rintro ⟨b,hb,lt⟩
    split at lt
    · omega
    next lhs =>
      obtain ⟨u,_,hu⟩ := (axisHeight_gt b.left 0).mp (by omega)
      obtain ⟨v,le,hv⟩ := (axisHeight_gt b.right y).mp lt
      exact ⟨u,v,le,List.any_eq_true.mpr ⟨b,hb,Bool.and_eq_true_iff.mpr ⟨hu,hv⟩⟩⟩
  · rintro ⟨u,v,le,on⟩
    obtain ⟨b,hb,pair⟩ := List.any_eq_true.mp on
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp pair
    have pos := (axisHeight_gt b.left 0).mpr ⟨u,Nat.zero_le _,hu⟩
    refine ⟨b,hb,?_⟩
    rw [if_neg (by omega)]
    exact (axisHeight_gt b.right y).mpr ⟨v,le,hv⟩

def highestRow (c : Cover l r) : Option Nat :=
  match rowHeight c with
  | 0 => none
  | h+1 => some h

theorem highestRow_spec (c : Cover l r) :
    match highestRow c with
    | none => ¬ RelationNonempty c
    | some m => (∃ u v, entry c u v = true ∧ v.val = m) ∧
        ∀ u v, entry c u v = true → v.val ≤ m := by
  cases h : rowHeight c with
  | zero =>
    simp only [highestRow,h]
    rintro ⟨u,v,lit⟩
    have := (rowHeight_gt c 0).mpr ⟨u,v,Nat.zero_le _,lit⟩
    omega
  | succ m =>
    simp only [highestRow,h]
    have upper (u v) (hit : entry c u v = true) : v.val ≤ m := by
      have := (rowHeight_gt c v.val).mpr ⟨u,v,Nat.le_refl _,hit⟩
      omega
    obtain ⟨u,v,lo,on⟩ := (rowHeight_gt c m).mp (by omega)
    exact ⟨⟨u,v,on,Nat.le_antisymm (upper u v on) lo⟩,upper⟩

/-- Clip an input interval before adding a nonnegative row displacement. -/
private def raised (n d : Nat) (p : Piece) : Option Piece :=
  let lo := max 0 p.lo
  let hi := min p.hi ((n : Int)-1)
  if h : lo ≤ hi then some ⟨lo + d, hi + d,by omega⟩ else none

private theorem raised_seed (n d : Nat) (p : Piece) (y : Int) :
    (∃ q, raised n d p = some q ∧ q.seed y = true) ↔
      0 ≤ y-d ∧ y-d < (n : Int) ∧ p.seed (y-d) = true := by
  simp only [raised,Piece.seed,interval,decide_eq_true_eq]
  split
  next h => simp; omega
  next h => simp; omega

/-- Translate only the clipped right axes. Empty boxes and overlaps may be
    retained without changing the represented relation. -/
def raiseRows (c : Cover l r) (d : Nat) : Cover l r :=
  c.map fun b => ⟨b.left,⟨b.right.runs.filterMap (raised r d)⟩⟩

private theorem raised_member (a : Slice r) (d : Nat) (v : Fin r) :
    member (⟨a.runs.filterMap (raised r d)⟩ : Slice r) v = true ↔
      ∃ w : Fin r, v.val = w.val+d ∧ member a w = true := by
  simp only [member,List.any_eq_true,List.mem_filterMap]
  constructor
  · rintro ⟨q,⟨p,hp,hq⟩,lit⟩
    obtain ⟨lo,hi,read⟩ := (raised_seed r d p v.val).mp ⟨q,hq,lit⟩
    let w : Fin r := ⟨((v.val : Int)-d).toNat,by omega⟩
    have wv : (w.val : Int) = v.val-d := Int.toNat_of_nonneg lo
    exact ⟨w,by omega,p,hp,wv ▸ read⟩
  · rintro ⟨w,eq,p,hp,read⟩
    have wv : (w.val : Int) = v.val-d := by omega
    obtain ⟨q,eq,lit⟩ := (raised_seed r d p v.val).mpr
      ⟨by omega,by have := w.isLt; omega,wv ▸ read⟩
    exact ⟨q,⟨p,hp,eq⟩,lit⟩

private theorem raiseRows_entry (c : Cover l r) (d : Nat) (u : Fin l) (v : Fin r) :
    entry (raiseRows c d) u v = true ↔ ∃ w : Fin r, v.val = w.val+d ∧ entry c u w = true := by
  simp only [raiseRows,entry,List.any_map,List.any_eq_true,Function.comp_apply,Bool.and_eq_true,raised_member]
  constructor
  · rintro ⟨b,hb,left,w,vw,right⟩
    exact ⟨w,vw,b,hb,left,right⟩
  · rintro ⟨w,vw,b,hb,left,right⟩
    exact ⟨b,hb,left,w,vw,right⟩

private theorem slot_as_entry (c : Cover l r) (x y : Int) :
    slot c x y = true ↔ ∃ u v, x = (u.val : Int) ∧ y = (v.val : Int) ∧ entry c u v = true := by
  constructor
  · intro hit
    unfold slot at hit
    split at hit
    next inside =>
      exact ⟨_,_,(Int.toNat_of_nonneg inside.1).symm,(Int.toNat_of_nonneg inside.2.2.1).symm,hit⟩
    next => contradiction
  · rintro ⟨u,v,rfl,rfl,on⟩
    exact (slot_fin ..).trans on

theorem raiseRows_slots (c : Cover l r) (d : Nat)
    (fits : ∀ u v, entry c u v = true → v.val+d < r) (lane row : Int) :
    slot c lane row = slot (raiseRows c d) lane (row+d) := by
  apply Bool.eq_iff_iff.mpr
  rw [slot_as_entry,slot_as_entry]
  constructor
  · rintro ⟨u,w,rfl,rfl,on⟩
    let v : Fin r := ⟨w.val+d,fits u w on⟩
    exact ⟨u,v,rfl,by simp [v],(raiseRows_entry ..).mpr ⟨w,rfl,on⟩⟩
  · rintro ⟨u,v,rfl,shift,on⟩
    obtain ⟨w,vw,hit⟩ := (raiseRows_entry ..).mp on
    exact ⟨u,w,rfl,by omega,hit⟩

private def retreat (r m t : Nat) := min (t/16) (r-1-m)

/-- Earliest clock attainable with the same finite slot dimensions. -/
def earliestTime (c : Cover l r) (t : Nat) : Nat :=
  match highestRow c with
  | none => 0
  | some m => t-16*retreat r m t

/-- Prepare the clock and a compact representative together, sharing the
    height scan. Semantically equal representatives can retain different boxes. -/
def earliestRep (c : Cover l r) (t : Nat) : Cover l r × Nat :=
  match highestRow c with
  | none => ([],0)
  | some m =>
    let d := retreat r m t
    (raiseRows c d,t-16*d)

theorem earliestRep_time (c : Cover l r) (t : Nat) :
    (earliestRep c t).2 = earliestTime c t := by
  cases h : highestRow c <;> simp [earliestRep,earliestTime,h]

theorem earliestRep_exact (c : Cover l r) (t : Nat) :
    (prepare c t).read = (prepare (earliestRep c t).1 (earliestRep c t).2).read := by
  have spec := highestRow_spec c
  cases h : highestRow c with
  | none =>
    simp only [h] at spec
    simp only [earliestRep,h]
    apply ((plane_dark_iff c t).mpr spec).trans
    apply Eq.symm
    apply (plane_dark_iff _ _).mpr
    rintro ⟨u,v,hit⟩
    simp [entry] at hit
  | some m =>
    simp only [h] at spec
    obtain ⟨⟨u,v,hv,eq⟩,upper⟩ := spec
    have room := v.isLt
    simp only [earliestRep,h]
    let d := retreat r m t
    have enough : 16*d ≤ t := by dsimp [d,retreat]; omega
    have sync : t%16 = (t-16*d)%16 := by omega
    have delta : rowShift t (t-16*d) = (d : Int) := by unfold rowShift; omega
    apply (plane_eq_iff_slot_shift _ _ _ _ sync).mpr
    rw [delta]
    apply raiseRows_slots
    intro i j lit
    have bound := upper i j lit
    dsimp [d,retreat]
    omega

theorem earliestTime_min (c b : Cover l r) (t s : Nat)
    (same : (prepare c t).read = (prepare b s).read) : earliestTime c t ≤ s := by
  have spec := highestRow_spec c
  cases h : highestRow c with
  | none => simp [earliestTime,h]
  | some m =>
    simp only [h] at spec
    obtain ⟨⟨u,v,lit,top⟩,_⟩ := spec
    have bit := (slot_fin c u v).trans lit
    have sync := clock_mod16_of_plane_eq c b t s ⟨_,_,bit⟩ same
    have shifted := (plane_eq_iff_slot_shift c b t s sync).mp same u.val v.val
    obtain ⟨_,w,_,eq,_⟩ := (slot_as_entry b _ _).mp (shifted.symm.trans bit)
    have bound := w.isLt
    have inside := v.isLt
    simp only [earliestTime,h,retreat]
    unfold rowShift at eq
    omega

theorem earliestTime_congr (a b : Cover l r) (s t : Nat)
    (eq : (prepare a s).read = (prepare b t).read) : earliestTime a s = earliestTime b t := by
  apply Nat.le_antisymm
  · rw [← earliestRep_time b t]
    exact earliestTime_min a _ s _ (eq.trans (earliestRep_exact b t))
  · rw [← earliestRep_time a s]
    exact earliestTime_min b _ t _ (eq.symm.trans (earliestRep_exact a s))

/-- Compare the clock and endpoint data of two already prepared representatives. -/
def sameRep (a b : Cover l r × Nat) : Bool :=
  a.2 == b.2 && sameSlots a.1 b.1 0

theorem sameRep_exact (a b : Cover l r) (s t : Nat) :
    sameRep (earliestRep a s) (earliestRep b t) = true ↔ (prepare a s).read = (prepare b t).read := by
  let A := earliestRep a s
  let B := earliestRep b t
  have eqA : (prepare a s).read = (prepare A.1 A.2).read := earliestRep_exact a s
  have eqB : (prepare b t).read = (prepare B.1 B.2).read := earliestRep_exact b t
  change (A.2 == B.2 && sameSlots A.1 B.1 0) = true ↔ _
  rw [Bool.and_eq_true,beq_iff_eq,sameSlots_iff]
  constructor
  · rintro ⟨clock,slots⟩
    apply eqA.trans
    apply Eq.trans _ eqB.symm
    rw [clock]
    apply (plane_eq_iff_slot_shift _ _ _ _ rfl).mpr
    simpa [rowShift] using slots
  · intro same
    have clock : A.2 = B.2 := (earliestRep_time ..).trans ((earliestTime_congr a b s t same).trans (earliestRep_time ..).symm)
    refine ⟨clock,?_⟩
    have eq := eqA.symm.trans (same.trans eqB)
    rw [clock] at eq
    simpa [rowShift] using (plane_eq_iff_slot_shift A.1 B.1 B.2 B.2 rfl).mp eq

open Words

/-- The compact endpoint height agrees with the most significant row of
    the packed reference. The scan itself uses only the rectangle endpoints. -/
theorem highestRow_pack (c : Cover l r) :
    highestRow c = if (packCover c).val = 0 then none else some ((packCover c).val.log2/l) := by
  let w := packCover c
  change highestRow c = if w.val = 0 then none else some (w.val.log2/l)
  have spec := highestRow_spec c
  have dark : ¬ RelationNonempty c ↔ w.val = 0 := by
    rw [← plane_dark_iff c 0,← wordPlane_pack,wordPlane_dark_iff]
  cases h : highestRow c with
  | none =>
    simp only [h] at spec
    rw [if_pos (dark.mp spec)]
  | some m =>
    simp only [h] at spec
    obtain ⟨⟨u,v,lit,top⟩,upper⟩ := spec
    have nz : w.val ≠ 0 := fun zero => (dark.mpr zero) ⟨u,v,lit⟩
    have lp : 0 < l := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    have boundBit {j : Nat} (bit : w.val.testBit j = true) : j ≤ w.val.log2 := by
      apply (Nat.le_log2 nz).mpr
      apply Nat.le_of_not_gt
      intro small
      simp [Nat.testBit_lt_two_pow small] at bit
    have indexFits : w.val.log2 < r*l := by
      rw [Nat.mul_comm r l]
      exact (Nat.log2_lt nz).mpr w.isLt
    obtain ⟨j,low,litHigh⟩ := Nat.ge_two_pow_implies_high_bit_true (Nat.log2_self_le nz)
    have atLog : j = w.val.log2 := Nat.le_antisymm (boundBit litHigh) low
    subst j
    let lane : Fin l := ⟨w.val.log2%l,Nat.mod_lt _ lp⟩
    let row : Fin r := ⟨w.val.log2/l,(Nat.div_lt_iff_lt_mul lp).mpr indexFits⟩
    have index : row.val*l+lane.val = w.val.log2 :=
      by change (w.val.log2/l)*l+w.val.log2%l = _; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hit : entry c lane row = true := (packCover_bit c lane row).symm.trans (index ▸ litHigh)
    have leTop := upper lane row hit
    have leWord := boundBit ((packCover_bit c u v).trans lit)
    rw [if_neg nz]
    apply congrArg some
    apply Nat.le_antisymm _ leTop
    apply (Nat.le_div_iff_mul_le lp).mpr
    rw [← top]
    omega

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider
