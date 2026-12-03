import CVLab.RectangleGliderEarliest

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider

open CausalColumnSeam.ExteriorCut.BlankWestRuns (Piece interval)

private def flipRow (r : Nat) (y : Int) := (r : Int)-1-y
private def flipIndex (v : Fin r) : Fin r := ⟨r-1-v.val,by have := v.isLt; omega⟩

private theorem flip_coord (v : Fin r) : ((flipIndex v).val : Int) = flipRow r v.val := by
  have := v.isLt
  dsimp [flipIndex,flipRow]
  omega

private theorem flip_twice (r : Nat) (y : Int) : flipRow r (flipRow r y) = y := by dsimp [flipRow]; omega

private theorem flipIndex_twice (v : Fin r) : flipIndex (flipIndex v) = v := by
  apply Fin.ext
  dsimp [flipIndex]
  have := v.isLt
  omega

private def reflectPiece (r : Nat) (p : Piece) : Piece :=
  ⟨flipRow r p.hi,flipRow r p.lo,by have := p.nonempty; dsimp [flipRow]; omega⟩

private def reflectRows (c : Cover l r) : Cover l r :=
  c.map fun b => ⟨b.left,⟨b.right.runs.map (reflectPiece r)⟩⟩

private theorem reflect_axis (a : Slice r) (v : Fin r) :
    member (⟨a.runs.map (reflectPiece r)⟩ : Slice r) v = member a (flipIndex v) := by
  unfold member
  rw [List.any_map]
  apply congrArg (List.any a.runs)
  funext p
  change decide (_ ∧ _) = decide (_ ∧ _)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  dsimp only [reflectPiece]
  rw [flip_coord]
  dsimp [flipRow]
  omega

private theorem reflect_entry (c : Cover l r) (u : Fin l) (v : Fin r) :
    entry (reflectRows c) u v = entry c u (flipIndex v) := by
  simp only [reflectRows,entry,List.any_map,Function.comp_def,reflect_axis]

private theorem reflect_slot (c : Cover l r) (x y : Int) :
    slot (reflectRows c) x (flipRow r y) = slot c x y := by
  unfold slot
  split
  next h =>
    have fy := h.2.2
    dsimp [flipRow] at fy
    have inRange : 0 ≤ x ∧ x.toNat < l ∧ 0 ≤ y ∧ y.toNat < r := by omega
    rw [dif_pos inRange,reflect_entry]
    congr 1
    apply Fin.ext
    dsimp [flipIndex,flipRow]
    omega
  next h =>
    have out : ¬ (0 ≤ x ∧ x.toNat < l ∧ 0 ≤ y ∧ y.toNat < r) := by dsimp [flipRow] at h; omega
    rw [dif_neg out]

private def clippedHeight (r : Nat) (p : Piece) : Nat :=
  let hi := min p.hi ((r : Int)-1)
  if max 0 p.lo ≤ hi then hi.toNat+1 else 0

private def reflectedHeight (c : Cover l r) : Nat :=
  c.foldl (fun acc b =>
    let left := b.left.runs.any fun p => clippedHeight l p != 0
    let right := if left then
      b.right.runs.foldl (fun best p => max best (clippedHeight r (reflectPiece r p))) 0
      else 0
    max acc right) 0

private theorem maximum_zero (xs : List Piece) (n : Nat) (acc : Nat) :
    xs.foldl (fun v p => max v (clippedHeight n p)) acc = 0 ↔
      acc = 0 ∧ xs.any (fun p => clippedHeight n p != 0) = false := by
  induction xs generalizing acc with
  | nil => simp
  | cons p xs ih =>
    have atZero : max acc (clippedHeight n p) = 0 ↔ acc = 0 ∧ clippedHeight n p = 0 := by omega
    simp [ih,atZero,and_assoc]

private theorem height_eq (c : Cover l r) : reflectedHeight c = rowHeight (reflectRows c) := by
  let measure (b : Box l r) :=
    if b.left.runs.foldl (fun best p => max best (clippedHeight l p)) 0 = 0 then 0
    else b.right.runs.foldl (fun best p => max best (clippedHeight r p)) 0
  change _ = (c.map (fun b => (⟨b.left,⟨b.right.runs.map (reflectPiece r)⟩⟩ : Box l r))).foldl
    (fun acc b => max acc (measure b)) 0
  simp only [List.foldl_map,measure,maximum_zero,true_and]
  unfold reflectedHeight
  congr 1
  funext acc b
  cases b.left.runs.any (fun p => clippedHeight l p != 0) <;> rfl

/-- Scan each box directly. The left-axis search stops at the first live
    interval. Each live box contributes the reflected heights of its right
    intervals, without constructing a second cover or any list of slots. -/
def lowestRow (c : Cover l r) : Option Nat :=
  match reflectedHeight c with
  | 0 => none
  | n+1 => some (r-1-n)

private theorem lowest_mirror (c : Cover l r) :
    lowestRow c = (highestRow (reflectRows c)).map (r-1-·) := by
  rw [lowestRow,height_eq,highestRow]
  cases rowHeight (reflectRows c) <;> rfl

theorem lowestRow_spec (c : Cover l r) :
    match lowestRow c with
    | none => ¬ RelationNonempty c
    | some m => (∃ u v, entry c u v = true ∧ v.val = m) ∧
        ∀ u v, entry c u v = true → m ≤ v.val := by
  have spec := highestRow_spec (reflectRows c)
  rw [lowest_mirror]
  cases h : highestRow (reflectRows c) with
  | none =>
    simp only [h] at spec
    rintro ⟨u,v,hit⟩
    exact spec ⟨u,flipIndex v,by rwa [reflect_entry,flipIndex_twice]⟩
  | some hi =>
    simp only [h] at spec
    obtain ⟨⟨u,v,hit,atHi⟩,highest⟩ := spec
    refine ⟨⟨u,flipIndex v,by rwa [reflect_entry] at hit,by simp [flipIndex,atHi]⟩,?_⟩
    intro i j lit
    have mirrored : entry (reflectRows c) i (flipIndex j) = true := by rwa [reflect_entry,flipIndex_twice]
    have up := highest i (flipIndex j) mirrored
    dsimp [flipIndex] at up
    have := j.isLt
    change r-1-hi ≤ j.val
    omega

private def lowerPiece (r d : Nat) (p : Piece) : Option Piece :=
  let lo := max 0 p.lo
  let hi := min p.hi ((r : Int)-1)
  if ok : lo ≤ hi then some ⟨lo-d,hi-d,by omega⟩ else none

/-- Clip before translating down. The executable transformation makes one pass
    over the right-axis intervals and shares each original left axis. -/
def lowerRows (c : Cover l r) (d : Nat) : Cover l r :=
  c.map fun b => ⟨b.left,⟨b.right.runs.filterMap (lowerPiece r d)⟩⟩

private theorem lower_as_mirrored (c : Cover l r) (d : Nat) :
    lowerRows c d = reflectRows (raiseRows (reflectRows c) d) := by
  simp only [lowerRows,reflectRows,raiseRows,List.map_map,Function.comp_def,List.filterMap_map,List.map_filterMap]
  apply congrArg (fun f => c.map f)
  funext b
  congr 2
  apply congrArg (fun f => b.right.runs.filterMap f)
  funext p
  let a := reflectPiece r p
  let lo := max 0 a.lo
  let hi := min a.hi ((r : Int)-1)
  change lowerPiece r d p = (if h : lo ≤ hi then some (⟨lo+d,hi+d,by omega⟩ : Piece) else none).map (reflectPiece r)
  dsimp only [lowerPiece]
  dsimp [lo,hi,a,reflectPiece,flipRow]
  split <;> split <;> first | rfl | omega | congr 2 <;> dsimp [flipRow] <;> omega


theorem lowerRows_slots (c : Cover l r) (d : Nat) (fits : ∀ u v, entry c u v = true → d ≤ v.val)
    (lane row : Int) : slot c lane row = slot (lowerRows c d) lane (row-d) := by
  have room (u : Fin l) (v : Fin r) (on : entry (reflectRows c) u v = true) : v.val+d < r := by
    rw [reflect_entry] at on
    have low := fits u (flipIndex v) on
    dsimp [flipIndex] at low
    have := v.isLt
    omega
  have eq := raiseRows_slots (reflectRows c) d room lane (flipRow r row)
  rw [reflect_slot] at eq
  have back : row-d = flipRow r (flipRow r row+d) := by dsimp [flipRow]; omega
  rw [back,lower_as_mirrored,reflect_slot]
  exact eq

/-- A bounded representation has no last clock when its plane is entirely dark. -/
def latestTime (c : Cover l r) (t : Nat) : Option Nat := (lowestRow c).map (t+16*·)

def latestRep (c : Cover l r) (t : Nat) : Option (Cover l r × Nat) :=
  (lowestRow c).map fun m => (lowerRows c m,t+16*m)

theorem lowerRows_plane (c : Cover l r) (d t : Nat) (fits : ∀ u v, entry c u v = true → d ≤ v.val) :
    (prepare c t).read = (prepare (lowerRows c d) (t+16*d)).read := by
  apply (plane_eq_iff_slot_shift _ _ _ _ (by omega)).mpr
  have shift : rowShift t (t+16*d) = -(d : Int) := by dsimp [rowShift]; omega
  intro lane row
  simpa only [shift,Int.sub_eq_add_neg] using lowerRows_slots c d fits lane row

theorem latestRep_exact (c : Cover l r) (t : Nat) :
    match latestRep c t with
    | none => ∀ s, (prepare c s).read = (fun _ => false)
    | some (b,s) => (prepare c t).read = (prepare b s).read := by
  have spec := lowestRow_spec c
  unfold latestRep
  cases h : lowestRow c with
  | none =>
    rw [h] at spec
    exact fun s => (plane_dark_iff c s).mpr spec
  | some m =>
    rw [h] at spec
    exact lowerRows_plane c m t spec.2

/-- Every representation with a bounded row domain has nonnegative occupied
    row indices, even if its domain dimensions differ from the source. -/
theorem latestTime_max (c : Cover l r) (b : Cover l' r') (t s m : Nat) (least : lowestRow c = some m)
    (same : (prepare c t).read = (prepare b s).read) : s ≤ t+16*m := by
  have spec := lowestRow_spec c
  rw [least] at spec
  obtain ⟨⟨u,v,hit,atLow⟩,_⟩ := spec
  have bit := (slot_fin c u v).trans hit
  have sync := clock_mod16_of_plane_eq c b t s ⟨_,_,bit⟩ same
  have shifted := (plane_eq_iff_slot_shift c b t s sync).mp same u.val v.val
  have ge : 0 ≤ (v.val : Int)+rowShift t s := by
    apply Int.le_of_not_gt
    intro neg
    rw [slot_outside b _ _ (Or.inr (Or.inr (Or.inl neg)))] at shifted
    simp [bit] at shifted
  unfold rowShift at ge
  omega

private theorem raise_to_time (c : Cover l r) (t s : Nat) (on : RelationNonempty c)
    (earlier : s ≤ t) (sync : t%16 = s%16) (fits : earliestTime c t ≤ s) :
    (prepare c t).read = (prepare (raiseRows c ((t-s)/16)) s).read := by
  have top := highestRow_spec c
  cases h : highestRow c with
  | none =>
    rw [h] at top
    exact False.elim (top on)
  | some k =>
    rw [h] at top
    rw [earliestTime,h] at fits
    change t-16*min (t/16) (r-1-k) ≤ s at fits
    have ⟨⟨i,j,_,topRow⟩,upper⟩ := top
    have inside := j.isLt
    have room (u : Fin l) (v : Fin r) (active : entry c u v = true) : v.val+(t-s)/16 < r := by
      have below := upper u v active
      omega
    apply (plane_eq_iff_slot_shift _ _ _ _ sync).mpr
    have delta : rowShift t s = (((t-s)/16 : Nat) : Int) := by dsimp [rowShift]; omega
    intro lane row
    rw [delta]
    exact raiseRows_slots c _ room lane row

/-- Every candidate clock is allowed for a dark plane. For a nonempty plane
    the attainable clocks form one residue class between two inclusive endpoints. -/
theorem clock_range_iff (c : Cover l r) (t s : Nat) :
    (∃ b : Cover l r, (prepare c t).read = (prepare b s).read) ↔
      match lowestRow c with
      | none => True
      | some m => t%16 = s%16 ∧ earliestTime c t ≤ s ∧ s ≤ t+16*m := by
  have spec := lowestRow_spec c
  cases low : lowestRow c with
  | none =>
    rw [low] at spec
    exact ⟨fun _ => trivial,fun _ => ⟨c,((plane_dark_iff c t).mpr spec).trans ((plane_dark_iff c s).mpr spec).symm⟩⟩
  | some m =>
    rw [low] at spec
    obtain ⟨⟨i,j,hit,_⟩,bound⟩ := spec
    have on : RelationNonempty c := ⟨i,j,hit⟩
    constructor
    · rintro ⟨b,same⟩
      exact ⟨clock_mod16_of_plane_eq c b t s ((slot_witness_iff c).mpr on) same,
        earliestTime_min c b t s same,latestTime_max c b t s m low same⟩
    · rintro ⟨sync,early,late⟩
      by_cases after : t ≤ s
      · let d := (s-t)/16
        have room (u : Fin l) (v : Fin r) (bit : entry c u v = true) : d ≤ v.val := by
          have lower := bound u v bit
          dsimp [d]; omega
        have clock : s = t+16*d := by dsimp [d]; omega
        exact ⟨lowerRows c d,clock ▸ lowerRows_plane c d t room⟩
      · exact ⟨_,raise_to_time c t s on (by omega) sync early⟩

/-- Reconstruct a cover at a requested clock, or report that none can fit
    these dimensions. The result uses translated endpoint lists only. -/
def coverAtClock (c : Cover l r) (t s : Nat) : Option (Cover l r) :=
  match lowestRow c with
  | none => some []
  | some m =>
    if t%16 ≠ s%16 then none
    else if t ≤ s then
      if s ≤ t+16*m then some (lowerRows c ((s-t)/16)) else none
    else
      if earliestTime c t ≤ s then some (raiseRows c ((t-s)/16)) else none

theorem coverAtClock_sound (c : Cover l r) (t s : Nat) (b : Cover l r)
    (found : coverAtClock c t s = some b) : (prepare c t).read = (prepare b s).read := by
  have spec := lowestRow_spec c
  unfold coverAtClock at found
  cases low : lowestRow c with
  | none =>
    rw [low] at spec found
    cases found
    exact ((plane_dark_iff c t).mpr spec).trans
      ((plane_dark_iff [] s).mpr (by rintro ⟨i,j,hit⟩; contradiction)).symm
  | some m =>
    rw [low] at spec found
    dsimp only at found
    obtain ⟨⟨i,j,hit,_⟩,bound⟩ := spec
    split at found
    · contradiction
    next phase =>
      have sync := Classical.not_not.mp phase
      split at found
      next after =>
        split at found
        next fits =>
          cases found
          let d := (s-t)/16
          have room (u : Fin l) (v : Fin r) (bit : entry c u v = true) : d ≤ v.val := by
            have lower := bound u v bit
            dsimp [d]; omega
          have atTime : t+16*d = s := by dsimp [d]; omega
          have sound := lowerRows_plane c d t room
          rw [atTime] at sound
          exact sound
        next => contradiction
      next before =>
        split at found
        next fits => cases found; exact raise_to_time c t s ⟨i,j,hit⟩ (by omega) sync fits
        next => contradiction

theorem coverAtClock_complete (c : Cover l r) (t s : Nat) :
    (coverAtClock c t s).isSome = true ↔ ∃ b : Cover l r, (prepare c t).read = (prepare b s).read := by
  rw [clock_range_iff]
  unfold coverAtClock
  cases h : lowestRow c with
  | none => simp
  | some m =>
    have early := earliestTime_min c c t t rfl
    by_cases sync : t%16 = s%16
    · by_cases later : t ≤ s <;> simp [sync,later] <;> omega
    · simp [sync]

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider
