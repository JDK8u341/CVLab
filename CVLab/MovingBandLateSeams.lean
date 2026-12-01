import CVLab.MovingBandSeamProfiles

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

/-- Agreement in the vertical dependency interval suffices for a moving-band
    readout, even if the donors differ elsewhere in the band. -/
theorem run_read_congr_rows (rule : Rule) (a b : MovingBand width) (t x : Nat) (y : Int)
    (same : ∀ z, y-(t : Int) ≤ z → z ≤ y+(t : Int) → ∀ c, a.read c z = b.read c z) :
    (a.run rule t).read x y = (b.run rule t).read x y := by
  induction t generalizing x y with
  | zero => exact same y (by omega) (by omega) x
  | succ t prior =>
    rw [run,run]
    apply advance_read_congr
    intro row lower upper col
    apply prior col row
    intro z a b
    exact same z (by omega) (by omega)

/-- A vertical translation, optionally with reflection about the chosen origin. -/
def reindexRows (band : MovingBand width) (mirror : Bool) (origin : Int) : MovingBand width :=
  fun row col => band (if mirror then origin-row else row-origin) col

theorem reindexRows_read (band : MovingBand width) (mirror : Bool) (origin : Int) (x : Nat) (y : Int) :
    (band.reindexRows mirror origin).read x y = band.read x (if mirror then origin-y else y-origin) := by
  by_cases inside : x < width+1 <;> simp [read,reindexRows,inside]

private theorem reindexRows_advance (rule : Rule) (band : MovingBand width) (mirror : Bool) (origin : Int) :
    (band.reindexRows mirror origin).advance rule = (band.advance rule).reindexRows mirror origin := by
  funext y x
  let z := if mirror then origin-y else y-origin
  change rule ((band.reindexRows mirror origin).read (x.val+1) y)
    (verticalCount ((band.reindexRows mirror origin).read x.val) y +
     sideCount ((band.reindexRows mirror origin).read (x.val+1)) y +
     verticalCount ((band.reindexRows mirror origin).read (x.val+2)) y) =
    rule (band.read (x.val+1) z)
      (verticalCount (band.read x.val) z + sideCount (band.read (x.val+1)) z +
      verticalCount (band.read (x.val+2)) z)
  cases mirror with
  | false =>
    simp only [z,verticalCount,sideCount,reindexRows_read,Bool.false_eq_true,if_false]
    rw [show y-1-origin = y-origin-1 by omega,show y+1-origin = y-origin+1 by omega]
  | true =>
    simp only [z,verticalCount,sideCount,reindexRows_read,if_true,tripleCount]
    rw [show origin-(y-1) = origin-y+1 by omega,show origin-(y+1) = origin-y-1 by omega]
    ac_rfl

theorem reindexRows_run (rule : Rule) (band : MovingBand width) (mirror : Bool) (origin : Int) (time : Nat) :
    (band.reindexRows mirror origin).run rule time = (band.run rule time).reindexRows mirror origin := by
  induction time with
  | zero => rfl
  | succ t prior => rw [run,prior,reindexRows_advance,run]

/-- The delay parameter is one less than the first generation that can
    distinguish the nonzero lower donor from the empty donor. -/
def lateLow (k : Nat) : MovingBand (2*k+1) :=
  ((filledRow (2*k)).reindexRows false (-((k : Int)+1))).padRight (by omega)

def lateHigh (k : Nat) : MovingBand (2*k+1) :=
  (filledRow (2*k+1)).reindexRows true ((k : Int)+1)

private def emptyBand (width : Nat) : MovingBand width := fun _ _ => false

private theorem empty_read (width x : Nat) (y : Int) : (emptyBand width).read x y = false := by
  simp [emptyBand,read]

private theorem empty_run (rule : Rule) (quiet : rule false 0 = false) (width : Nat) (t : Nat) :
    (emptyBand width).run rule t = emptyBand width := by
  induction t with
  | zero => rfl
  | succ t prior =>
    rw [run,prior]
    funext y x
    change rule ((emptyBand width).read (x.val+1) y)
      (verticalCount ((emptyBand width).read x.val) y +
       sideCount ((emptyBand width).read (x.val+1)) y +
       verticalCount ((emptyBand width).read (x.val+2)) y) = false
    simp only [verticalCount,sideCount,empty_read]
    exact quiet

private theorem filledRow_off (width x : Nat) (y : Int) (off : y ≠ 0) :
    (filledRow width).read x y = false := by
  by_cases inside : x < width+1 <;> simp [read,filledRow,inside,off]

private theorem lateLow_off (k x : Nat) (y : Int) (off : y ≠ -((k : Int)+1)) :
    (lateLow k).read x y = false := by
  rw [lateLow,read_padRight,reindexRows_read,if_neg (by decide)]
  exact filledRow_off _ _ _ (by omega)

private theorem lateHigh_off (k x : Nat) (y : Int) (off : y ≠ (k : Int)+1) :
    (lateHigh k).read x y = false := by
  rw [lateHigh,reindexRows_read,if_pos rfl]
  exact filledRow_off _ _ _ (by omega)

private theorem single_row_safe (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (mark : Int) (xaway : (width : Int) < 2*mark ∨ (width : Int) < -2*mark)
    (confined : ∀ x y, y ≠ mark → band.read x y = false) :
    band.PermanentlyQuiet rule 0 := by
  have wedge : band.InWedge mark mark := by
    intro x y live
    have onRow : y = mark := by
      by_cases h : y = mark
      · exact h
      · rw [confined x y h] at live
        contradiction
    have inside : x < width+1 := by
      by_cases h : x < width+1
      · exact h
      · rw [read,dif_neg h] at live
        contradiction
    omega
  intro t x
  cases lit : (band.run rule t).read x 0 with
  | false => rfl
  | true =>
    have ⟨low,high⟩ := wedge.run rule supported t x 0 lit
    omega

theorem lateLow_safe (rule : Rule) (supported : rule = life ∨ rule = highLife) (k : Nat) :
    (lateLow k).PermanentlyQuiet rule 0 :=
  single_row_safe rule supported _ (-((k : Int)+1)) (.inr (by omega)) (lateLow_off k)

theorem lateHigh_safe (rule : Rule) (supported : rule = life ∨ rule = highLife) (k : Nat) :
    (lateHigh k).PermanentlyQuiet rule 0 :=
  single_row_safe rule supported _ ((k : Int)+1) (.inl (by omega)) (lateHigh_off k)

private theorem lateLow_tip (rule : Rule) (supported : rule = life ∨ rule = highLife) (k x : Nat) :
    ((lateLow k).run rule k).read x (-1) = true ↔ x = 0 := by
  have quiet : rule false 0 = false := by rcases supported with rfl|rfl <;> decide
  rw [lateLow,padRight_run rule quiet,read_padRight,reindexRows_run,reindexRows_read,if_neg (by decide),
    show (-1 : Int)-(-((k : Int)+1)) = (k : Int) by omega,filledRow_tip rule supported]
  omega

private theorem lateHigh_tip (rule : Rule) (supported : rule = life ∨ rule = highLife) (k x : Nat) :
    ((lateHigh k).run rule k).read x 1 = true ↔ x ≤ 1 := by
  rw [lateHigh,reindexRows_run,reindexRows_read,if_pos rfl,
    show (k : Int)+1-1 = (k : Int) by omega,filledRow_tip rule supported]
  omega

/-- The seam stays dark through the supplied prefix and then lights on the
    next step, although each donor is permanently dark along the seam. -/
theorem late_stitch (rule : Rule) (supported : rule = life ∨ rule = highLife) (k : Nat) :
    let joined := stitch 0 (lateLow k) (lateHigh k)
    (∀ t, t ≤ k → (joined.run rule t).QuietRow 0) ∧
      (joined.run rule (k+1)).read 0 0 = true := by
  let joined := stitch 0 (lateLow k) (lateHigh k)
  have quiet : rule false 0 = false := by rcases supported with rfl|rfl <;> decide
  have early (t : Nat) (checked : t ≤ k) (x : Nat) : (joined.run rule t).read x 0 = false := by
    rw [← empty_read (2*k+1) x 0,← empty_run rule quiet (2*k+1) t]
    apply run_read_congr_rows
    intro y lower upper col
    rw [empty_read]
    unfold joined
    rw [stitch_read]
    split
    · exact lateLow_off k col y (by omega)
    · exact lateHigh_off k col y (by omega)
  have below (x : Nat) : (joined.run rule k).read x (-1) = ((lateLow k).run rule k).read x (-1) := by
    apply run_read_congr_rows
    intro y _ upper col
    unfold joined
    rw [stitch_read]
    split
    · rfl
    · rw [lateHigh_off k col y (by omega),lateLow_off k col y (by omega)]
  have above (x : Nat) : (joined.run rule k).read x 1 = ((lateHigh k).run rule k).read x 1 := by
    apply run_read_congr_rows
    intro y lower _ col
    unfold joined
    rw [stitch_read]
    split
    · rw [lateLow_off k col y (by omega),lateHigh_off k col y (by omega)]
    · rfl
  refine ⟨early,?_⟩
  have same : ((joined.run rule k).advance rule).read 0 0 =
      ((stitch 0 ((lateLow k).run rule k) ((lateHigh k).run rule k)).advance rule).read 0 0 := by
    apply advance_read_congr
    intro y low high x
    have location : y = -1 ∨ y = 0 ∨ y = 1 := by omega
    rcases location with rfl|rfl|rfl
    · rw [stitch_read,if_pos (by decide),below]
    · rw [stitch_read,if_pos (by decide),early k (by omega) x,lateLow_safe rule supported k k x]
    · rw [stitch_read,if_neg (by decide),above]
  let x : Fin (2*k+1+1) := ⟨0,by omega⟩
  change ((joined.run rule k).advance rule).read 0 0 = true
  rw [same]
  change ((stitch 0 ((lateLow k).run rule k) ((lateHigh k).run rule k)).advance rule).read x.val 0 = true
  rw [read,dif_pos x.isLt,advance_at_cut rule 0 _ _ (lateLow_safe rule supported k k)]
  have a1 : ((lateLow k).run rule k).read 1 (-1) = false :=
    Bool.eq_false_iff.mpr (fun h => by have := (lateLow_tip rule supported k 1).mp h; omega)
  have a2 : ((lateLow k).run rule k).read 2 (-1) = false :=
    Bool.eq_false_iff.mpr (fun h => by have := (lateLow_tip rule supported k 2).mp h; omega)
  have b2 : ((lateHigh k).run rule k).read 2 1 = false :=
    Bool.eq_false_iff.mpr (fun h => by have := (lateHigh_tip rule supported k 2).mp h; omega)
  have a0 := (lateLow_tip rule supported k 0).mpr rfl
  have b0 := (lateHigh_tip rule supported k 0).mpr (by omega)
  have b1 := (lateHigh_tip rule supported k 1).mpr (by omega)
  simp only [x,Fin.val_mk,Nat.zero_add,contribution,show (0 : Int)-1 = -1 from rfl,
    show (0 : Int)+1 = 1 from rfl,a0,a1,a2,b0,b1,b2]
  rcases supported with rfl|rfl <;> decide

theorem lateLow_prefix (rule : Rule) (supported : rule = life ∨ rule = highLife) (k t x : Nat)
    (earlier : t < k) (y : Int) (lower : -1 ≤ y) (upper : y ≤ 1) :
    ((lateLow k).run rule t).read x y = false := by
  have quiet : rule false 0 = false := by rcases supported with rfl|rfl <;> decide
  rw [← empty_read (2*k+1) x y,← empty_run rule quiet (2*k+1) t]
  apply run_read_congr_rows
  intro row low high col
  rw [empty_read]
  exact lateLow_off k col row (by omega)

/-- Initial certification as quiet plus a truncated list of all three
    nearby rows still fails to determine compatibility with a fixed donor. -/
theorem no_early_decoder (rule : Rule) (supported : rule = life ∨ rule = highLife) (k : Nat)
    (decode : (Fin k → Fin 3 → Fin (2*k+1+1) → Bool) → Bool)
    (exactly : ∀ lower : MovingBand (2*k+1), lower.PermanentlyQuiet rule 0 →
      decode (fun t r x => lower.run rule t.val ((r.val : Int)-1) x) =
        checkPair rule 0 lower (lateHigh k)) : False := by
  have quiet : rule false 0 = false := by rcases supported with rfl|rfl <;> decide
  have blank : (emptyBand (2*k+1)).PermanentlyQuiet rule 0 := by
    intro t x
    rw [empty_run rule quiet,empty_read]
  have high := (checkSeparator_exact rule supported _ _).mpr (lateHigh_safe rule supported k)
  have solo : stitch 0 (emptyBand (2*k+1)) (lateHigh k) = lateHigh k := by
    funext y x
    by_cases low : y ≤ 0
    · have absent := lateHigh_off k x.val y (by omega)
      rw [read,dif_pos x.isLt] at absent
      simp [stitch,low,emptyBand,absent]
    · simp [stitch,low]
  have legal : checkPair rule 0 (emptyBand (2*k+1)) (lateHigh k) = true := by
    have lo := (checkSeparator_exact rule supported _ _).mpr blank
    simp [checkPair,lo,high,solo]
  have illegal : checkPair rule 0 (lateLow k) (lateHigh k) = false := by
    apply Bool.eq_false_iff.mpr
    intro passed
    simp only [checkPair,Bool.and_eq_true] at passed
    have dead := (checkSeparator_exact rule supported _ _).mp passed.2 (k+1) 0
    have lit := (late_stitch rule supported k).2
    rw [lit] at dead
    contradiction
  have same : (fun (t : Fin k) (r : Fin 3) (x : Fin (2*k+1+1)) =>
      (lateLow k).run rule t.val ((r.val : Int)-1) x) =
      (fun (t : Fin k) (r : Fin 3) (x : Fin (2*k+1+1)) =>
        (emptyBand (2*k+1)).run rule t.val ((r.val : Int)-1) x) := by
    funext t r x
    have rBound := r.isLt
    have off := lateLow_prefix rule supported k t.val x.val t.isLt ((r.val : Int)-1) (by omega) (by omega)
    simpa [read,x.isLt,empty_run rule quiet,emptyBand] using off
  have decision := (exactly (lateLow k) (lateLow_safe rule supported k)).symm.trans
    ((congrArg decode same).trans (exactly _ blank))
  rw [legal,illegal] at decision
  contradiction

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand
