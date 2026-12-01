import CVLab.ThinArmUnclamped
import CVLab.MovingBandSeamCapacity
import CVLab.FiniteBoard

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand.DelayedProbe

def lower : List Point := [(0,-2),(1,-2),(2,-2)]
def lowerNext : List Point := [(1,-3),(1,-2),(1,-1)]
def upper : List Point := [(0,2),(1,2),(2,2),(3,2)]
def upperNext : List Point := [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3)]
def upperFixed : List Point := [(0,2),(1,1),(1,3),(2,1),(2,3),(3,2)]

def rule (high : Bool) := if high then highLife else life

private theorem quiet (high : Bool) : rule high false 0 = false := by cases high <;> decide

private def same (a b : List Point) : Bool := a.all b.contains && b.all a.contains

private theorem same_exact (a b : List Point) (check : same a b = true) :
    finitePattern a = finitePattern b := by
  have ⟨left,right⟩ := Bool.and_eq_true_iff.mp check
  funext p
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun yes => List.all_eq_true.mp left p (List.contains_iff_mem.mp yes),
    fun yes => List.all_eq_true.mp right p (List.contains_iff_mem.mp yes)⟩

theorem small_orbits (high : Bool) :
    step (rule high) (finitePattern lower) = finitePattern lowerNext ∧
    step (rule high) (finitePattern lowerNext) = finitePattern lower ∧
    step (rule high) (finitePattern upper) = finitePattern upperNext ∧
    step (rule high) (finitePattern upperNext) = finitePattern upperFixed ∧
    step (rule high) (finitePattern upperFixed) = finitePattern upperFixed := by
  have each (a b : List Point) (h : same (sparsePlaneStep (rule high) a) b = true) :
      step (rule high) (finitePattern a) = finitePattern b :=
    (sparsePlaneStep_exact _ (quiet high) _).symm.trans (same_exact _ _ h)
  refine ⟨each _ _ ?_,each _ _ ?_,each _ _ ?_,each _ _ ?_,each _ _ ?_⟩ <;>
    cases high <;> decide +kernel

private theorem supported (high : Bool) : rule high = life ∨ rule high = highLife := by
  cases high
  · exact Or.inl rfl
  · exact Or.inr rfl

private def seamBlank (cells : List Point) : Bool := cells.all fun p => p.2 != 0

private theorem seamBlank_exact (cells : List Point) (off : seamBlank cells = true) (x : Int) :
    finitePattern cells (x,0) = false := by
  apply Bool.eq_false_iff.mpr
  intro lit
  have inside : (x,0) ∈ cells := List.contains_iff_mem.mp lit
  have notZero := List.all_eq_true.mp off (x,0) inside
  contradiction

private theorem lower_orbit (high : Bool) (t : Nat) :
    evolve (rule high) t (finitePattern lower) = finitePattern lower ∨
      evolve (rule high) t (finitePattern lower) = finitePattern lowerNext := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t prior =>
    rw [evolve]
    rcases prior with now|now <;> rw [now]
    · exact Or.inr (small_orbits high).1
    · exact Or.inl (small_orbits high).2.1

private theorem upper_orbit (high : Bool) (t : Nat) :
    evolve (rule high) t (finitePattern upper) = finitePattern upper ∨
      evolve (rule high) t (finitePattern upper) = finitePattern upperNext ∨
      evolve (rule high) t (finitePattern upper) = finitePattern upperFixed := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t prior =>
    rw [evolve]
    rcases prior with now|now|now <;> rw [now]
    · exact Or.inr (Or.inl (small_orbits high).2.2.1)
    · exact Or.inr (Or.inr (small_orbits high).2.2.2.1)
    · exact Or.inr (Or.inr (small_orbits high).2.2.2.2)

private def cellBound (cells : List Point) : Bool := cells.all fun p => decide (0 ≤ p.1 ∧ p.1 ≤ 3)

private theorem cellBound_exact (cells : List Point) (bound : cellBound cells = true)
    (p : Point) (lit : finitePattern cells p = true) : 0 ≤ p.1 ∧ p.1 ≤ 3 :=
  of_decide_eq_true (List.all_eq_true.mp bound p (List.contains_iff_mem.mp lit))

private def seed (width start : Nat) (cells : List Point) : MovingBand width :=
  project (finitePattern cells) (-(start : Int))

private theorem seed_east (width start : Nat) (cells : List Point) (bound : cellBound cells = true) :
    (seed width start cells).EastOf start := by
  intro x before y
  by_cases inside : x < width+1
  · rw [read,dif_pos inside]
    apply Bool.eq_false_iff.mpr
    intro lit
    have ge := (cellBound_exact cells bound _ lit).1
    change 0 ≤ -(start : Int)+(x : Int) at ge
    omega
  · exact dif_neg inside

private theorem seed_run (high : Bool) (width start : Nat) (fits : start+3 ≤ width)
    (cells : List Point) (bound : cellBound cells = true) (t x : Nat) (y : Int) :
    ((seed width start cells).run (rule high) t).read x y =
      evolve (rule high) t (finitePattern cells) (-(start : Int)+(t : Int)+(x : Int),y) := by
  apply run_project_exact (rule high) (quiet high)
  intro p far
  apply Bool.eq_false_iff.mpr
  intro lit
  have le := (cellBound_exact cells bound p lit).2
  omega

def eastDonor (width start : Nat) (late : Bool) : MovingBand width :=
  seed width start (if late then lower else [])

def eastProbe (width start : Nat) : MovingBand width := seed width start upper

theorem eastDonor_east (width start : Nat) (late : Bool) :
    (eastDonor width start late).EastOf start := by
  apply seed_east
  cases late <;> decide

theorem eastProbe_east (width start : Nat) : (eastProbe width start).EastOf start :=
  seed_east width start upper (by decide)

theorem eastDonor_quiet (high : Bool) (width start : Nat) (fits : start+3 ≤ width) (late : Bool) :
    (eastDonor width start late).PermanentlyQuiet (rule high) 0 := by
  cases late
  · have same : eastDonor width start false = fun _ _ => false := by rfl
    rw [same]
    exact empty_quiet width _ (quiet high) _
  · intro t x
    rw [eastDonor,if_pos rfl,seed_run high width start fits lower (by decide)]
    rcases lower_orbit high t with now|now <;> rw [now]
    · exact seamBlank_exact lower (by decide) _
    · exact seamBlank_exact lowerNext (by decide) _

theorem eastProbe_quiet (high : Bool) (width start : Nat) (fits : start+3 ≤ width) :
    (eastProbe width start).PermanentlyQuiet (rule high) 0 := by
  intro t x
  rw [eastProbe,seed_run high width start fits upper (by decide)]
  rcases upper_orbit high t with now|now|now <;> rw [now]
  · exact seamBlank_exact upper (by decide) _
  · exact seamBlank_exact upperNext (by decide) _
  · exact seamBlank_exact upperFixed (by decide) _

private theorem eastJoin (width start : Nat) (late : Bool) :
    stitch 0 (eastDonor width start late) (eastProbe width start) =
      seed width start ((if late then lower else []) ++ upper) := by
  funext y x
  let p : Point := (-(start : Int)+(x.val : Int),y)
  have above : ∀ q ∈ upper, 0 < q.2 := by
    intro q inside
    exact of_decide_eq_true (List.all_eq_true.mp (show upper.all (fun q => decide (0 < q.2)) = true by decide) q inside)
  have below : ∀ q ∈ (if late then lower else []), q.2 ≤ 0 := by
    intro q inside
    apply of_decide_eq_true
    apply List.all_eq_true.mp _ q inside
    cases late <;> decide
  change (if y ≤ 0 then finitePattern (if late then lower else []) p else finitePattern upper p) =
    finitePattern ((if late then lower else []) ++ upper) p
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern,List.contains_iff_mem,List.mem_append]
  by_cases side : y ≤ 0
  · have miss : p ∉ upper := fun inUpper => by have := above p inUpper; change 0 < y at this; omega
    simp [side,miss]
  · have miss : p ∉ (if late then lower else []) := fun inLower => by
      have := below p inLower
      change y ≤ 0 at this
      omega
    simp [side,miss]

theorem east_first_blank (high : Bool) (width start : Nat) (fits : start+3 ≤ width) (late : Bool)
    (t : Nat) (early : t < 2) (x : Nat) :
    ((stitch 0 (eastDonor width start late) (eastProbe width start)).run (rule high) t).read x 0 = false := by
  have bound : cellBound ((if late then lower else []) ++ upper) = true := by cases late <;> decide
  rw [eastJoin,seed_run high width start fits _ bound,← sparsePlaneRun_exact _ (quiet high)]
  apply seamBlank_exact
  have time : t = 0 ∨ t = 1 := by omega
  rcases time with rfl|rfl <;> cases late <;> cases high <;> decide +kernel

theorem east_second (high : Bool) (width start : Nat) (positive : 0 < start) (fits : start+3 ≤ width)
    (late : Bool) :
    ((stitch 0 (eastDonor width start late) (eastProbe width start)).run (rule high) 2).read (start-1) 0 =
      late := by
  have bound : cellBound ((if late then lower else []) ++ upper) = true := by cases late <;> decide
  rw [eastJoin,seed_run high width start fits _ bound,← sparsePlaneRun_exact _ (quiet high)]
  rw [show -(start : Int)+(2 : Nat)+(↑(start-1) : Int) = 1 by omega]
  cases late <;> cases high <;> decide +kernel

theorem east_check (high : Bool) (width start : Nat) (positive : 0 < start) (fits : start+3 ≤ width)
    (late : Bool) : checkPair (rule high) 0 (eastDonor width start late) (eastProbe width start) = !late := by
  have a := (checkSeparator_exact _ (supported high) _ _).mpr (eastDonor_quiet high width start fits late)
  have b := (checkSeparator_exact _ (supported high) _ _).mpr (eastProbe_quiet high width start fits)
  rw [checkPair,a,b]
  cases late
  · change (stitch 0 (eastDonor width start false) (eastProbe width start)).checkSeparator (rule high) 0 = true
    rw [eastJoin]
    exact b
  · change (stitch 0 (eastDonor width start true) (eastProbe width start)).checkSeparator (rule high) 0 = false
    apply Bool.eq_false_iff.mpr
    intro pass
    have qa := (checkSeparator_exact _ (supported high) _ _).mp pass 2 (start-1)
    rw [east_second high width start positive fits true] at qa
    contradiction

private theorem eastDonor_blank_above (width start : Nat) (late : Bool) (y : Int) (above : -2 < y)
    (x : Nat) : (eastDonor width start late).read x y = false := by
  by_cases inside : x < width+1
  · rw [read,dif_pos inside]
    apply Bool.eq_false_iff.mpr
    intro lit
    let p : Point := (-(start : Int)+(x : Int),y)
    have mem : p ∈ (if late then lower else []) := List.contains_iff_mem.mp lit
    have bound : (if late then lower else []).all (fun q => decide (q.2 ≤ -2)) = true := by
      cases late <;> decide
    exact (Int.not_le.mpr above) (of_decide_eq_true (List.all_eq_true.mp bound p mem))
  · exact dif_neg inside

def start (earlyCount : Nat) : Nat := 3*earlyCount+3

def width (earlyCount : Nat) : Nat := start earlyCount+3

private def westDonor (m : Nat) (bits : Nat → Bool) : MovingBand (width m) :=
  bitDonor (width m) (fun i => decide (i < m) && bits i)

/-- One bit per western block and one bit in a separated eastern block. -/
def donor (m : Nat) (bits : Nat → Bool) : MovingBand (width m) :=
  (westDonor m bits).union (eastDonor (width m) (start m) (bits m))

def earlyProbe (m : Nat) (i : Fin m) : MovingBand (width m) := bitTest (width m) i.val

def lateProbe (m : Nat) : MovingBand (width m) := eastProbe (width m) (start m)

private theorem west_quiet (high : Bool) (m : Nat) (bits : Nat → Bool) :
    (westDonor m bits).PermanentlyQuiet (rule high) 0 :=
  quiet_of_one_step_death _ (quiet high) _ _ (bitDonor_quietRow _ _)
    (bitDonor_advance_empty _ (supported high) _ _)

private theorem west_blank_above (m : Nat) (bits : Nat → Bool) (y : Int) (above : 0 < y) (x : Nat) :
    (westDonor m bits).read x y = false :=
  bitDonor_blank_off_row _ _ y (by omega) x

private theorem gap (m : Nat) : 3*m+2 < start m := by simp [start]

private theorem early_fits (m : Nat) (i : Fin m) : 3*i.val+2 ≤ width m := by
  have := i.isLt
  unfold width start
  omega

private theorem empty_east (width start : Nat) : EastOf (fun (_ : Int) (_ : Fin (width+1)) => false) start :=
  fun x _ y => by simp [read]

private theorem empty_west (width west : Nat) : WestOf (fun (_ : Int) (_ : Fin (width+1)) => false) west :=
  fun x _ y => by simp [read]

theorem early_check (high : Bool) (m : Nat) (bits : Nat → Bool) (i : Fin m) :
    checkPair (rule high) 0 (donor m bits) (earlyProbe m i) = !bits i.val := by
  have right := checkPair_empty_upper _ (supported high) 0 _
    (eastDonor_quiet high (width m) (start m) (Nat.le_refl _) (bits m))
    (fun y above x => eastDonor_blank_above (width m) (start m) (bits m) y (by omega) x)
  have factored := checkPair_union_gap _ (supported high) 0 (westDonor m bits) (earlyProbe m i)
    (eastDonor (width m) (start m) (bits m)) (fun _ _ => false) (3*m) (start m) (gap m)
    (bitDonor_westOf _ m bits) (bitTest_westOf _ m i.val i.isLt)
    (eastDonor_east _ _ _) (empty_east _ _)
    (bitDonor_advance_empty _ (supported high) _ _) (bitTest_advance_empty _ (supported high) _ _ (early_fits m i))
    (bitDonor_quietRow _ _) (bitTest_quietRow _ _)
    (eastDonor_quiet high _ _ (Nat.le_refl _) _) (empty_quiet _ _ (quiet high) _)
  have emptyRight : (earlyProbe m i).union (fun _ _ => false) = earlyProbe m i := by
    funext y x
    simp [union]
  rw [emptyRight,right,Bool.and_true] at factored
  have west := bitTest_exact _ (supported high) (width m) i.val (early_fits m i)
    (fun j => decide (j < m) && bits j)
  rw [decide_eq_true_eq.mpr i.isLt,Bool.true_and] at west
  exact factored.trans west

theorem late_check (high : Bool) (m : Nat) (bits : Nat → Bool) :
    checkPair (rule high) 0 (donor m bits) (lateProbe m) = !bits m := by
  have left := checkPair_empty_upper _ (supported high) 0 _ (west_quiet high m bits) (west_blank_above m bits)
  have factored := checkPair_union_gap _ (supported high) 0 (westDonor m bits) (fun _ _ => false)
    (eastDonor (width m) (start m) (bits m)) (lateProbe m) (3*m) (start m) (gap m)
    (bitDonor_westOf _ m bits) (empty_west _ _) (eastDonor_east _ _ _) (eastProbe_east _ _)
    (bitDonor_advance_empty _ (supported high) _ _) (empty_runs _ (quiet high) (width m) 1)
    (bitDonor_quietRow _ _) (fun x => by simp [read])
    (eastDonor_quiet high _ _ (Nat.le_refl _) _) (eastProbe_quiet high _ _ (Nat.le_refl _))
  have right := east_check high (width m) (start m) (by simp [start]) (Nat.le_refl _) (bits m)
  have emptyLeft : union (fun _ _ => false) (lateProbe m) = lateProbe m := by
    funext y x
    rfl
  rw [emptyLeft,left,Bool.true_and] at factored
  exact factored.trans right

theorem early_first (high : Bool) (m : Nat) (bits : Nat → Bool) (i : Fin m) :
    ((stitch 0 (donor m bits) (earlyProbe m i)).run (rule high) 1).read (3*i.val) 0 = bits i.val := by
  have localRead : ((stitch 0 (donor m bits) (earlyProbe m i)).run (rule high) 1).read (3*i.val) 0 =
      ((stitch 0 (westDonor m bits) (earlyProbe m i)).run (rule high) 1).read (3*i.val) 0 := by
    apply run_read_congr_box
    intro c _ up y _ _
    have before : c < start m := by have := i.isLt; unfold start; omega
    rw [stitch_read,stitch_read]
    unfold donor
    rw [union_read,eastDonor_east _ _ _ c before y,Bool.or_false]
  rw [localRead]
  simpa [westDonor,earlyProbe,i.isLt] using
    bitTest_first (rule high) (supported high) (width m) i.val (early_fits m i)
      (fun j => decide (j < m) && bits j)

private theorem late_reads (high : Bool) (m : Nat) (bits : Nat → Bool) (t x : Nat) :
    ((stitch 0 (donor m bits) (lateProbe m)).run (rule high) t).read x 0 =
      ((stitch 0 (eastDonor (width m) (start m) (bits m)) (lateProbe m)).run (rule high) t).read x 0 := by
  let zero : MovingBand (width m) := fun _ _ => false
  let eastJoint := stitch 0 (eastDonor (width m) (start m) (bits m)) (lateProbe m)
  have addZero : zero.union (lateProbe m) = lateProbe m := by funext y c; rfl
  have joined : stitch 0 (donor m bits) (lateProbe m) = (westDonor m bits).union eastJoint := by
    rw [← addZero,donor,stitch_union,
      stitch_empty_upper 0 (westDonor m bits) (west_blank_above m bits)]
  have east : eastJoint.EastOf (start m) := (eastDonor_east _ _ _).stitch (eastProbe_east _ _) 0
  rw [joined,run_union_of_left_dies _ (quiet high) (westDonor m bits) eastJoint (3*m) (start m) 1
    (gap m) (bitDonor_westOf _ m bits) east (bitDonor_advance_empty _ (supported high) _ _),
    union_read,west_quiet high m bits t x]
  rfl

/-- The later probe has no information on the seam anywhere in generations 0 or 1. -/
theorem late_first_blank (high : Bool) (m : Nat) (bits : Nat → Bool) (t : Nat) (early : t < 2) (x : Nat) :
    ((stitch 0 (donor m bits) (lateProbe m)).run (rule high) t).read x 0 = false := by
  rw [late_reads]
  exact east_first_blank high (width m) (start m) (Nat.le_refl _) (bits m) t early x

theorem late_second (high : Bool) (m : Nat) (bits : Nat → Bool) :
    ((stitch 0 (donor m bits) (lateProbe m)).run (rule high) 2).read (start m-1) 0 = bits m := by
  rw [late_reads]
  exact east_second high (width m) (start m) (by simp [start]) (Nat.le_refl _) (bits m)

/-- A finite query index selects a context and the time and column on its seam. -/
def context (m : Nat) (i : Fin (m+1)) : MovingBand (width m) :=
  if h : i.val < m then earlyProbe m ⟨i.val,h⟩ else lateProbe m

def address (m : Nat) (i : Fin (m+1)) : Nat × Nat :=
  if i.val < m then (1,3*i.val) else (2,start m-1)

theorem context_check (high : Bool) (m : Nat) (bits : Nat → Bool) (i : Fin (m+1)) :
    checkPair (rule high) 0 (donor m bits) (context m i) = !bits i.val := by
  unfold context
  split
  · exact early_check high m bits ⟨i.val,by assumption⟩
  · have equal : i.val = m := by have := i.isLt; omega
    simpa only [equal] using late_check high m bits

theorem context_read (high : Bool) (m : Nat) (bits : Nat → Bool) (i : Fin (m+1)) :
    ((stitch 0 (donor m bits) (context m i)).run (rule high) (address m i).1).read (address m i).2 0 =
      bits i.val := by
  unfold context address
  split
  · rename_i h
    simpa only [if_pos h] using early_first high m bits ⟨i.val,h⟩
  · rename_i h
    have equal : i.val = m := by have := i.isLt; omega
    simpa only [if_neg h,equal] using late_second high m bits

/-- The compact query uses the packed input directly, with no cell update or replay. -/
def readWord (m : Nat) (word : Fin (2^(m+1))) (i : Fin (m+1)) : Bool :=
  word.val.testBit i.val

theorem readWord_exact (high : Bool) (m : Nat) (word : Fin (2^(m+1))) (i : Fin (m+1)) :
    ((stitch 0 (donor m word.val.testBit) (context m i)).run (rule high) (address m i).1).read (address m i).2 0 =
      readWord m word i :=
  context_read high m word.val.testBit i

/-- Even arbitrary opposing contexts cannot reveal the last bit by
    observing only the seam in the first two time slices. -/
theorem first_generation_same (rule : Rule) (m : Nat) (a b : Nat → Bool)
    (agree : ∀ i, i < m → a i = b i) (upper : MovingBand (width m)) (t : Nat)
    (early : t < 2) (x : Nat) :
    ((stitch 0 (donor m a) upper).run rule t).read x 0 =
      ((stitch 0 (donor m b) upper).run rule t).read x 0 := by
  have west : westDonor m a = westDonor m b := by
    have masked : (fun i => decide (i < m) && a i) = (fun i => decide (i < m) && b i) := by
      funext i
      by_cases fits : i < m <;> simp [fits,agree i]
    simp only [westDonor,masked]
  apply run_read_congr_box
  intro col _ _ row bottom _
  have above : -2 < row := by omega
  rw [stitch_read,stitch_read]
  split
  · simp only [donor,union_read,west,eastDonor_blank_above _ _ _ row above,Bool.or_false]
  · rfl

/-- Even supplying the first-generation seam histories for all contexts
    cannot decide compatibility with the delayed probe. -/
theorem no_early_decoder (high : Bool) (m : Nat)
    (guess : (MovingBand (width m) → Fin 2 → Nat → Bool) → Bool) :
    ¬ ∀ bits : Nat → Bool,
      guess (fun upper t x => ((stitch 0 (donor m bits) upper).run (rule high) t.val).read x 0) =
        checkPair (rule high) 0 (donor m bits) (lateProbe m) := by
  intro exact
  let absent := fun (_ : Nat) => false
  let present := fun i => decide (i = m)
  have same :
      (fun upper (t : Fin 2) x => ((stitch 0 (donor m absent) upper).run (rule high) t.val).read x 0) =
        (fun upper (t : Fin 2) x => ((stitch 0 (donor m present) upper).run (rule high) t.val).read x 0) := by
    funext upper t x
    apply first_generation_same (rule high) m absent present _ upper t.val t.isLt x
    intro i before
    simp [absent,present,show i ≠ m by omega]
  have no := exact absent
  have yes := exact present
  rw [same,yes,late_check,late_check] at no
  simp [present,absent] at no

private def inputBit (m : Nat) (band : MovingBand (width m)) (i : Nat) : Bool :=
  if i < m then band.read (3*i+1) (-1) else band.read (start m) (-2)

private theorem inputBit_donor (m : Nat) (bits : Nat → Bool) (i : Nat) (within : i < m+1) :
    inputBit m (donor m bits) i = bits i := by
  unfold inputBit
  split
  · rename_i early
    have fits : 3*i+1 ≤ width m := by unfold width start; omega
    rw [donor,union_read,eastDonor_blank_above _ _ _ (-1) (by decide),Bool.or_false]
    unfold westDonor
    rw [bitDonor_middle _ i fits]
    simp [early]
  · rename_i late
    have last : i = m := by omega
    rw [last,donor,union_read]
    have blank : (westDonor m bits).read (start m) (-2) = false :=
      bitDonor_blank_off_row _ _ _ (by decide) _
    rw [blank,Bool.false_or,eastDonor,seed,read,dif_pos (by unfold width; omega),
      project,show -(start m : Int)+(start m : Int) = 0 by omega]
    cases bits m <;> decide

/-- Sample only the m+1 payload locations. Correctness is claimed on the
    generated family, whose remaining cells follow the templates. -/
def encode (m : Nat) (band : MovingBand (width m)) : Fin (2^(m+1)) :=
  ⟨packBits (inputBit m band) 0 (m+1),packBits_bound _ _⟩

def decode (m : Nat) (word : Fin (2^(m+1))) : MovingBand (width m) := donor m word.val.testBit

theorem encode_decode (m : Nat) (word : Fin (2^(m+1))) : encode m (decode m word) = word := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases fits : i < m+1
  · simp only [encode,Fin.val_mk,testBit_packBits,Nat.zero_add,Nat.zero_le,true_and,if_pos fits,
      decode,inputBit_donor m word.val.testBit i fits]
  · have large := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (encode m (decode m word)).isLt large),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le word.isLt large)]

theorem decode_encode (m : Nat) (band : MovingBand (width m))
    (generated : ∃ word, decode m word = band) : decode m (encode m band) = band := by
  obtain ⟨word,rfl⟩ := generated
  rw [encode_decode]

/-- Any exact acceptance interface on just these contexts must distinguish
    all payloads, independent of its decoder's operations. -/
theorem code_capacity (high : Bool) (m classes : Nat)
    (compress : MovingBand (width m) → Fin classes) (accept : Fin classes → Fin (m+1) → Bool)
    (exactly : ∀ word i,
      accept (compress (decode m word)) i = checkPair (rule high) 0 (decode m word) (context m i)) :
    2^(m+1) ≤ classes := by
  let code := fun word : Fin (2^(m+1)) => compress (decode m word)
  have injective : ∀ a b, code a = code b → a = b := by
    intro a b same
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases fits : j < m+1
    · let i : Fin (m+1) := ⟨j,fits⟩
      have reply := congrArg (fun c => accept c i) same
      change accept (compress (decode m a)) i = accept (compress (decode m b)) i at reply
      rw [exactly a i,exactly b i,decode,decode,context_check,context_check] at reply
      exact Bool.not_inj reply
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ j by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt le),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt le)]
  let labels := (List.finRange (2^(m+1))).map code
  have distinct : labels.Nodup := by
    apply List.pairwise_map.mpr
    exact (finRange_distinct _).imp (fun distinct same => distinct (injective _ _ same))
  have capacity := nodup_length_of_subset labels (List.finRange classes) distinct
    (fun label _ => mem_finRange label)
  simpa only [labels,List.length_map,List.length_finRange] using capacity

theorem code_exact (high : Bool) (m : Nat) (word : Fin (2^(m+1))) (i : Fin (m+1)) :
    (!readWord m (encode m (decode m word)) i) =
      checkPair (rule high) 0 (decode m word) (context m i) := by
  rw [encode_decode,decode,context_check]
  rfl

private def plane (band : MovingBand w) : Config :=
  fun p => if 0 ≤ p.1 then band.read p.1.toNat p.2 else false

/-- Interpret the stitched probe as a plane with a dead exterior. -/
def initialPlane (m : Nat) (word : Fin (2^(m+1))) (i : Fin (m+1)) : Config :=
  plane (stitch 0 (decode m word) (context m i))

theorem readWord_plane_exact (high : Bool) (m : Nat) (word : Fin (2^(m+1))) (i : Fin (m+1)) :
    evolve (rule high) (address m i).1 (initialPlane m word i)
        (((address m i).1 : Int)+((address m i).2 : Int),0) = readWord m word i := by
  let band := stitch 0 (decode m word) (context m i)
  have restored : project (width := width m) (plane band) 0 = band := by
    funext y x
    simp [plane,project,read,x.isLt]
  have blank (p : Point) (far : 0+(width m : Int) < p.1) : plane band p = false := by
    have east : width m < p.1.toNat := by omega
    simp [plane,read,show ¬ p.1.toNat < width m+1 by omega]
  have actual := run_project_exact (rule high) (quiet high) (plane band) 0 blank
    (address m i).1 (address m i).2 0
  rw [restored,Int.zero_add] at actual
  exact actual.symm.trans (readWord_exact high m word i)

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand.DelayedProbe
