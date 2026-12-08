import CVLab.PeriodicSparseRow
import CVLab.PeriodicFifthBand
import CVLab.WidthPartitions

namespace CVLab.PeriodicColumns.ConeWidths

private def ray (left : Bool) (anchor : Int) (offset : Nat) : Int :=
  if left then anchor-offset else anchor+offset

private theorem ray_add (left : Bool) (anchor : Int) (a b : Nat) :
    ray left anchor (a+b) = ray left (ray left anchor a) b := by
  cases left <;> simp [ray,Int.natCast_add] <;> omega

private theorem ray_zero (left : Bool) (anchor : Int) : ray left anchor 0 = anchor := by
  cases left <;> simp [ray]

private theorem measure_ray (p : Nat) (left : Bool) (x : Int) (n : Nat) :
    (if left then leftDistance x else rightDistance x) (residue p (ray left x n)) =
      (n : Int) % ((p+1 : Nat) : Int) := by
  cases left
  · simp only [Bool.false_eq_true,if_false,ray,rightDistance,residue_value,Int.emod_sub_emod]
    rw [show x+(n : Int)-x = n by omega]
  · simp only [if_true,ray,leftDistance,residue_value,Int.sub_emod_emod]
    rw [show x-(x-(n : Int)) = n by omega]

private theorem near_at_ray (row : Row p) (left : Bool) (x d : Int)
    (near : DeadDistance row (if left then leftDistance x else rightDistance x) d) :
    row (residue p (ray left x d.toNat)) = false := by
  obtain ⟨i,dead,found⟩ := near.attained
  have unsigned := Int.toNat_of_nonneg near.nonneg
  cases left
  · simp only [Bool.false_eq_true,if_false] at found
    rw [show ray false x d.toNat = x+d by simp [ray,unsigned],found,residue_rightDistance]
    exact dead
  · simp only [if_true] at found
    rw [show ray true x d.toNat = x-d by simp [ray,unsigned],found,residue_leftDistance]
    exact dead

private def strictDistance? (row : SparseRow p) (left : Bool) (x : Int) : Option Nat :=
  (row.holeDistance? left (ray left x 1)).map fun d => 1+d.toNat

private theorem strictDistance_exact (row : SparseRow p) (left : Bool) (x : Int)
    (dead : row.alive (residue p x) = false) :
    ∃ w, strictDistance? row left x = some w ∧ 0 < w ∧
      row.alive (residue p (ray left x w)) = false ∧
      ∀ j, 0 < j → j < w → row.alive (residue p (ray left x j)) = true := by
  let y := ray left x 1
  obtain ⟨d,found,near⟩ := row.holeDistance_exact left y ⟨residue p x,dead⟩
  have landed := near_at_ray row.alive left y d near
  refine ⟨1+d.toNat,by simp [strictDistance?,show ray left x 1=y from rfl,found],by omega,?_,?_⟩
  · rw [ray_add]
    exact landed
  · intro j positive below
    have shift : ray left x j = ray left y (j-1) := by
      rw [← ray_add,show 1+(j-1) = j by omega]
    rw [shift]
    cases cell : row.alive (residue p (ray left y (j-1)))
    · have closest := near.least _ cell
      rw [measure_ray] at closest
      have atMost := nonneg_emod_le ((j-1 : Nat) : Int) ((p+1 : Nat) : Int) (by omega) (by omega)
      have unsigned := Int.toNat_of_nonneg near.nonneg
      omega
    · rfl

/-- Expose the next strictly positive gap entry until the requested radius is covered.
The last entry may stand for a width exceeding the radius. -/
private def captureSide (row : SparseRow p) (left : Bool) (cap remaining : Nat) (anchor : Int) : Nat → List Nat
  | 0 => []
  | fuel+1 =>
    if remaining = 0 then [] else
    match strictDistance? row left anchor with
    | none => []
    | some w => min cap w ::
      (if remaining < w then [] else captureSide row left cap (remaining-w) (ray left anchor w) fuel)

private def readSide (widths : List Nat) (offset : Nat) : Bool :=
  if offset = 0 then false else
  match widths with
  | [] => true
  | w::rest => if offset < w then true else readSide rest (offset-w)

private theorem readSide_zero (widths : List Nat) : readSide widths 0 = false := by
  cases widths <;> simp [readSide]

private theorem readSide_cons (w : Nat) (widths : List Nat) (offset : Nat) (positive : 0 < offset) :
    readSide (w::widths) offset = if offset < w then true else readSide widths (offset-w) := by
  rw [readSide,if_neg (by omega)]

private theorem captureSide_exact (row : SparseRow p) (left : Bool) (cap remaining : Nat) (anchor : Int)
    (fuel offset : Nat) (dead : row.alive (residue p anchor) = false) (enough : remaining ≤ fuel)
    (clipping : remaining < cap) (within : offset ≤ remaining) :
    readSide (captureSide row left cap remaining anchor fuel) offset = row.alive (residue p (ray left anchor offset)) := by
  induction fuel generalizing remaining anchor offset with
  | zero =>
    have atAnchor : offset = 0 := by omega
    rw [atAnchor,readSide_zero,ray_zero,dead]
  | succ fuel ih =>
    by_cases atAnchor : offset = 0
    · rw [atAnchor,readSide_zero,ray_zero,dead]
    have nonempty : remaining ≠ 0 := by omega
    have positive : 0 < offset := by omega
    obtain ⟨w,found,growing,reached,interior⟩ := strictDistance_exact row left anchor dead
    simp only [captureSide,if_neg nonempty,found,readSide_cons _ _ _ positive]
    by_cases before : offset < w
    · have short : offset < min cap w := by omega
      rw [if_pos short,interior offset positive before]
    · have exactWidth : min cap w = w := Nat.min_eq_right (by omega)
      have remainingEnough : remaining-w ≤ fuel := by omega
      have join : ray left (ray left anchor w) (offset-w) = ray left anchor offset := by
        rw [← ray_add,show w+(offset-w)=offset by omega]
      rw [exactWidth,if_neg before,if_neg (by omega : ¬ remaining < w),
        ih _ _ _ reached remainingEnough (by omega) (by omega),join]

private theorem captureSide_length (row : SparseRow p) (left : Bool) (cap remaining : Nat) (anchor : Int) (fuel : Nat) :
    (captureSide row left cap remaining anchor fuel).length ≤ fuel := by
  induction fuel generalizing remaining anchor with
  | zero => simp [captureSide]
  | succ fuel ih =>
    rw [captureSide]
    split
    · simp
    · split
      · simp
      · split <;> simp [ih]

private theorem captureSide_widths (row : SparseRow p) (left : Bool) (cap remaining : Nat) (anchor : Int)
    (fuel : Nat) (positive : 0 < cap) (w : Nat) (used : w ∈ captureSide row left cap remaining anchor fuel) :
    0 < w ∧ w ≤ cap := by
  induction fuel generalizing remaining anchor with
  | zero => simp [captureSide] at used
  | succ fuel ih =>
    by_cases empty : remaining = 0
    · simp [captureSide,empty] at used
    cases found : strictDistance? row left anchor with
    | none => simp [captureSide,empty,found] at used
    | some width =>
      simp only [captureSide,if_neg empty,found,List.mem_cons] at used
      rcases used with rfl | later
      · obtain ⟨distance,_,exactWidth⟩ := Option.map_eq_some'.mp found
        change 1+distance.toNat = width at exactWidth
        exact ⟨by omega,Nat.min_le_left ..⟩
      · by_cases outside : remaining < width
        · simp [outside] at later
        · exact ih (remaining-width) (ray left anchor width) (by simpa [outside] using later)

/-- A window centered at a known dead cell. Widths are measured away from the anchor. -/
structure Window (radius : Nat) where
  left : List Nat
  right : List Nat

/-- Return a window only when the anchor is an initial dead cell. -/
def capture (row : SparseRow p) (anchor : Int) (radius : Nat) : Option (Window radius) :=
  if row.alive (residue p anchor) then none else
    some ⟨captureSide row true (radius+1) radius anchor radius,captureSide row false (radius+1) radius anchor radius⟩

theorem capture_success (row : SparseRow p) (anchor : Int) (radius : Nat) :
    (capture row anchor radius).isSome = true ↔ row.alive (residue p anchor) = false := by
  cases cell : row.alive (residue p anchor) <;> simp [capture,cell]

/-- The relative seed is total. Its agreement with the source holds inside the radius. -/
def Window.read (window : Window radius) (offset : Int) : Bool :=
  if offset < 0 then readSide window.left (-offset).toNat else readSide window.right offset.toNat

theorem capture_exact {row : SparseRow p} {anchor : Int} {radius : Nat} {window : Window radius}
    (hit : capture row anchor radius = some window) (offset : Int)
    (lo : -(radius : Int) ≤ offset) (hi : offset ≤ radius) :
    window.read offset = row.alive (residue p (anchor+offset)) := by
  cases dead : row.alive (residue p anchor)
  · simp only [capture,dead,Bool.false_eq_true,if_false] at hit
    obtain rfl := (Option.some.inj hit).symm
    unfold Window.read
    split
    · rename_i left
      have cast := Int.toNat_of_nonneg (show 0 ≤ -offset by omega)
      have exact := captureSide_exact row true (radius+1) radius anchor radius (-offset).toNat dead (by omega)
        (by omega) (by omega)
      simpa only [ray,if_true,cast,Int.sub_neg] using exact
    · rename_i right
      have cast := Int.toNat_of_nonneg (show 0 ≤ offset by omega)
      have exact := captureSide_exact row false (radius+1) radius anchor radius offset.toNat dead (by omega)
        (by omega) (by omega)
      simpa only [ray,Bool.false_eq_true,if_false,cast] using exact
  · simp [capture,dead] at hit

theorem capture_length {row : SparseRow p} {anchor : Int} {radius : Nat} {window : Window radius}
    (hit : capture row anchor radius = some window) : window.left.length ≤ radius ∧ window.right.length ≤ radius := by
  unfold capture at hit
  split at hit
  · contradiction
  · obtain rfl := (Option.some.inj hit).symm
    exact ⟨captureSide_length ..,captureSide_length ..⟩

theorem capture_widths {row : SparseRow p} {anchor : Int} {radius : Nat} {window : Window radius}
    (hit : capture row anchor radius = some window) (w : Nat) (used : w ∈ window.left ++ window.right) :
    0 < w ∧ w ≤ radius+1 := by
  unfold capture at hit
  split at hit
  · contradiction
  · obtain rfl := (Option.some.inj hit).symm
    rcases List.mem_append.mp used with left | right
    · exact captureSide_widths row true _ _ _ _ (by omega) w left
    · exact captureSide_widths row false _ _ _ _ (by omega) w right

private theorem readSide_clipped (widths : List Nat) (cap offset : Nat) (inside : offset < cap) :
    readSide (widths.map (min cap)) offset = readSide widths offset := by
  induction widths generalizing offset with
  | nil => rfl
  | cons width rest ih =>
    by_cases zero : offset = 0
    · simp [zero,readSide_zero]
    have positive : 0 < offset := by omega
    simp only [List.map_cons,readSide_cons _ _ _ positive]
    by_cases before : offset < width
    · have clipped : offset < min cap width := by omega
      simp [before,clipped]
    · have exactWidth : min cap width = width := Nat.min_eq_right (by omega)
      rw [exactWidth,if_neg before,if_neg before,ih _ (by omega)]

/-- Saturate each width independently, preserving every relative bit in the window. -/
def Window.clip (window : Window radius) : Window radius :=
  ⟨window.left.map (min (radius+1)),window.right.map (min (radius+1))⟩

theorem Window.read_clip (window : Window radius) (d : Int) (lo : -(radius : Int) ≤ d) (hi : d ≤ radius) :
    window.clip.read d = window.read d := by
  unfold Window.read
  split
  · rename_i left
    exact readSide_clipped _ _ _ (by omega)
  · rename_i right
    exact readSide_clipped _ _ _ (by omega)

/-- Automatically declare the comparisons needed for a radius-sized window. -/
def widthTests (radius : Nat) : List WidthPartitions.Atom :=
  (List.range radius).map fun i => .below (i+2)

theorem width_cut_mem (radius cut : Nat) :
    cut ∈ (WidthPartitions.generate (widthTests radius)).cuts ↔ 2 ≤ cut ∧ cut ≤ radius+1 := by
  rw [WidthPartitions.mem_generate]
  constructor
  · rintro ⟨positive,atom,listed,used⟩
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp listed
    have below := List.mem_range.mp inside
    have point : cut = i+2 := by simpa [WidthPartitions.Atom.cuts] using used
    omega
  · rintro ⟨low,high⟩
    refine ⟨by omega,.below cut,List.mem_map.mpr ⟨cut-2,List.mem_range.mpr (by omega),?_⟩,by simp [WidthPartitions.Atom.cuts]⟩
    rw [show cut-2+2 = cut by omega]

private theorem test_at (radius width : Nat) (i : Fin (widthTests radius).length) :
    WidthPartitions.profile (widthTests radius) width i = decide (width < i.val+2) := by
  simp [WidthPartitions.profile,widthTests,WidthPartitions.Atom.test]

/-- The generated profile has exactly the information in one clipped positive width. -/
theorem width_profile_exact (radius a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    WidthPartitions.profile (widthTests radius) a = WidthPartitions.profile (widthTests radius) b ↔
      min (radius+1) a = min (radius+1) b := by
  constructor
  · intro same
    have forbid (x y : Nat) (positive : 0 < x)
        (equal : WidthPartitions.profile (widthTests radius) x = WidthPartitions.profile (widthTests radius) y)
        (order : min (radius+1) x < min (radius+1) y) : False := by
      let spot : Fin (widthTests radius).length := ⟨min (radius+1) x-1,by simp [widthTests]; omega⟩
      have observed := congrFun equal spot
      rw [test_at,test_at] at observed
      have cutoff : spot.val+2 = min (radius+1) x+1 := by dsimp [spot]; omega
      rw [cutoff,decide_eq_true (by omega),decide_eq_false (by omega)] at observed
      contradiction
    exact Nat.le_antisymm (Nat.le_of_not_gt (forbid b a hb same.symm)) (Nat.le_of_not_gt (forbid a b ha same))
  · intro same
    funext i
    rw [test_at,test_at]
    have within : i.val < radius := by simpa [widthTests] using i.isLt
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)

theorem width_representative (radius width : Nat) (positive : 0 < width) :
    let directory := WidthPartitions.generate (widthTests radius)
    directory.lower (directory.label width) = min (radius+1) width := by
  let atoms := widthTests radius
  let directory := WidthPartitions.generate atoms
  let i := directory.label width
  have equal := (width_profile_exact radius _ _ (directory.lower_positive i) positive).mp
    (WidthPartitions.profile_at_representative atoms width positive)
  have cap : directory.lower i ≤ radius+1 := by
    unfold WidthPartitions.Directory.lower
    split
    · omega
    · exact (width_cut_mem radius _).mp (Array.getElem_mem _)|>.2
  simpa only [Nat.min_eq_right cap] using equal

theorem width_label_exact (radius a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    let directory := WidthPartitions.generate (widthTests radius)
    directory.label a = directory.label b ↔ min (radius+1) a = min (radius+1) b := by
  let directory := WidthPartitions.generate (widthTests radius)
  have aWidth : directory.lower (directory.label a) = min (radius+1) a := width_representative radius a ha
  have bWidth : directory.lower (directory.label b) = min (radius+1) b := width_representative radius b hb
  refine ⟨fun same => aWidth.symm.trans ((congrArg directory.lower same).trans bWidth),?_⟩
  intro same
  have reps := congrArg directory.label (aWidth.trans (same.trans bWidth.symm))
  simpa only [WidthPartitions.Directory.label_lower] using reps

def Window.fifth (window : Window radius) (rule : Rule) (age : Nat) (offset : Int) : Bool :=
  (fifthCone rule window.read age offset).fifth

theorem Window.fifth_clip (window : Window radius) (rule : Rule) (age : Nat) (offset : Int)
    (lo : -(radius : Int) ≤ offset-age) (hi : offset+age ≤ radius) :
    window.clip.fifth rule age offset = window.fifth rule age offset := by
  exact congrArg FifthColumn.fifth (fifthCone_congr rule window.clip.read window.read age offset offset
    (fun d low high => window.read_clip (offset+d) (by omega) (by omega)))

theorem fifth_exact {row : SparseRow p} {anchor : Int} {radius : Nat} {window : Window radius}
    (hit : capture row anchor radius = some window) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (origin : Int) (age : Nat) (offset : Int) (upper : Bool)
    (lo : -(radius : Int) ≤ offset-age) (hi : offset+age ≤ radius) :
    window.fifth rule age offset = evolve rule age (rowSeed origin (fun x => row.alive (residue p x)))
      (anchor+offset,if upper then origin+age-4 else origin-age+4) := by
  let seed := fun x => row.alive (residue p x)
  have same := fifthCone_congr rule window.read seed age offset (anchor+offset) (fun d low high => by
    rw [capture_exact hit (offset+d) (by omega) (by omega)]
    simp only [seed,Int.add_assoc])
  rw [Window.fifth,same,fifthCone_exact]
  cases upper
  · exact PeriodicColumns.fifth_exact rule supported seed origin age (anchor+offset)
  · exact fifth_above rule supported seed origin age (anchor+offset)

/-- Smallest symmetric radius containing the seed light cone of this query. -/
def requiredRadius (age : Nat) (offset : Int) : Nat := age+offset.natAbs

def readFifth? (row : SparseRow p) (anchor : Int) (rule : Rule) (age : Nat) (offset : Int) : Option Bool :=
  (capture row anchor (requiredRadius age offset)).map fun window => window.fifth rule age offset

theorem readFifth_exact (row : SparseRow p) (anchor : Int) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (origin : Int) (age : Nat) (offset : Int) (upper : Bool) (dead : row.alive (residue p anchor) = false) :
    readFifth? row anchor rule age offset = some (evolve rule age (rowSeed origin (fun x => row.alive (residue p x)))
      (anchor+offset,if upper then origin+age-4 else origin-age+4)) := by
  obtain ⟨window,hit⟩ := Option.isSome_iff_exists.mp ((capture_success row anchor (requiredRadius age offset)).mpr dead)
  have high : offset ≤ (offset.natAbs : Int) := Int.le_natAbs
  have low : -offset ≤ (offset.natAbs : Int) := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -offset))
  have fits := fifth_exact hit rule supported origin age offset upper (by simp [requiredRadius]; omega)
    (by simp [requiredRadius]; omega)
  simp [readFifth?,hit,fits]

end CVLab.PeriodicColumns.ConeWidths
