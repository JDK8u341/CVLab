import CVLab.PeriodicFourthBand

namespace CVLab.PeriodicColumns

abbrev FifthRows := FourthRows × (Int → Bool)

def fifthSeed (row : Int → Bool) : FifthRows :=
  (((movingSeed row,fun _ => false),fun _ => false),fun _ => false)

def fifthTick (rule : Rule) (band : FifthRows) : FifthRows :=
  (fourthTick rule band.1,innerStep rule band.1.1.2 band.1.2 band.2)

def fifthReplay (rule : Rule) (row : Int → Bool) (t : Nat) : FifthRows :=
  iterate (fifthTick rule) t (fifthSeed row)

theorem fifth_prefix (rule : Rule) (row : Int → Bool) (t : Nat) :
    (fifthReplay rule row t).1 = fourthReplay rule row t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change fourthTick rule (fifthReplay rule row t).1 = fourthTick rule (fourthReplay rule row t)
    rw [ih]

theorem fifth_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (fifthReplay rule row t).2 x = evolve rule t (rowSeed origin row) (x,origin-t+4) := by
  induction t generalizing x with
  | zero =>
    have different : origin+4 ≠ origin := by omega
    simp [fifthReplay,fifthSeed,iterate,evolve,rowSeed,beq_eq_false_iff_ne.mpr different]
  | succ t ih =>
    change innerStep rule (fifthReplay rule row t).1.1.2
      (fifthReplay rule row t).1.2 (fifthReplay rule row t).2 x = _
    rw [fifth_prefix,fourth_prefix,funext (innerReplay_exact rule supported row origin t),
      funext (fourth_exact rule supported row origin t),funext ih]
    have edge : origin-((t+1 : Nat) : Int)+4 = origin-t+3 := by omega
    rw [edge,evolve,← innerStep_planar]
    rw [show origin-(t : Int)+3-1 = origin-t+2 by omega,
      show origin-(t : Int)+3+1 = origin-t+4 by omega]

theorem fifth_above (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (fifthReplay rule row t).2 x = evolve rule t (rowSeed origin row) (x,origin+t-4) := by
  rw [rowSeed_evolve_reflect rule origin _ t (x,origin+t-4)]
  change _ = evolve rule t (rowSeed (-origin) _) (x,-(origin+(t : Int)-4))
  rw [show -(origin+(t : Int)-4) = -origin-(t : Int)+4 by omega]
  exact fifth_exact rule supported row (-origin) t x

/-- A single-column snapshot of the five moving rows. -/
structure FifthColumn where
  front : Bool
  second : Bool
  third : Bool
  fourth : Bool
  fifth : Bool
  deriving DecidableEq

def FifthRows.column (band : FifthRows) (x : Int) : FifthColumn :=
  ⟨band.1.1.1.1 x,band.1.1.1.2 x,band.1.1.2 x,band.1.2 x,band.2 x⟩

def FifthColumn.seed (live : Bool) : FifthColumn := ⟨live,false,false,false,false⟩

def FifthColumn.next (rule : Rule) (l m r : FifthColumn) : FifthColumn :=
  let inner (front center back : FifthColumn → Bool) :=
    rule (center m) (bit (front l)+bit (front m)+bit (front r)+
      bit (center l)+bit (center r)+bit (back l)+bit (back m)+bit (back r))
  ⟨l.front && m.front && r.front,
    life m.front (bit l.front + bit r.front + bit l.second + bit m.second + bit r.second),
    inner (·.front) (·.second) (·.third),
    inner (·.second) (·.third) (·.fourth),
    inner (·.third) (·.fourth) (·.fifth)⟩

theorem fifthTick_column (rule : Rule) (band : FifthRows) (x : Int) :
    FifthRows.column (fifthTick rule band) x =
      FifthColumn.next rule (FifthRows.column band (x-1)) (FifthRows.column band x)
        (FifthRows.column band (x+1)) := rfl

private def shrinkCone (rule : Rule) (columns : Vector FifthColumn (n+2)) : Vector FifthColumn n :=
  Vector.ofFn fun i => FifthColumn.next rule columns[i.val] columns[i.val+1] columns[i.val+2]

/-- Replay only the shrinking horizontal light cone in the moving
band. Every old column is shared by all of its new neighbors. -/
def runFifthCone (rule : Rule) : (time : Nat) → Vector FifthColumn (2*time+1) → FifthColumn
  | 0, columns => columns[0]
  | t+1, columns => runFifthCone rule t (shrinkCone rule columns)

def cropFifth (band : FifthRows) (start : Int) (width : Nat) : Vector FifthColumn width :=
  Vector.ofFn fun i => FifthRows.column band (start+i.val)

private theorem shrink_crops (rule : Rule) (band : FifthRows) (start : Int) (n : Nat) :
    shrinkCone rule (cropFifth band start (n+2)) = cropFifth (fifthTick rule band) (start+1) n := by
  apply Vector.ext
  intro i fits
  simp only [shrinkCone,cropFifth,Vector.getElem_ofFn,fifthTick_column,Int.natCast_add,Int.ofNat_eq_coe]
  rw [show start+1+(i : Int)-1 = start+i by omega,
    show start+1+(i : Int) = start+((i : Int)+1) by omega,
    show start+((i : Int)+1)+1 = start+((i : Int)+2) by omega]
  rfl

private theorem iterate_first (rule : Rule) (t : Nat) (band : FifthRows) :
    iterate (fifthTick rule) t (fifthTick rule band) = iterate (fifthTick rule) (t+1) band := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterate,ih]

theorem runFifthCone_exact (rule : Rule) (time : Nat) (band : FifthRows) (x : Int) :
    runFifthCone rule time (cropFifth band (x-time) (2*time+1)) =
      FifthRows.column (iterate (fifthTick rule) time band) x := by
  induction time generalizing band with
  | zero => simp [runFifthCone,cropFifth,iterate]
  | succ t ih =>
    change runFifthCone rule t
      (shrinkCone rule (cropFifth band (x-((t+1 : Nat) : Int)) ((2*t+1)+2))) = _
    rw [shrink_crops rule band (x-((t+1 : Nat) : Int)) (2*t+1),
      show x-((t+1 : Nat) : Int)+1 = x-t by omega,ih,iterate_first]

def fifthCone (rule : Rule) (row : Int → Bool) (time : Nat) (x : Int) : FifthColumn :=
  runFifthCone rule time (Vector.ofFn fun i => FifthColumn.seed (row (x-time+i.val)))

theorem fifthCone_exact (rule : Rule) (row : Int → Bool) (time : Nat) (x : Int) :
    fifthCone rule row time x = FifthRows.column (fifthReplay rule row time) x :=
  runFifthCone_exact rule time (fifthSeed row) x

/-- A light-cone read is invariant under translation and under changes
outside its input interval. -/
theorem fifthCone_congr (rule : Rule) (row other : Int → Bool) (time : Nat) (x y : Int)
    (agree : ∀ d : Int, -(time : Int) ≤ d → d ≤ time → row (x+d) = other (y+d)) :
    fifthCone rule row time x = fifthCone rule other time y := by
  unfold fifthCone
  congr 1
  apply Vector.ext
  intro i bound
  simp only [Vector.getElem_ofFn]
  have offset : x-(time : Int)+i = x+((i : Int)-time) := by omega
  have offset' : y-(time : Int)+i = y+((i : Int)-time) := by omega
  rw [offset,offset',agree _ (by omega) (by omega)]

private theorem blank_last_step (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (front : Int → Bool) :
    innerStep rule front (fun _ => false) (fun _ => false) = rowErode front := by
  funext x
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,rowErode] <;>
    cases front (x-1) <;> cases front x <;> cases front (x+1) <;> decide

theorem fifth_first (rule : Rule) (supported : rule = life ∨ rule = highLife) (row : Int → Bool) :
    (fifthReplay rule row 1).2 = fun _ => false := by
  rcases supported with rfl | rfl <;> rfl

def FifthColumn.eroded (live : Bool) : FifthColumn := ⟨live,live,live,false,false⟩

theorem runFifthAfterOne_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (t : Nat) (x : Int) :
    runFifthCone rule t (Vector.ofFn fun i => FifthColumn.eroded (rowErode row (x-t+i.val))) =
      FifthRows.column (fifthReplay rule row (t+1)) x := by
  have first : fifthReplay rule row 1 =
      ((((rowErode row,rowErode row),rowErode row),fun _ => false),fun _ => false) := by
    exact Prod.ext ((fifth_prefix rule row 1).trans (fourth_first rule supported row))
      (fifth_first rule supported row)
  change _ = FifthRows.column (iterate (fifthTick rule) (t+1) (fifthSeed row)) x
  rw [← iterate_first]
  change _ = FifthRows.column (iterate (fifthTick rule) t (fifthReplay rule row 1)) x
  rw [← runFifthCone_exact,first]
  rfl

theorem fifth_second (rule : Rule) (supported : rule = life ∨ rule = highLife) (row : Int → Bool) :
    (fifthReplay rule row 2).2 = (movingReplay row 2).1 := by
  change innerStep rule (fifthReplay rule row 1).1.1.2
    (fifthReplay rule row 1).1.2 (fifthReplay rule row 1).2 = _
  rw [fifth_prefix,fourth_first rule supported,fifth_first rule supported]
  exact blank_last_step rule supported (rowErode row)

private theorem bit_bound (b : Bool) : bit b ≤ 1 := by cases b <;> decide

private theorem quiet_birth (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (count : Nat) (small : count ≤ 2) : rule false count = false := by
  have no₃ : count ≠ 3 := by omega
  have no₆ : count ≠ 6 := by omega
  rcases supported with rfl | rfl <;> simp [life,highLife,beq_eq_false_iff_ne.mpr no₃,beq_eq_false_iff_ne.mpr no₆]

/-- Through the third generation every seed hole stays dead on the fifth
line. This short invariant does not require a second hole. -/
theorem fifth_dead_third (rule : Rule) (supported : rule = life ∨ rule = highLife) (row : Int → Bool)
    (z : Int) (hole : row z = false) : (fifthReplay rule row 3).2 z = false := by
  let c := (innerReplay rule row 2).2
  let d := (fourthReplay rule row 2).2
  let e := (fifthReplay rule row 2).2
  change innerStep rule (fifthReplay rule row 2).1.1.2 (fifthReplay rule row 2).1.2 e z = false
  rw [fifth_prefix,fourth_prefix]
  change innerStep rule c d e z = false
  have c0 : c z = false := inner_dead rule supported row z hole 2
  have dz (x : Int) (lo : z-1 ≤ x) (hi : x ≤ z+1) : d x = false :=
    fourth_two_near rule supported row z hole x lo hi
  have ez (x : Int) (lo : z-1 ≤ x) (hi : x ≤ z+1) : e x = false := by
    unfold e
    rw [fifth_second rule supported]
    exact moving_front_dead row 2 x z hole (by omega) (by omega)
  unfold innerStep innerCount
  rw [c0,dz (z-1) (by omega) (by omega),dz z (by omega) (by omega),dz (z+1) (by omega) (by omega),
    ez (z-1) (by omega) (by omega),ez z (by omega) (by omega),ez (z+1) (by omega) (by omega)]
  apply quiet_birth rule supported
  have left := bit_bound (c (z-1))
  have right := bit_bound (c (z+1))
  change bit (c (z-1)) + 0 + bit (c (z+1)) + 0 + 0 + 0 + 0 + 0 ≤ 2
  omega

/-- A pair of consecutive holes is a permanent separator of the fifth
line for both rules. The neighboring fourth and fifth rows can each
contribute at most one live cell on the outside of a boundary column. -/
theorem fifth_dead_pair (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (z : Int) (left : row z = false) (right : row (z+1) = false) (t : Nat) :
    (fifthReplay rule row t).2 z = false ∧ (fifthReplay rule row t).2 (z+1) = false := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ ∃ n, t = n+3 by
    by_cases early : t < 3
    · omega
    · exact .inr (.inr (.inr ⟨t-3,by omega⟩))) with rfl | rfl | rfl | ⟨n,rfl⟩
  · exact ⟨rfl,rfl⟩
  · rw [fifth_first rule supported]
    exact ⟨rfl,rfl⟩
  · rw [fifth_second rule supported]
    exact ⟨(moving_dead row z left 2).1,(moving_dead row (z+1) right 2).1⟩
  · induction n with
    | zero =>
      exact ⟨fifth_dead_third rule supported row z left,fifth_dead_third rule supported row (z+1) right⟩
    | succ n ih =>
      let c := (innerReplay rule row (n+3)).2
      let d := (fourthReplay rule row (n+3)).2
      let e := (fifthReplay rule row (n+3)).2
      have near (x : Int) (hole : row x = false) :
          c (x-1) = false ∧ c x = false ∧ c (x+1) = false :=
        ⟨inner_drop_one rule supported row x hole n _ (by omega) (by omega),
          inner_drop_one rule supported row x hole n _ (by omega) (by omega),
          inner_drop_one rule supported row x hole n _ (by omega) (by omega)⟩
      have dL : d z = false := fourth_dead rule supported row z left _
      have dR : d (z+1) = false := fourth_dead rule supported row (z+1) right _
      have eL : e z = false := ih.1
      have eR : e (z+1) = false := ih.2
      change innerStep rule (fifthReplay rule row (n+3)).1.1.2 (fifthReplay rule row (n+3)).1.2 e z = false ∧
        innerStep rule (fifthReplay rule row (n+3)).1.1.2 (fifthReplay rule row (n+3)).1.2 e (z+1) = false
      rw [fifth_prefix,fourth_prefix]
      change innerStep rule c d e z = false ∧ innerStep rule c d e (z+1) = false
      constructor
      · obtain ⟨cL,c0,cR⟩ := near z left
        unfold innerStep innerCount
        rw [dL,dR,eL,eR,cL,c0,cR]
        apply quiet_birth rule supported
        have first := bit_bound (d (z-1))
        have second := bit_bound (e (z-1))
        change 0+0+0+bit (d (z-1))+0+bit (e (z-1))+0+0 ≤ 2
        omega
      · obtain ⟨cL,c0,cR⟩ := near (z+1) right
        have pred : z+1-1 = z := by omega
        unfold innerStep innerCount
        rw [cL,c0,cR,pred,dL,dR,eL,eR]
        apply quiet_birth rule supported
        have first := bit_bound (d (z+1+1))
        have second := bit_bound (e (z+1+1))
        change 0+0+0+0+bit (d (z+1+1))+0+0+bit (e (z+1+1)) ≤ 2
        omega

/-- A closed interval of a seed with a two-hole boundary on each side.
Its interior can contain arbitrary other holes. -/
def clipSeed (row : Int → Bool) (a b : Int) (x : Int) : Bool :=
  if a ≤ x ∧ x ≤ b then row x else false

theorem fifth_clip (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (a b : Int)
    (left₂ : row (a-2) = false) (left₁ : row (a-1) = false)
    (right₁ : row (b+1) = false) (right₂ : row (b+2) = false)
    (t : Nat) (x : Int) (lo : a ≤ x) (hi : x ≤ b) :
    FifthRows.column (fifthReplay rule row t) x =
      FifthRows.column (fifthReplay rule (clipSeed row a b) t) x := by
  have blankAt (time : Nat) (signal : Int → Bool) (z : Int) (hole : signal z = false)
      (last : (fifthReplay rule signal time).2 z = false) :
      FifthRows.column (fifthReplay rule signal time) z = ⟨false,false,false,false,false⟩ := by
    obtain ⟨f,b⟩ := moving_dead signal z hole time
    simp only [FifthRows.column,fifth_prefix,fourth_prefix,innerReplay_pair,f,b,
      inner_dead rule supported signal z hole, fourth_dead rule supported signal z hole,last]
  have leftShift : a-2+1 = a-1 := by omega
  let clip := clipSeed row a b
  have cutLeft₂ : clip (a-2) = false := by simp [clip,clipSeed,show ¬ a ≤ a-2 by omega]
  have cutLeft₁ : clip (a-1) = false := by simp [clip,clipSeed,show ¬ a ≤ a-1 by omega]
  have cutRight₁ : clip (b+1) = false := by simp [clip,clipSeed,show ¬ b+1 ≤ b by omega]
  have cutRight₂ : clip (b+2) = false := by simp [clip,clipSeed,show ¬ b+2 ≤ b by omega]
  induction t generalizing x with
  | zero =>
    change FifthColumn.seed (row x) = FifthColumn.seed (clip x)
    simp [clip,clipSeed,lo,hi]
  | succ t ih =>
    have same (y : Int) (l : a-1 ≤ y) (r : y ≤ b+1) :
        FifthRows.column (fifthReplay rule row t) y =
          FifthRows.column (fifthReplay rule clip t) y := by
      by_cases inside : a ≤ y ∧ y ≤ b
      · exact ih y inside.1 inside.2
      · rcases (show y = a-1 ∨ y = b+1 by omega) with rfl | rfl
        · have after₁ := (fifth_dead_pair rule supported row (a-2) left₂ (leftShift ▸ left₁) t).2
          have after₂ := (fifth_dead_pair rule supported clip (a-2) cutLeft₂ (leftShift ▸ cutLeft₁) t).2
          rw [leftShift] at after₁ after₂
          exact (blankAt t row _ left₁ after₁).trans (blankAt t clip _ cutLeft₁ after₂).symm
        · have shift : b+1+1 = b+2 := by omega
          have after₁ := (fifth_dead_pair rule supported row (b+1) right₁ (shift ▸ right₂) t).1
          have after₂ := (fifth_dead_pair rule supported clip (b+1) cutRight₁ (shift ▸ cutRight₂) t).1
          exact (blankAt t row _ right₁ after₁).trans (blankAt t clip _ cutRight₁ after₂).symm
    change FifthRows.column (fifthTick rule (fifthReplay rule row t)) x =
      FifthRows.column (fifthTick rule (fifthReplay rule clip t)) x
    rw [fifthTick_column,fifthTick_column,same (x-1) (by omega) (by omega),same x (by omega) (by omega),
      same (x+1) (by omega) (by omega)]

private def blankColumn : FifthColumn := FifthColumn.seed false

def readFifthColumn (columns : Vector FifthColumn width) (i : Int) : FifthColumn :=
  if fits : 0 ≤ i ∧ i < width then columns[i.toNat]'((Int.toNat_lt fits.1).mpr fits.2) else blankColumn

def stepFifthPiece (rule : Rule) (columns : Vector FifthColumn width) : Vector FifthColumn width :=
  Vector.ofFn fun i => FifthColumn.next rule (readFifthColumn columns ((i.val : Int)-1))
    columns[i.val] (readFifthColumn columns ((i.val : Int)+1))

theorem stepFifthPiece_exact (rule : Rule) (band : FifthRows) (a : Int) (width : Nat)
    (left : band.column (a-1) = FifthColumn.seed false)
    (right : band.column (a+width) = FifthColumn.seed false) :
    stepFifthPiece rule (cropFifth band a width) = cropFifth (fifthTick rule band) a width := by
  have read (j : Int) (lo : -1 ≤ j) (hi : j ≤ width) :
      readFifthColumn (cropFifth band a width) j = band.column (a+j) := by
    unfold readFifthColumn
    split
    · rename_i fits
      simp only [cropFifth,Vector.getElem_ofFn,Int.toNat_of_nonneg fits.1]
    · rename_i outside
      rcases (show j = -1 ∨ j = width by omega) with before | after
      · rw [before,show a+(-1) = a-1 by omega,left]
        rfl
      · rw [after,right]
        rfl
  apply Vector.ext
  intro i inBounds
  simp only [stepFifthPiece,cropFifth,Vector.getElem_ofFn,fifthTick_column]
  change FifthColumn.next rule (readFifthColumn (cropFifth band a width) ((i : Int)-1)) (band.column (a+i))
    (readFifthColumn (cropFifth band a width) ((i : Int)+1)) = _
  rw [read _ (by omega) (by omega),read _ (by omega) (by omega),
    show a+((i : Int)-1) = a+i-1 by omega,show a+((i : Int)+1) = a+i+1 by omega]

/-- A finite piece with two empty guard columns on each side. The guards
are implicit. Stepping the piece shares the old columns across reads. -/
def runFifthPiece (rule : Rule) (cells : Vector Bool width) (time : Nat) : Vector FifthColumn width :=
  iterate (stepFifthPiece rule) time (cells.map FifthColumn.seed)

theorem clipped_outside (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (a b : Int) (t : Nat) (z : Int) (outside : z < a ∨ b < z) :
    FifthRows.column (fifthReplay rule (clipSeed row a b) t) z = FifthColumn.seed false := by
  let clip := clipSeed row a b
  have dead (x : Int) (out : x < a ∨ b < x) : clip x = false := by
    have no : ¬(a ≤ x ∧ x ≤ b) := by omega
    simp [clip,clipSeed,no]
  have hole := dead z outside
  have fifth : (fifthReplay rule clip t).2 z = false := by
    rcases outside with before | after
    · have shift : z-1+1 = z := by omega
      have atSecond : clip (z-1+1) = false := by rw [shift]; exact hole
      have split := (fifth_dead_pair rule supported clip (z-1) (dead _ (.inl (by omega))) atSecond t).2
      simpa only [shift] using split
    · exact (fifth_dead_pair rule supported clip z hole (dead _ (.inr (by omega))) t).1
  obtain ⟨f,b⟩ := moving_dead clip z hole t
  change FifthRows.column (fifthReplay rule clip t) z = _
  simp only [FifthRows.column,fifth_prefix,fourth_prefix,innerReplay_pair,f,b,
    inner_dead rule supported clip z hole,fourth_dead rule supported clip z hole,fifth,
    blankColumn,FifthColumn.seed]

/-- The finite piece decoder agrees with a clipped planar seed for
arbitrary Boolean input on the piece, including internal single holes. -/
theorem runFifthPiece_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (a : Int) (width t : Nat) (i : Fin width) :
    (runFifthPiece rule (Vector.ofFn fun j : Fin width => row (a+j.val)) t)[i.val] =
      FifthRows.column (fifthReplay rule (clipSeed row a (a+(width : Int)-1)) t) (a+i.val) := by
  let cells := Vector.ofFn fun j : Fin width => row (a+j.val)
  let b := a+(width : Int)-1
  let clip := clipSeed row a b
  have restrict (n : Nat) : runFifthPiece rule cells n = cropFifth (fifthReplay rule clip n) a width := by
    induction n with
    | zero =>
      apply Vector.ext
      intro j bound
      have lo : a ≤ a+(j : Int) := by omega
      have hi : a+(j : Int) ≤ b := by dsimp [b]; omega
      simp [runFifthPiece,iterate,cells,cropFifth,fifthReplay,fifthSeed,movingSeed,FifthRows.column,
        FifthColumn.seed,clip,clipSeed,lo,hi]
    | succ n ih =>
      change stepFifthPiece rule (runFifthPiece rule cells n) = cropFifth (fifthTick rule (fifthReplay rule clip n)) a width
      rw [ih,stepFifthPiece_exact]
      · exact clipped_outside rule supported row a b n (a-1) (.inl (by omega))
      · exact clipped_outside rule supported row a b n (a+width) (.inr (by dsimp [b]; omega))
  change (runFifthPiece rule cells t)[i.val] = _
  rw [restrict,cropFifth,Vector.getElem_ofFn]

theorem runFifthPiece_planar (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (a origin : Int) (width t : Nat) (i : Fin width)
    (left₂ : row (a-2) = false) (left₁ : row (a-1) = false)
    (right₁ : row (a+width) = false) (right₂ : row (a+width+1) = false) :
    ((runFifthPiece rule (Vector.ofFn fun j : Fin width => row (a+j.val)) t)[i.val]).fifth =
      evolve rule t (rowSeed origin row) (a+i.val,origin-t+4) := by
  let b := a+(width : Int)-1
  have r₁ : b+1 = a+width := by dsimp [b]; omega
  have r₂ : b+2 = a+width+1 := by dsimp [b]; omega
  have hi : a+(i.val : Int) ≤ b := by have := i.isLt; dsimp [b]; omega
  rw [runFifthPiece_exact rule supported row a width t i,
    ← fifth_clip rule supported row a b left₂ left₁ (r₁ ▸ right₁) (r₂ ▸ right₂)
      t (a+i.val) (by omega) hi]
  exact fifth_exact rule supported row origin t _

end CVLab.PeriodicColumns
