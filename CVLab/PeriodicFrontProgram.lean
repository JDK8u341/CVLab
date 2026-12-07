import CVLab.PeriodicFifthTerminal
import CVLab.PeriodicUniformMacro

namespace CVLab.PeriodicColumns

private def uniformFifth (high : Bool) (t : Nat) : Bool :=
  if high then decide (2 ≤ t) else t/2%2 == 1

private theorem flatStep (high oldFront old : Bool) :
    innerStep (planarRule high) (fun _ => oldFront) (fun _ => false) (fun _ => old) =
      (fun _ => if high then oldFront || old else Bool.xor oldFront old) := by
  cases high <;> cases oldFront <;> cases old <;> rfl

private theorem uniformFifth_step (high : Bool) (t : Nat) :
    (if high then (t%2 == 1) || uniformFifth high t else Bool.xor (t%2 == 1) (uniformFifth high t)) =
      uniformFifth high (t+1) := by
  cases high
  · by_cases odd : t%2 = 1
    · by_cases last : t/2%2 = 1
      · have next : (t+1)/2%2 = 0 := by omega
        simp [uniformFifth,odd,last,next]
      · have next : (t+1)/2%2 = 1 := by omega
        simp [uniformFifth,odd,last,next]
    · have half : (t+1)/2 = t/2 := by omega
      have even : t%2 = 0 := by omega
      simp [uniformFifth,even,half]
  · by_cases early : t < 2
    · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> rfl
    · simp [uniformFifth,show 2 ≤ t by omega,show 2 ≤ t+1 by omega]

theorem fifth_full_exact (high : Bool) (t : Nat) :
    (fifthReplay (planarRule high) (fun _ => true) t).2 = fun _ => uniformFifth high t := by
  let rule := planarRule high
  have supported : rule = life ∨ rule = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  induction t with
  | zero => cases high <;> rfl
  | succ t ih =>
    change innerStep rule (fifthReplay rule (fun _ => true) t).1.1.2
      (fifthReplay rule (fun _ => true) t).1.2 (fifthReplay rule (fun _ => true) t).2 = _
    rw [fifth_prefix,fourth_prefix,inner_full rule supported,fourth_full rule supported,ih,flatStep]
    exact funext fun _ => uniformFifth_step high t

private def readFifthDistances (seed : Int → Bool) (high : Bool) (t : Nat) (x left right : Int) : Bool :=
  if left = 0 ∨ right = 0 then if t = 5 then fifthPulse seed x else false
  else
    let width := (left+right-1).toNat
    let i := (left-1).toNat
    let a := x-left+1
    if fifthPortsSettled width ≤ t then readFifthIsolated high a (a+width-1) t x
    else if 6 ≤ t ∧ t < fifthRunExpiry width ∧ 2*t+1 ≤ width then
      (fifthCone (planarRule high) seed t x).fifth
    else if fits : i < width then
      (FifthRunProgram.compileForTime seed a width t).read high t ⟨i,fits⟩
    else false

private theorem readFifthDistances_exact {p : Nat} (row : Row p) (high : Bool) (t : Nat) (x left right : Int)
    (leftNear : DeadDistance row (leftDistance x) left)
    (rightNear : DeadDistance row (rightDistance x) right) :
    readFifthDistances (fun z => row (residue p z)) high t x left right =
      (fifthReplay (planarRule high) (fun z => row (residue p z)) t).2 x := by
  let seed := fun z => row (residue p z)
  obtain ⟨leftDead,rightDead,clear⟩ := deadDistance_bounds row x left right leftNear rightNear
  unfold readFifthDistances
  split
  · rename_i found
    have hole : seed x = false := by
      rcases found with h | h
      · simpa [seed,h] using leftDead
      · simpa [seed,h] using rightDead
    exact (fifth_hole_trace high seed x hole t).symm
  · rename_i off
    have l := leftNear.nonneg
    have r := rightNear.nonneg
    let width := (left+right-1).toNat
    let i := (left-1).toNat
    let a := x-left+1
    have fits : i < width := by dsimp [i,width]; omega
    have coord : a+(i : Int) = x := by dsimp [a,i]; omega
    have last : a+(width : Int) = x+right := by dsimp [a,width]; omega
    have first : a-1 = x-left := by dsimp [a]; omega
    have live (z : Int) (lower : a ≤ z) (upper : z < a+width) : seed z = true :=
      clear z lower (by omega)
    let fallback := if 6 ≤ t ∧ t < fifthRunExpiry width ∧ 2*t+1 ≤ width then
      (fifthCone (planarRule high) seed t x).fifth
      else if h : i < width then (FifthRunProgram.compileForTime seed a width t).read high t ⟨i,h⟩
      else false
    have fallback_exact : fallback = (fifthReplay (planarRule high) seed t).2 x := by
      dsimp only [fallback]
      split
      · exact congrArg FifthColumn.fifth (fifthCone_exact (planarRule high) seed t x)
      · have result := FifthRunProgram.read_exact seed high a width t ⟨i,fits⟩
           live (first ▸ leftDead) (last ▸ rightDead)
        exact (FifthRunProgram.compileForTime_read seed high a width t ⟨i,fits⟩).trans
          (result.trans (congrArg ((fifthReplay (planarRule high) seed t).2) coord))
    change (if fifthPortsSettled width ≤ t then readFifthIsolated high a (a+width-1) t x else fallback) =
      (fifthReplay (planarRule high) seed t).2 x
    by_cases late : fifthPortsSettled width ≤ t
    · rw [if_pos late]
      have equal := fifthRun_late_isolate seed high a width t ⟨i,fits⟩
        live (first ▸ leftDead) (last ▸ rightDead) late
      rw [coord] at equal
      exact (readFifthIsolated_exact high a (a+width-1) t x (by omega)).trans equal.symm
    · rw [if_neg late]
      exact fallback_exact

/-- Read on the fifth moving line using the existing periodic hole
index and the two pulses of the selected run. -/
def SparseRow.fifth (row : SparseRow p) (high : Bool) (t : Nat) (x : Int) : Bool :=
  row.readSeparated x (uniformFifth high t)
    (readFifthDistances (fun z => row.alive (residue p z)) high t x)

theorem SparseRow.fifth_exact (row : SparseRow p) (high : Bool) (t : Nat) (x : Int) :
    row.fifth high t x =
      (fifthReplay (planarRule high) (fun z => row.alive (residue p z)) t).2 x := by
  apply row.readSeparated_exact x
  · intro all
    have full : (fun z => row.alive (residue p z)) = fun _ => true := funext fun z => all (residue p z)
    rw [full,fifth_full_exact]
  · exact readFifthDistances_exact row.alive high t x

private def uniformSixth (high : Bool) (t : Nat) : Bool :=
  if high then decide (3 ≤ t ∧ t%2 = 1) else t%4 == 3

private theorem uniformSixth_exact (high : Bool) (t : Nat) :
    (sixthReplay (planarRule high) (fun _ => true) t).2 = fun _ => uniformSixth high t := by
  let rule := planarRule high
  have update (a b : Bool) :
      innerStep rule (fun _ => false) (fun _ => a) (fun _ => b) = fun _ => Bool.xor a b := by
    cases high <;> cases a <;> cases b <;> rfl
  induction t with
  | zero => cases high <;> rfl
  | succ t ih =>
    change innerStep rule (sixthReplay rule (fun _ => true) t).1.1.2
      (sixthReplay rule (fun _ => true) t).1.2 (sixthReplay rule (fun _ => true) t).2 = _
    rw [sixth_prefix,fifth_prefix,fourth_full rule (ruleChoice high),fifth_full_exact,ih,update]
    funext x
    cases high
    · rcases (show t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 by omega) with c | c | c | c <;>
        have hf : t/2%2 = (t%4)/2 := by omega
      all_goals
        have next : (t+1)%4 = (t%4+1)%4 := by omega
        simp [uniformFifth,uniformSixth,hf,next,c]
    · by_cases early : t < 2
      · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> rfl
      · have past : 2 ≤ t := by omega
        by_cases odd : t%2 = 1
        · simp [uniformFifth,uniformSixth,past,odd,show 3 ≤ t by omega,show (t+1)%2 ≠ 1 by omega]
        · simp [uniformFifth,uniformSixth,past,odd,show 3 ≤ t+1 by omega,show (t+1)%2 = 1 by omega]

private def readSixthDistances (seed : Int → Bool) (high : Bool) (t : Nat) (x left right : Int) : Bool :=
  if left = 0 ∨ right = 0 then
    if 10 ≤ t then false else (sixthCone (planarRule high) seed t x).sixth
  else
    let width := (left+right-1).toNat
    if 10 ≤ t ∧ 20 ≤ width then readSixthIsolated high (x-left+1) (x+right-1) t x
    else readSixthFinite high seed width t x

private theorem readSixthDistances_exact {p : Nat} (row : Row p) (high : Bool) (t : Nat) (x left right : Int)
    (leftNear : DeadDistance row (leftDistance x) left)
    (rightNear : DeadDistance row (rightDistance x) right) :
    readSixthDistances (fun z => row (residue p z)) high t x left right =
      (sixthReplay (planarRule high) (fun z => row (residue p z)) t).2 x := by
  let seed := fun z => row (residue p z)
  obtain ⟨leftDead,rightDead,clear⟩ := deadDistance_bounds row x left right leftNear rightNear
  unfold readSixthDistances
  split
  · next found =>
    have hole : seed x = false := by
      rcases found with h | h
      · simpa [seed,h] using leftDead
      · simpa [seed,h] using rightDead
    split
    · next late => exact (sixth_hole_after_nine high seed x hole t late).symm
    · exact congrArg SixthColumn.sixth (sixthCone_exact _ _ _ _)
  · next off =>
    let a := x-left+1
    let b := x+right-1
    let width := (left+right-1).toNat
    have l := leftNear.nonneg
    have r := rightNear.nonneg
    have edges : a-1 = x-left ∧ b+1 = x+right := by dsimp [a,b]; omega
    have order : a ≤ x ∧ x ≤ b := by dsimp [a,b]; omega
    have count : a+(width : Int) = b+1 := by dsimp [width,a,b]; omega
    have on (z : Int) (lower : a ≤ z) (upper : z ≤ b) : seed z = true :=
      clear z lower upper
    change (if 10 ≤ t ∧ 20 ≤ width then readSixthIsolated high a b t x
      else readSixthFinite high seed width t x) = _
    split
    · next usable =>
      have isolated := sixth_run_isolate high seed a b (by omega) on
        (edges.1 ▸ leftDead) (edges.2 ▸ rightDead) t usable.1 x order.1 order.2
      exact (readSixthIsolated_exact high a b t x (by omega)).trans
        (congrArg SixthColumn.sixth isolated).symm
    · exact readSixthFinite_exact high seed a width t x (fun z lo hi => on z lo (by omega))
        (edges.1 ▸ leftDead) (count ▸ edges.2 ▸ rightDead) order.1 (by omega)

/-- Read the sixth moving line through the indexed endpoints of its run. -/
def SparseRow.sixth (row : SparseRow p) (high : Bool) (t : Nat) (x : Int) : Bool :=
  row.readSeparated x (uniformSixth high t)
    (readSixthDistances (fun z => row.alive (residue p z)) high t x)

theorem SparseRow.sixth_exact (row : SparseRow p) (high : Bool) (t : Nat) (x : Int) :
    row.sixth high t x =
      (sixthReplay (planarRule high) (fun z => row.alive (residue p z)) t).2 x := by
  apply row.readSeparated_exact x
  · intro all
    have full : (fun z => row.alive (residue p z)) = fun _ => true := funext fun z => all (residue p z)
    rw [full,uniformSixth_exact]
  · exact readSixthDistances_exact row.alive high t x

private theorem uniformSeventh_exact (high : Bool) (t : Nat) :
    (seventhReplay (planarRule high) (fun _ => true) t).2 = fun _ => uniformSixth high t := by
  let rule := planarRule high
  have update (a b : Bool) :
      innerStep rule (fun _ => a) (fun _ => b) (fun _ => b) = fun _ => a && !b := by
    cases high <;> cases a <;> cases b <;> rfl
  induction t with
  | zero => cases high <;> rfl
  | succ t ih =>
    change innerStep rule (seventhReplay rule (fun _ => true) t).1.1.2
      (seventhReplay rule (fun _ => true) t).1.2 (seventhReplay rule (fun _ => true) t).2 = _
    rw [seventh_prefix,sixth_prefix,fifth_full_exact,uniformSixth_exact,ih,update]
    funext x
    cases high
    · rcases (show t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 by omega) with c | c | c | c <;>
        have hf : t/2%2 = (t%4)/2 := by omega
      all_goals
        have next : (t+1)%4 = (t%4+1)%4 := by omega
        simp [uniformFifth,uniformSixth,hf,next,c]
    · by_cases early : t < 2
      · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> rfl
      · have past : 2 ≤ t := by omega
        by_cases odd : t%2 = 1
        · simp [uniformFifth,uniformSixth,past,odd,show 3 ≤ t by omega,show (t+1)%2 ≠ 1 by omega]
        · simp [uniformFifth,uniformSixth,past,odd,show 3 ≤ t+1 by omega,show (t+1)%2 = 1 by omega]

private def readSeventhDistances (seed : Int → Bool) (high : Bool) (t : Nat) (x left right : Int) : Bool :=
  if left = 0 ∨ right = 0 then
    if 11 ≤ t then false else (seventhCone (planarRule high) seed t x).seventh
  else
    let width := (left+right-1).toNat
    if 11 ≤ t ∧ 22 ≤ width then readSeventhIsolated high (x-left+1) (x+right-1) t x
    else readSeventhFinite high seed width t x

private theorem readSeventhDistances_exact {p : Nat} (row : Row p) (high : Bool) (t : Nat) (x left right : Int)
    (leftNear : DeadDistance row (leftDistance x) left)
    (rightNear : DeadDistance row (rightDistance x) right) :
    readSeventhDistances (fun z => row (residue p z)) high t x left right =
      (seventhReplay (planarRule high) (fun z => row (residue p z)) t).2 x := by
  let seed := fun z => row (residue p z)
  obtain ⟨leftDead,rightDead,clear⟩ := deadDistance_bounds row x left right leftNear rightNear
  unfold readSeventhDistances
  split
  · next found =>
    have hole : seed x = false := by
      rcases found with h | h
      · simpa [seed,h] using leftDead
      · simpa [seed,h] using rightDead
    split
    · next late =>
      have settled : seventhHoleSettled high ≤ 11 := by cases high <;> decide
      exact (seventh_hole_settled high seed x hole t (Nat.le_trans settled late)).symm
    · exact congrArg SeventhColumn.seventh (seventhCone_exact _ _ _ _)
  · next off =>
    let a := x-left+1
    let b := x+right-1
    let width := (left+right-1).toNat
    have l := leftNear.nonneg
    have r := rightNear.nonneg
    have edges : a-1 = x-left ∧ b+1 = x+right := by dsimp [a,b]; omega
    have order : a ≤ x ∧ x ≤ b := by dsimp [a,b]; omega
    have count : a+(width : Int) = b+1 := by dsimp [width,a,b]; omega
    have on (z : Int) (lower : a ≤ z) (upper : z ≤ b) : seed z = true :=
      clear z lower upper
    change (if 11 ≤ t ∧ 22 ≤ width then readSeventhIsolated high a b t x
      else readSeventhFinite high seed width t x) = _
    split
    · next usable =>
      have isolated := seventh_run_isolate high seed a b (by omega) on
        (edges.1 ▸ leftDead) (edges.2 ▸ rightDead) t usable.1 x order.1 order.2
      exact (readSeventhIsolated_exact high a b t x (by omega)).trans
        (congrArg SeventhColumn.seventh isolated).symm
    · exact readSeventhFinite_exact high seed a width t x (fun z lo hi => on z lo (by omega))
        (edges.1 ▸ leftDead) (count ▸ edges.2 ▸ rightDead) order.1 (by omega)

/-- Read the seventh moving line through the indexed endpoints of its run. -/
def SparseRow.seventh (row : SparseRow p) (high : Bool) (t : Nat) (x : Int) : Bool :=
  row.readSeparated x (uniformSixth high t)
    (readSeventhDistances (fun z => row.alive (residue p z)) high t x)

theorem SparseRow.seventh_exact (row : SparseRow p) (high : Bool) (t : Nat) (x : Int) :
    row.seventh high t x =
      (seventhReplay (planarRule high) (fun z => row.alive (residue p z)) t).2 x := by
  apply row.readSeparated_exact x
  · intro all
    have full : (fun z => row.alive (residue p z)) = fun _ => true := funext fun z => all (residue p z)
    rw [full,uniformSeventh_exact]
  · exact readSeventhDistances_exact row.alive high t x

private theorem uniformEighth_exact (high : Bool) (t : Nat) :
    (eighthReplay (planarRule high) (fun _ => true) t).2 = fun _ => false := by
  let rule := planarRule high
  have update (b : Bool) :
      innerStep rule (fun _ => b) (fun _ => b) (fun _ => false) = fun _ => false := by
    cases high <;> cases b <;> rfl
  induction t with
  | zero => rfl
  | succ t ih =>
    change innerStep rule (eighthReplay rule (fun _ => true) t).1.1.2
      (eighthReplay rule (fun _ => true) t).1.2 (eighthReplay rule (fun _ => true) t).2 = _
    rw [eighth_prefix,seventh_prefix,uniformSixth_exact,uniformSeventh_exact,ih,update]

private def readEighthDistances (seed : Int → Bool) (high : Bool) (t : Nat) (x left right : Int) : Bool :=
  if left = 0 ∨ right = 0 then
    if 15 ≤ t then false else (eighthCone (planarRule high) seed t x).eighth
  else
    let width := (left+right-1).toNat
    if 15 ≤ t ∧ 30 ≤ width then readEighthIsolated high (x-left+1) (x+right-1) t x
    else readEighthFinite high seed width t x

private theorem readEighthDistances_exact {p : Nat} (row : Row p) (high : Bool) (t : Nat) (x left right : Int)
    (leftNear : DeadDistance row (leftDistance x) left)
    (rightNear : DeadDistance row (rightDistance x) right) :
    readEighthDistances (fun z => row (residue p z)) high t x left right =
      (eighthReplay (planarRule high) (fun z => row (residue p z)) t).2 x := by
  let seed := fun z => row (residue p z)
  obtain ⟨leftDead,rightDead,clear⟩ := deadDistance_bounds row x left right leftNear rightNear
  unfold readEighthDistances
  split
  · next found =>
    have hole : seed x = false := by
      rcases found with h | h
      · simpa [seed,h] using leftDead
      · simpa [seed,h] using rightDead
    split
    · next late =>
      have settled : eighthHoleSettled high ≤ 15 := by cases high <;> decide
      exact (eighth_hole_settled high seed x hole t (Nat.le_trans settled late)).symm
    · exact congrArg EighthColumn.eighth (eighthCone_exact _ _ _ _)
  · next off =>
    let a := x-left+1
    let b := x+right-1
    let width := (left+right-1).toNat
    have l := leftNear.nonneg
    have r := rightNear.nonneg
    have edges : a-1 = x-left ∧ b+1 = x+right := by dsimp [a,b]; omega
    have order : a ≤ x ∧ x ≤ b := by dsimp [a,b]; omega
    have count : a+(width : Int) = b+1 := by dsimp [width,a,b]; omega
    have on (z : Int) (lower : a ≤ z) (upper : z ≤ b) : seed z = true :=
      clear z lower upper
    change (if 15 ≤ t ∧ 30 ≤ width then readEighthIsolated high a b t x
      else readEighthFinite high seed width t x) = _
    split
    · next usable =>
      have isolated := eighth_run_isolate high seed a b (by omega) on
        (edges.1 ▸ leftDead) (edges.2 ▸ rightDead) t usable.1 x order.1 order.2
      exact (readEighthIsolated_exact high a b t x (by omega)).trans
        (congrArg EighthColumn.eighth isolated).symm
    · exact readEighthFinite_exact high seed a width t x (fun z lo hi => on z lo (by omega))
        (edges.1 ▸ leftDead) (count ▸ edges.2 ▸ rightDead) order.1 (by omega)

/-- Read the eighth moving line through the indexed endpoints of its run. -/
def SparseRow.eighth (row : SparseRow p) (high : Bool) (t : Nat) (x : Int) : Bool :=
  row.readSeparated x false
    (readEighthDistances (fun z => row.alive (residue p z)) high t x)

theorem SparseRow.eighth_exact (row : SparseRow p) (high : Bool) (t : Nat) (x : Int) :
    row.eighth high t x =
      (eighthReplay (planarRule high) (fun z => row.alive (residue p z)) t).2 x := by
  apply row.readSeparated_exact x
  · intro all
    have full : (fun z => row.alive (residue p z)) = fun _ => true := funext fun z => all (residue p z)
    rw [full,uniformEighth_exact]
  · exact readEighthDistances_exact row.alive high t x

/-- A finite seed representation with a time parameter. Every point of the
resulting infinite periodic configuration has a total decoder. -/
structure FrontProgram (p : Nat) where
  row : SparseRow p
  origin : Int
  time : Nat := 0

def FrontProgram.advance (program : FrontProgram p) (delta : Nat) : FrontProgram p :=
  { program with time := program.time+delta }

theorem FrontProgram.advance_add (program : FrontProgram p) (a b : Nat) :
    (program.advance a).advance b = program.advance (a+b) := by simp [advance,Nat.add_assoc]

private def FrontProgram.seedRows (program : FrontProgram p) : Signal p :=
  fun y i => (y == program.origin) && program.row.alive i

def FrontProgram.initial (program : FrontProgram p) : Config :=
  rowSeed program.origin (fun x => program.row.alive (residue p x))

theorem FrontProgram.initial_periodic (program : FrontProgram p) : Periodic p program.initial :=
  place_periodic program.seedRows

private def FrontProgram.interior (program : FrontProgram p) (high : Bool) (site : Point) : Bool :=
  let grid := crop (site.2-program.time) (expandedHeight 1 program.time) program.seedRows
  ((runBand (encoding high) 1 program.time grid).get 0).get (residue p site.1)

theorem FrontProgram.fifth_exact (program : FrontProgram p) (high : Bool) (x : Int) :
    program.row.fifth high program.time x = evolve (planarRule high) program.time program.initial
      (x,program.origin-program.time+4) := by
  have supported : planarRule high = life ∨ planarRule high = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  rw [SparseRow.fifth_exact,CVLab.PeriodicColumns.fifth_exact _ supported]
  rfl

theorem FrontProgram.fifth_above (program : FrontProgram p) (high : Bool) (x : Int) :
    program.row.fifth high program.time x = evolve (planarRule high) program.time program.initial
      (x,program.origin+program.time-4) := by
  have supported : planarRule high = life ∨ planarRule high = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  rw [SparseRow.fifth_exact,CVLab.PeriodicColumns.fifth_above _ supported]
  rfl

theorem FrontProgram.sixth_exact (program : FrontProgram p) (high : Bool) (x : Int) :
    program.row.sixth high program.time x = evolve (planarRule high) program.time program.initial
      (x,program.origin-program.time+5) := by
  rw [SparseRow.sixth_exact,CVLab.PeriodicColumns.sixth_exact _ (ruleChoice high)]
  rfl

theorem FrontProgram.sixth_above (program : FrontProgram p) (high : Bool) (x : Int) :
    program.row.sixth high program.time x = evolve (planarRule high) program.time program.initial
      (x,program.origin+program.time-5) := by
  rw [SparseRow.sixth_exact]
  exact (congrArg SixthColumn.sixth (sixthCone_exact _ _ _ _)).symm.trans
    (sixthCone_above _ (ruleChoice high) _ _ _ _)

theorem FrontProgram.seventh_exact (program : FrontProgram p) (high : Bool) (x : Int) :
    program.row.seventh high program.time x = evolve (planarRule high) program.time program.initial
      (x,program.origin-program.time+6) := by
  rw [SparseRow.seventh_exact,CVLab.PeriodicColumns.seventh_exact _ (ruleChoice high)]
  rfl

theorem FrontProgram.seventh_above (program : FrontProgram p) (high : Bool) (x : Int) :
    program.row.seventh high program.time x = evolve (planarRule high) program.time program.initial
      (x,program.origin+program.time-6) := by
  rw [SparseRow.seventh_exact,CVLab.PeriodicColumns.seventh_above _ (ruleChoice high)]
  rfl

theorem FrontProgram.eighth_exact (program : FrontProgram p) (high : Bool) (x : Int) :
    program.row.eighth high program.time x = evolve (planarRule high) program.time program.initial
      (x,program.origin-program.time+7) := by
  rw [SparseRow.eighth_exact,CVLab.PeriodicColumns.eighth_exact _ (ruleChoice high)]
  rfl

theorem FrontProgram.eighth_above (program : FrontProgram p) (high : Bool) (x : Int) :
    program.row.eighth high program.time x = evolve (planarRule high) program.time program.initial
      (x,program.origin+program.time-7) := by
  rw [SparseRow.eighth_exact,CVLab.PeriodicColumns.eighth_above _ (ruleChoice high)]
  rfl

/-- Fast readout at both arrival boundaries and seven lines immediately
inside each one, with local periodic-band evaluation farther inside. -/
private def FrontProgram.readGeneral (program : FrontProgram p) (high : Bool) (site : Point) : Bool :=
  let lo := program.origin-(program.time : Int)
  let hi := program.origin+(program.time : Int)
  if site.2 < lo ∨ hi < site.2 then false
  else if site.2 = lo ∨ site.2 = hi then program.row.front program.time site.1
  else if site.2 = lo+1 ∨ site.2 = hi-1 then program.row.trail program.time site.1
  else if site.2 = lo+2 ∨ site.2 = hi-2 then program.row.inner program.time site.1
  else if site.2 = lo+3 ∨ site.2 = hi-3 then program.row.fourth program.time site.1
  else if site.2 = lo+4 ∨ site.2 = hi-4 then program.row.fifth high program.time site.1
  else if site.2 = lo+5 ∨ site.2 = hi-5 then program.row.sixth high program.time site.1
  else if site.2 = lo+6 ∨ site.2 = hi-6 then program.row.seventh high program.time site.1
  else if site.2 = lo+7 ∨ site.2 = hi-7 then program.row.eighth high program.time site.1
  else program.interior high site

private theorem FrontProgram.readGeneral_exact (program : FrontProgram p) (high : Bool) (site : Point) :
    program.readGeneral high site = evolve (planarRule high) program.time program.initial site := by
  have supported : planarRule high = life ∨ planarRule high = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  have quiet : planarRule high false 0 = false := by cases high <;> rfl
  unfold readGeneral
  dsimp only
  split
  · next outside =>
    rcases outside with below | above
    · exact (beforeFront _ quiet program.origin _ (by
        intro q low
        simp [initial,rowSeed,beq_eq_false_iff_ne.mpr (by omega : q.2 ≠ program.origin)])
        program.time site below).symm
    · unfold initial
      rw [rowSeed_evolve_reflect]
      exact (beforeFront _ quiet (-program.origin) _ (by
        intro q low
        simp [rowSeed,beq_eq_false_iff_ne.mpr (by omega : q.2 ≠ -program.origin)])
        program.time (site.1,-site.2) (by change -site.2 < -program.origin-program.time; omega)).symm
  · split
    · next edge =>
      rw [SparseRow.front_exact]
      rcases edge with bottom | top
      · have point : site = (site.1,program.origin-program.time) := Prod.ext rfl bottom
        exact (leadingRow_exact _ supported program.row.alive program.origin program.time site.1).trans
          (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
      · have point : site = (site.1,program.origin+program.time) := Prod.ext rfl top
        exact (leadingRow_above_exact _ supported program.row.alive program.origin program.time site.1).trans
          (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
    · split
      · next edge =>
        rw [SparseRow.trail_exact]
        rcases edge with bottom | top
        · have point : site = (site.1,program.origin-program.time+1) := Prod.ext rfl bottom
          exact (trailingRow_seed _ supported program.row.alive program.origin program.time site.1).trans
            (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
        · have point : site = (site.1,program.origin+program.time-1) := Prod.ext rfl top
          exact (trailingRow_seed_above _ supported program.row.alive program.origin program.time site.1).trans
            (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
      · split
        · next edge =>
          rw [SparseRow.inner_exact program.row _ supported]
          rcases edge with bottom | top
          · have point : site = (site.1,program.origin-program.time+2) := Prod.ext rfl bottom
            exact (innerReplay_exact _ supported _ program.origin program.time site.1).trans
              (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
          · have point : site = (site.1,program.origin+program.time-2) := Prod.ext rfl top
            exact (innerReplay_above _ supported _ program.origin program.time site.1).trans
              (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
        · split
          · next edge =>
            rw [SparseRow.fourth_exact program.row _ supported]
            rcases edge with bottom | top
            · have point : site = (site.1,program.origin-program.time+3) := Prod.ext rfl bottom
              exact (fourth_exact _ supported _ program.origin program.time site.1).trans
                (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
            · have point : site = (site.1,program.origin+program.time-3) := Prod.ext rfl top
              exact (fourth_above _ supported _ program.origin program.time site.1).trans
                (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
          · split
            · next edge =>
              rcases edge with bottom | top
              · have point : site = (site.1,program.origin-program.time+4) := Prod.ext rfl bottom
                exact (program.fifth_exact high site.1).trans
                  (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
              · have point : site = (site.1,program.origin+program.time-4) := Prod.ext rfl top
                exact (program.fifth_above high site.1).trans
                  (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
            · split
              · next edge =>
                rcases edge with bottom | top
                · have point : site = (site.1,program.origin-program.time+5) := Prod.ext rfl bottom
                  exact (program.sixth_exact high site.1).trans
                    (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
                · have point : site = (site.1,program.origin+program.time-5) := Prod.ext rfl top
                  exact (program.sixth_above high site.1).trans
                    (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
              · split
                · next edge =>
                  rcases edge with bottom | top
                  · have point : site = (site.1,program.origin-program.time+6) := Prod.ext rfl bottom
                    exact (program.seventh_exact high site.1).trans
                      (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
                  · have point : site = (site.1,program.origin+program.time-6) := Prod.ext rfl top
                    exact (program.seventh_above high site.1).trans
                      (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
                · split
                  · next edge =>
                    rcases edge with bottom | top
                    · have point : site = (site.1,program.origin-program.time+7) := Prod.ext rfl bottom
                      exact (program.eighth_exact high site.1).trans
                        (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
                    · have point : site = (site.1,program.origin+program.time-7) := Prod.ext rfl top
                      exact (program.eighth_above high site.1).trans
                        (congrArg (evolve (planarRule high) program.time program.initial) point.symm)
                  · unfold interior
                    dsimp only
                    rw [runBand_exact (encoding high) site.2 1 program.time program.seedRows]
                    change ((crop site.2 1 (replay (encoding high) program.time program.seedRows))[0])[residue p site.1] = _
                    simp only [crop,Vector.getElem_ofFn,Int.ofNat_zero,Int.add_zero]
                    change (Vector.ofFn (fun i => replay (encoding high) program.time program.seedRows site.2 i))[
                      (residue p site.1).val] = _
                    rw [Vector.getElem_ofFn]
                    exact congrFun (replay_exact (encoding high) program.time program.seedRows) site

/-- Use the algebraic reader at every depth for a full row. Other
periodic seeds use the indexed front and periodic-band decoder. -/
def FrontProgram.read (program : FrontProgram p) (high : Bool) (site : Point) : Bool :=
  if program.row.isFull then readUniformRow high program.time (site.2-program.origin+program.time)
  else program.readGeneral high site

theorem FrontProgram.read_exact (program : FrontProgram p) (high : Bool) (site : Point) :
    program.read high site = evolve (planarRule high) program.time program.initial site := by
  unfold FrontProgram.read
  split
  · next full =>
    have filled := program.row.isFull_iff.mp full
    have same : program.initial = rowSeed program.origin (fun _ => true) := by
      funext s
      simp only [FrontProgram.initial,rowSeed,filled]
    rw [same]
    exact readUniformRow_translate high program.time program.origin site
  · exact program.readGeneral_exact high site

theorem FrontProgram.advance_exact (program : FrontProgram p) (high : Bool) (delta : Nat) :
    (program.advance delta).read high = evolve (planarRule high) delta (program.read high) := by
  have current : program.read high = evolve (planarRule high) program.time program.initial :=
    funext (program.read_exact high)
  rw [current,← evolve_add]
  exact funext ((program.advance delta).read_exact high)

theorem FrontProgram.read_periodic (program : FrontProgram p) (high : Bool) : Periodic p (program.read high) := by
  rw [funext (program.read_exact high)]
  change Periodic p (evolve (planarRule high) program.time (place program.seedRows))
  rw [← replay_exact (encoding high) program.time program.seedRows]
  exact place_periodic _

def FrontProgram.leadingWindow (program : FrontProgram p) (start : Int) (width : Nat) : Vector Bool width :=
  Vector.ofFn fun i => program.row.front program.time (start+i.val)

theorem FrontProgram.leadingWindow_exact (program : FrontProgram p) (high : Bool)
    (start : Int) (width : Nat) (i : Fin width) :
    (program.leadingWindow start width).get i =
      evolve (planarRule high) program.time program.initial (start+(i.val : Int),program.origin-program.time) := by
  have supported : planarRule high = life ∨ planarRule high = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  change (program.leadingWindow start width)[i.val] = _
  rw [leadingWindow,Vector.getElem_ofFn,SparseRow.front_exact]
  exact leadingRow_exact _ supported program.row.alive program.origin program.time (start+i.val)

def FrontProgram.trailingWindow (program : FrontProgram p) (start : Int) (width : Nat) :
    Vector Bool width :=
  Vector.ofFn fun i => program.row.trail program.time (start+i.val)

theorem FrontProgram.trailingWindow_exact (program : FrontProgram p) (high : Bool)
    (start : Int) (width : Nat) (i : Fin width) :
    (program.trailingWindow start width).get i =
      evolve (planarRule high) program.time program.initial (start+(i.val : Int),program.origin-program.time+1) := by
  have supported : planarRule high = life ∨ planarRule high = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  change (program.trailingWindow start width)[i.val] = _
  rw [trailingWindow,Vector.getElem_ofFn,SparseRow.trail_exact]
  exact trailingRow_seed _ supported program.row.alive program.origin program.time (start+i.val)

/-- A single full row still distinguishes the rules farther inside.
This witness is at the fifth moving row after five ticks. -/
theorem singleRow_fifth_diff :
    evolve life 5 (rowSeed 0 (fun _ => true)) (0,-1) = false ∧
    evolve highLife 5 (rowSeed 0 (fun _ => true)) (0,-1) = true := by
  let program : FrontProgram 0 := ⟨SparseRow.full 0,0,5⟩
  change evolve (planarRule false) 5 program.initial (0,-1) = false ∧
    evolve (planarRule true) 5 program.initial (0,-1) = true
  rw [← program.read_exact false (0,-1),← program.read_exact true (0,-1)]
  have full : program.row.isFull = true := (program.row.isFull_iff).mpr
    (fun i => (SparseRow.ofZeros_alive 0 [] i).mpr (by simp))
  simp only [FrontProgram.read,if_pos full]
  decide +kernel

end CVLab.PeriodicColumns
