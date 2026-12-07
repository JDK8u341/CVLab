import CVLab.PeriodicFifthPhases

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
    match (if fifthPortsSettled width ≤ t then readFifthWide high a (a+width-1) t x else none) with
    | some value => value
    | none =>
      if 6 ≤ t ∧ t < fifthRunExpiry width ∧ 2*t+1 ≤ width then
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
    change (match (if fifthPortsSettled width ≤ t then readFifthWide high a (a+width-1) t x else none) with
      | some value => value
      | none => fallback) = (fifthReplay (planarRule high) seed t).2 x
    by_cases late : fifthPortsSettled width ≤ t
    · rw [if_pos late]
      cases choice : readFifthWide high a (a+width-1) t x with
      | none => exact fallback_exact
      | some value =>
        have equal := fifthRun_late_isolate seed high a width t ⟨i,fits⟩
          live (first ▸ leftDead) (last ▸ rightDead) late
        rw [coord] at equal
        exact (readFifthWide_exact high a (a+width-1) t x value choice).trans equal.symm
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

end CVLab.PeriodicColumns
