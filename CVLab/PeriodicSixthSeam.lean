import CVLab.PeriodicPackedSixth

namespace CVLab.PeriodicColumns

private theorem erodedGapColumns_exact (row : Int → Bool) (z : Int) (hole : row z = false) (l r : Nat) :
    erodedGapSixth (sampleWord (rowErode row) (z-l-1) l) (sampleWord (rowErode row) (z+2) r) =
      Vector.ofFn (fun i => SixthColumn.eroded (rowErode row (z-l-1+i.val))) := by
  apply Vector.ext
  intro i fits
  simp only [erodedGapSixth,Vector.getElem_ofFn]
  by_cases before : i < l
  · rw [if_pos before,sampleWord_bit _ _ ⟨i,before⟩]
  · rw [if_neg before]
    by_cases after : l+3 ≤ i
    · rw [if_pos after,sampleWord_bit _ _ ⟨i-(l+3),by omega⟩]
      have same : z+2+((i-(l+3) : Nat) : Int) = z-(l : Int)-1+i := by omega
      simp only [Fin.val_mk,same]
    · rw [if_neg after]
      obtain ⟨left,center,right⟩ := eroded_ring row z hole
      rcases (show z-(l : Int)-1+i = z-1 ∨ z-(l : Int)-1+i = z ∨ z-(l : Int)-1+i = z+1 by omega) with
        eq | eq | eq <;> simp only [eq,left,center,right]

private theorem sixthAfterOne_exact (high : Bool) (row : Int → Bool) (t : Nat) (x : Int) :
    runColumnCone (SixthColumn.next (planarRule high)) t
      (Vector.ofFn fun i => SixthColumn.eroded (rowErode row (x-t+i.val))) =
      (sixthReplay (planarRule high) row (t+1)).column x := by
  let rule := planarRule high
  have supported := ruleChoice high
  have first : sixthReplay rule row 1 =
      (((((rowErode row,rowErode row),rowErode row),fun _ => false),fun _ => false),fun _ => false) := by
    apply Prod.ext
    · exact (sixth_prefix rule row 1).trans (Prod.ext
        ((fifth_prefix rule row 1).trans (fourth_first rule supported row)) (fifth_first rule supported row))
    · cases high <;> rfl
  have step := runColumnCone_exact (sixthTick rule) SixthRows.column (SixthColumn.next rule)
    (sixthTick_column rule) t (sixthReplay rule row 1) x
  rw [first] at step
  change _ = (iterate (sixthTick rule) (t+1) (sixthSeed row)).column x
  rw [show t+1 = 1+t by omega,iterate_split]
  change _ = (iterate (sixthTick rule) t (sixthReplay rule row 1)).column x
  rw [first]
  exact step

private theorem third_at_five_right (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false) :
    (innerReplay (planarRule high) row 5).2 (z+2) = false := by
  have check := gap_at_five_third_zero high (sampleWord (rowErode row) (z-(1 : Nat)-1) 1)
    (sampleWord (rowErode row) (z+2) 5)
  rw [erodedGapColumns_exact row z hole] at check
  have position : z-(1 : Nat)-1 = z+2-(4 : Nat) := by omega
  rw [position,sixthAfterOne_exact, SixthRows.column,FifthRows.column,sixth_prefix,fifth_prefix,fourth_prefix] at check
  exact check

private theorem fifth_at_seven_right (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false) :
    (fifthReplay (planarRule high) row 7).2 (z+1) = false := by
  have check := gap_at_seven_fifth_zero high (sampleWord (rowErode row) (z-(4 : Nat)-1) 4)
    (sampleWord (rowErode row) (z+2) 6)
  rw [erodedGapColumns_exact row z hole] at check
  have position : z-(4 : Nat)-1 = z+1-(6 : Nat) := by omega
  rw [position,sixthAfterOne_exact, SixthRows.column,sixth_prefix] at check
  exact check

private theorem third_right_after_five (high : Bool) (row : Int → Bool) (z : Int)
    (hole : row z = false) (t : Nat) :
    (innerReplay (planarRule high) row (t+5)).2 (z+2) = false := by
  let rule := planarRule high
  have supported := ruleChoice high
  induction t with
  | zero => exact third_at_five_right high row z hole
  | succ t ih =>
    let age := t+5
    let a := (movingReplay row age).1
    let b := (movingReplay row age).2
    let c := (innerReplay rule row age).2
    let x := z+2
    change innerStep rule (innerReplay rule row age).1.1
      (innerReplay rule row age).1.2 c x = false
    rw [innerReplay_pair]
    change innerStep rule a b c x = false
    have front (y : Int) (lo : z+1 ≤ y) (hi : y ≤ z+3) : a y = false :=
      moving_front_dead row age y z hole (by dsimp [age]; omega) (by dsimp [age]; omega)
    have trail (y : Int) (lo : z+1 ≤ y) (hi : y ≤ z+2) : b y = false :=
      trail_drop_two row z hole (t+2) y (by omega) (by omega)
    have third : c (x-1) = false :=
      inner_drop_one rule supported row z hole (t+2) (x-1) (by dsimp [x]; omega) (by dsimp [x]; omega)
    rw [innerStep,innerCount,front (x-1) (by dsimp [x]; omega) (by dsimp [x]; omega),
      front x (by dsimp [x]; omega) (by dsimp [x]; omega),
      front (x+1) (by dsimp [x]; omega) (by dsimp [x]; omega),
      trail (x-1) (by dsimp [x]; omega) (by dsimp [x]; omega),
      trail x (by dsimp [x]; omega) (by dsimp [x]; omega),third,show c x = false from ih]
    cases high <;> cases b (x+1) <;> cases c (x+1) <;> decide

private theorem fifth_right_after_six (high : Bool) (row : Int → Bool) (z : Int)
    (hole : row z = false) (t : Nat) :
    (fifthReplay (planarRule high) row (t+7)).2 (z+1) = false := by
  let rule := planarRule high
  have supported := ruleChoice high
  induction t with
  | zero => exact fifth_at_seven_right high row z hole
  | succ t ih =>
    let age := t+7
    let c := (innerReplay rule row age).2
    let d := (fourthReplay rule row age).2
    let e := (fifthReplay rule row age).2
    change innerStep rule (fifthReplay rule row age).1.1.2
      (fifthReplay rule row age).1.2 e (z+1) = false
    rw [fifth_prefix,fourth_prefix]
    change innerStep rule c d e (z+1) = false
    have cr : c (z+1+1) = false := by
      rw [show z+1+1 = z+2 by omega]
      exact third_right_after_five high row z hole (t+2)
    have third (y : Int) (lo : z ≤ y) (hi : y ≤ z+1) : c y = false :=
      inner_drop_one rule supported row z hole (t+4) y (by omega) hi
    have fourth (y : Int) (lo : z ≤ y) (hi : y ≤ z+1) : d y = false :=
      fourth_near_after_five high row z hole (t+2) y (by omega) hi
    rw [innerStep,innerCount,show z+1-1 = z by omega,cr,
      third z (by omega) (by omega),third (z+1) (by omega) (by omega),
      fourth z (by omega) (by omega),fourth (z+1) (by omega) (by omega),
      show e z = false from fifth_dead_after_five high row z hole (t+1),
      show e (z+1) = false from ih]
    cases high <;> cases d (z+1+1) <;> cases e (z+1+1) <;> decide

/-- Every original hole has a three-column quiet neighborhood on the
fifth moving line from generation seven onwards. -/
theorem fifth_near_after_six (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (t : Nat) (x : Int) (lo : z-1 ≤ x) (hi : x ≤ z+1) :
    (fifthReplay (planarRule high) row (t+7)).2 x = false := by
  rcases (show x = z-1 ∨ x = z ∨ x = z+1 by omega) with atLeft | atHole | atRight
  · subst x
    let mirror := fun y => row (-y)
    have mirroredHole : mirror (-z) = false := by simpa [mirror] using hole
    rw [fifth_exact _ (ruleChoice high) _ 0,row_flip]
    change evolve (planarRule high) (t+7) (rowSeed 0 mirror) (-(z-1),0-((t+7 : Nat) : Int)+4) = false
    rw [show -(z-1) = -z+1 by omega,← fifth_exact _ (ruleChoice high)]
    exact fifth_right_after_six high mirror (-z) mirroredHole t
  · rw [atHole]
    exact fifth_dead_after_five high row z hole (t+1)
  · rw [atRight]
    exact fifth_right_after_six high row z hole t

/-- After generation seven, the sixth cell over a seed hole receives no
new fourth- or fifth-line input. The remaining rule is plain erosion. -/
theorem sixth_hole_erodes (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false) (t : Nat) :
    (sixthReplay (planarRule high) row (t+8)).2 z =
      rowErode (sixthReplay (planarRule high) row (t+7)).2 z := by
  let rule := planarRule high
  let age := t+7
  let d := (fourthReplay rule row age).2
  let e := (fifthReplay rule row age).2
  let f := (sixthReplay rule row age).2
  change innerStep rule (sixthReplay rule row age).1.1.2
    (sixthReplay rule row age).1.2 f z = rowErode f z
  rw [sixth_prefix,fifth_prefix]
  change innerStep rule d e f z = rowErode f z
  have fourth (y : Int) (lo : z-1 ≤ y) (hi : y ≤ z+1) : d y = false :=
    fourth_near_after_five high row z hole (t+2) y lo hi
  have fifth (y : Int) (lo : z-1 ≤ y) (hi : y ≤ z+1) : e y = false :=
    fifth_near_after_six high row z hole t y lo hi
  rw [innerStep,innerCount,rowErode,
    fourth (z-1) (by omega) (by omega),fourth z (by omega) (by omega),fourth (z+1) (by omega) (by omega),
    fifth (z-1) (by omega) (by omega),fifth z (by omega) (by omega),fifth (z+1) (by omega) (by omega)]
  cases high <;> cases f (z-1) <;> cases f z <;> cases f (z+1) <;> decide

private theorem sixth_at_ten (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false) :
    (sixthReplay (planarRule high) row 10).2 z = false := by
  have check := sixth_at_ten_check high (sampleWord (rowErode row) (z-(8 : Nat)-1) 8)
    (sampleWord (rowErode row) (z+2) 8)
  rw [erodedGapColumns_exact row z hole] at check
  have position : z-(8 : Nat)-1 = z-(9 : Nat) := by omega
  rw [position,sixthAfterOne_exact] at check
  exact check

private theorem sixth_life_at_nine (row : Int → Bool) (z : Int) (hole : row z = false) :
    (sixthReplay (planarRule false) row 9).2 z = false := by
  have position : z-(7 : Nat)-1 = z-(8 : Nat) := by omega
  have sample := erodedGapColumns_exact row z hole 7 7
  have point := (congrArg SixthColumn.sixth (sixthAfterOne_exact false row 8 z)).symm
  have clock : (8 : Nat)+1 = 9 := rfl
  simp only [SixthRows.column,clock] at point
  refine point.trans ?_
  have columns : (Vector.ofFn (fun (i : Fin 17) => SixthColumn.eroded (rowErode row (z-(8 : Nat)+i.val)))) =
      erodedGapSixth (sampleWord (rowErode row) (z-(7 : Nat)-1) 7) (sampleWord (rowErode row) (z+2) 7) := by
    rw [sample,position]
  rw [columns]
  exact sixth_at_nine_life_check _ _

theorem sixth_hole_stays_dead (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (start later : Nat) (late : 7 ≤ start) (dead : (sixthReplay (planarRule high) row start).2 z = false) :
    (sixthReplay (planarRule high) row (start+later)).2 z = false := by
  induction later with
  | zero => exact dead
  | succ n ih =>
    have now : start+(n+1) = start+n-7+8 := by omega
    have previous : start+n-7+7 = start+n := by omega
    rw [now,sixth_hole_erodes high row z hole,previous,rowErode,ih,Bool.and_false,Bool.false_and]

/-- Original holes are permanently empty on the sixth line from age
ten, for either rule and without periodicity assumptions. -/
theorem sixth_hole_after_nine (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (t : Nat) (late : 10 ≤ t) : (sixthReplay (planarRule high) row t).2 z = false := by
  have exactClock : 10+(t-10) = t := by omega
  exact exactClock ▸ sixth_hole_stays_dead high row z hole 10 (t-10) (by decide)
    (sixth_at_ten high row z hole)

theorem sixth_life_hole_after_eight (row : Int → Bool) (z : Int) (hole : row z = false)
    (t : Nat) (late : 9 ≤ t) : (sixthReplay life row t).2 z = false := by
  have exactClock : 9+(t-9) = t := by omega
  exact exactClock ▸ sixth_hole_stays_dead false row z hole 9 (t-9) (by decide)
    (sixth_life_at_nine row z hole)

end CVLab.PeriodicColumns
