import CVLab.PeriodicFifthRunProgram

namespace CVLab.PeriodicColumns

def FifthRunProgram.withoutPulses (run : FifthRunProgram) : FifthRunProgram :=
  { run with leftPulse := false, rightPulse := false }

/-- The age at which both port values may be dropped. -/
def fifthPortsSettled (width : Nat) : Nat :=
  if width = 5 then 10 else if width = 7 then 12 else if width < 5 then 6 else 7

private theorem settled_ge_six (width : Nat) : 6 ≤ fifthPortsSettled width := by
  unfold fifthPortsSettled
  repeat' first | omega | split

private def sixthColumn (run : FifthRunProgram) (high : Bool) (x : Int) : FifthColumn :=
  readFifthColumn (run.afterExchange high 0) (x-run.start)

private theorem sixthColumn_exact (run : FifthRunProgram) (high : Bool) (x : Int) :
    sixthColumn run high x = if run.start ≤ x ∧ x < run.start+run.width then
      FifthColumn.next (planarRule high) (run.atFive (planarRule high) (x-1))
        (run.atFive (planarRule high) x) (run.atFive (planarRule high) (x+1))
      else FifthColumn.seed false := by
  unfold sixthColumn readFifthColumn
  let pos := x-run.start
  have inside : (0 ≤ x-run.start ∧ x-run.start < (run.width : Int)) ↔
      run.start ≤ x ∧ x < run.start+run.width := by omega
  split
  · rename_i fits
    let i : Fin run.width := ⟨pos.toNat,(Int.toNat_lt fits.1).mpr fits.2⟩
    have loc : run.start+(i.val : Int) = x := by dsimp [i,pos]; omega
    rw [if_pos (inside.mp fits)]
    change (run.atSix (planarRule high)).get i = _
    rw [run.atSix_get,loc]
  · rename_i outside
    rw [if_neg (fun h => outside (inside.mpr h))]
    rfl

/-- A single read at age six takes three bounded cones from age five. -/
def FifthRunProgram.readSix (run : FifthRunProgram) (high : Bool) (i : Fin run.width) : Bool :=
  let x := run.start+i.val
  let rule := planarRule high
  (FifthColumn.next rule (run.atFive rule (x-1)) (run.atFive rule x) (run.atFive rule (x+1))).fifth

theorem FifthRunProgram.readSix_exact (run : FifthRunProgram) (high : Bool) (i : Fin run.width) :
    run.readSix high i = run.read high 6 i := by
  have fits := i.isLt
  have active : ¬ fifthRunExpiry run.width ≤ 6 := by dsimp [fifthRunExpiry]; omega
  simp only [FifthRunProgram.read,if_neg active,show ¬ (6 : Nat) < 6 by decide,if_false,Nat.sub_self,
    afterExchange,iterate,← run.atSix_get,readSix]
  rfl

/-- At the first step of exchange each pulse affects only the adjacent endpoint. -/
theorem FifthRunProgram.readSix_congr (a : Int) (width : Nat) (left right left' right' high : Bool) (i : Fin width)
    (atStart : i.val = 0 → left = left') (atEnd : i.val+1 = width → right = right') :
    (FifthRunProgram.mk a width left right).readSix high i = (FifthRunProgram.mk a width left' right').readSix high i := by
  have fits := i.isLt
  let x := a+(i.val : Int)
  have localAt (z : Int) (low : x-1 ≤ z) (hi : z ≤ x+1) :
      (FifthRunProgram.mk a width left right).atFive (planarRule high) z =
        (FifthRunProgram.mk a width left' right').atFive (planarRule high) z := by
    change (if z = a-1 then _ else if z = a+width then _ else _) =
      (if z = a-1 then _ else if z = a+width then _ else _)
    by_cases first : z = a-1
    · have zero : i.val = 0 := by dsimp [x] at *; omega
      simp [first,atStart zero]
    · by_cases last : z = a+width
      · have endIndex : i.val+1 = width := by dsimp [x] at *; omega
        simp only [if_neg first,if_pos last,atEnd endIndex]
      · simp only [if_neg first,if_neg last,FifthRunProgram.finish]
  dsimp only [FifthRunProgram.readSix,FifthRunProgram.start]
  rw [localAt (x-1) (by omega) (by omega),localAt x (by omega) (by omega),localAt (x+1) (by omega) (by omega)]

private def seventhColumn (run : FifthRunProgram) (high : Bool) (x : Int) : FifthColumn :=
  FifthColumn.next (planarRule high) (sixthColumn run high (x-1))
    (sixthColumn run high x) (sixthColumn run high (x+1))

private theorem seventhColumn_get (run : FifthRunProgram) (high : Bool) (i : Fin run.width) :
    (run.afterExchange high 1).get i = seventhColumn run high (run.start+i.val) := by
  have l : run.start+(i.val : Int)-1-run.start = (i.val : Int)-1 := by omega
  have m : run.start+(i.val : Int)-run.start = (i.val : Int) := by omega
  have r : run.start+(i.val : Int)+1-run.start = (i.val : Int)+1 := by omega
  change (stepFifthPiece (planarRule high) (run.afterExchange high 0))[i.val] = _
  simp only [seventhColumn,sixthColumn,l,m,r,stepFifthPiece,Vector.getElem_ofFn]
  have fits := i.isLt
  simp only [readFifthColumn,show 0 ≤ (i.val : Int) ∧ (i.val : Int) < run.width by omega,
    true_and,dif_pos,Int.toNat_ofNat]

private theorem seventhColumn_congr (high : Bool) (first second : FifthRunProgram) (x y : Int)
    (inside : ∀ d : Int, -1 ≤ d → d ≤ 1 →
      ((first.start ≤ x+d ∧ x+d < first.start+first.width) ↔
        (second.start ≤ y+d ∧ y+d < second.start+second.width)))
    (agree : ∀ d : Int, -2 ≤ d → d ≤ 2 →
      first.atFive (planarRule high) (x+d) = second.atFive (planarRule high) (y+d)) :
    seventhColumn first high x = seventhColumn second high y := by
  have sameSix (d : Int) (lo : -1 ≤ d) (hi : d ≤ 1) :
      sixthColumn first high (x+d) = sixthColumn second high (y+d) := by
    rw [sixthColumn_exact,sixthColumn_exact]
    by_cases present : first.start ≤ x+d ∧ x+d < first.start+first.width
    · rw [if_pos present,if_pos ((inside d lo hi).mp present)]
      rw [show x+d-1 = x+(d-1) by omega, show y+d-1 = y+(d-1) by omega,
        show x+d+1 = x+(d+1) by omega, show y+d+1 = y+(d+1) by omega,
        agree (d-1) (by omega) (by omega),agree d (by omega) (by omega),
        agree (d+1) (by omega) (by omega)]
    · rw [if_neg present,if_neg (fun h => present ((inside d lo hi).mpr h))]
  have center := sameSix 0 (by omega) (by omega)
  simp only [Int.add_zero] at center
  simp only [seventhColumn,Int.sub_eq_add_neg,sameSix (-1) (by omega) (by omega),center,
    sameSix 1 (by omega) (by omega)]

private theorem atFive_prefix_of_width (u v : FifthRunProgram) (rule : Rule) (port : u.leftPulse = v.leftPulse)
    (d : Int) (uWide : d+5 < (u.width : Int)) (vWide : d+5 < (v.width : Int)) :
    u.atFive rule (u.start+d) = v.atFive rule (v.start+d) := by
  by_cases guard : d = -1
  · subst d
    simp [FifthRunProgram.atFive,show ∀ a : Int, a+(-1) = a-1 by intro a; omega,port]
  · have left₁ : u.start+d ≠ u.start-1 := by omega
    have left₂ : v.start+d ≠ v.start-1 := by omega
    have right₁ : u.start+d ≠ u.start+u.width := by omega
    have right₂ : v.start+d ≠ v.start+v.width := by omega
    simp only [FifthRunProgram.atFive,if_neg left₁,if_neg left₂,if_neg right₁,if_neg right₂]
    apply fifthCone_congr
    intro j l r
    have fits₁ : u.start+d+j ≤ u.finish := by unfold FifthRunProgram.finish; omega
    have fits₂ : v.start+d+j ≤ v.finish := by unfold FifthRunProgram.finish; omega
    have below : u.start ≤ u.start+d+j ↔ v.start ≤ v.start+d+j := by omega
    simp [liveInterval,fits₁,fits₂,below]

private theorem atFive_prefix (u v : FifthRunProgram) (rule : Rule) (uWide : 9 ≤ u.width)
    (vWide : 9 ≤ v.width) (port : u.leftPulse = v.leftPulse) (d : Int) (_lo : -2 ≤ d) (hi : d ≤ 3) :
    u.atFive rule (u.start+d) = v.atFive rule (v.start+d) :=
  atFive_prefix_of_width u v rule port d (by omega) (by omega)

private theorem atFive_suffix (u v : FifthRunProgram) (rule : Rule) (uWide : 9 ≤ u.width)
    (vWide : 9 ≤ v.width) (port : u.rightPulse = v.rightPulse) (d : Int) (lo : -3 ≤ d) (hi : d ≤ 2) :
    u.atFive rule (u.finish+d) = v.atFive rule (v.finish+d) := by
  have end₁ : u.finish = u.start+(u.width : Int)-1 := rfl
  have end₂ : v.finish = v.start+(v.width : Int)-1 := rfl
  have left₁ : u.finish+d ≠ u.start-1 := by omega
  have left₂ : v.finish+d ≠ v.start-1 := by omega
  by_cases guard : d = 1
  · subst d
    have right₁ : u.finish+1 = u.start+u.width := by omega
    have right₂ : v.finish+1 = v.start+v.width := by omega
    simp [FifthRunProgram.atFive,left₁,left₂,right₁,right₂,port,show ∀ (a : Int) (w : Nat), a+w ≠ a-1 by
      intro a w; omega]
  · have right₁ : u.finish+d ≠ u.start+u.width := by omega
    have right₂ : v.finish+d ≠ v.start+v.width := by omega
    simp only [FifthRunProgram.atFive,if_neg left₁,if_neg left₂,if_neg right₁,if_neg right₂]
    apply fifthCone_congr
    intro j l r
    have fits₁ : u.start ≤ u.finish+d+j := by omega
    have fits₂ : v.start ≤ v.finish+d+j := by omega
    have below : u.finish+d+j ≤ u.finish ↔ v.finish+d+j ≤ v.finish := by omega
    simp [liveInterval,fits₁,fits₂,below]

private theorem afterExchange_no_translation (run : FifthRunProgram) (high : Bool) (n : Nat) :
    run.afterExchange high n = (FifthRunProgram.mk 0 run.width run.leftPulse run.rightPulse).afterExchange high n := by
  cases run
  rfl

private def firstSixBit (width : Nat) (pulse : Bool) : Bool :=
  if width < 5 then false else if width < 7 then pulse else !pulse

set_option maxRecDepth 4096 in
private theorem firstSix_small (width : Fin 9) (high left right : Bool) (positive : 0 < width.val) :
    (((FifthRunProgram.mk 0 width.val left right).atSix (planarRule high)).get ⟨0,positive⟩).fifth =
      firstSixBit width.val left := by
  have values : width.val = 1 ∨ width.val = 2 ∨ width.val = 3 ∨ width.val = 4 ∨ width.val = 5 ∨
      width.val = 6 ∨ width.val = 7 ∨ width.val = 8 := by have h := width.isLt; omega
  let check (w : Nat) :=
    ((((FifthRunProgram.mk 0 w left right).atSix (planarRule high))[0]?).getD (FifthColumn.seed false)).fifth =
      firstSixBit w left
  suffices check width.val by
    simpa [check,Vector.getElem?_eq_getElem positive] using this
  rcases values with h | h | h | h | h | h | h | h <;> simp only [h] <;> dsimp only [check] <;>
    cases high <;> cases left <;> cases right <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem firstSix_nine (high left : Bool) :
    (((FifthRunProgram.mk 0 9 left false).atSix (planarRule high)).get ⟨0,by decide +revert⟩).fifth = !left := by
  cases high <;> cases left <;> decide +kernel

/-- A pulse turns the first cell on at widths five and six, and turns it off at larger widths. -/
theorem FifthRunProgram.readSix_first (run : FifthRunProgram) (high : Bool) (positive : 0 < run.width) :
    run.readSix high ⟨0,positive⟩ =
      if run.width < 5 then false else if run.width < 7 then run.leftPulse else !run.leftPulse := by
  let rule := planarRule high
  change run.readSix high ⟨0,positive⟩ = firstSixBit run.width run.leftPulse
  by_cases wide : 9 ≤ run.width
  · let short : FifthRunProgram := ⟨0,9,run.leftPulse,false⟩
    have same (d : Int) (lo : -1 ≤ d) (hi : d ≤ 1) : run.atFive rule (run.start+d) = short.atFive rule d := by
      have enough : 9 ≤ short.width := by change 9 ≤ 9; decide
      simpa only [short,Int.zero_add] using atFive_prefix run short rule wide enough rfl d (by omega) (by omega)
    have prior : run.readSix high ⟨0,positive⟩ = short.readSix high ⟨0,by change 0 < 9; decide⟩ := by
      unfold FifthRunProgram.readSix
      change (FifthColumn.next rule (run.atFive rule (run.start+0-1)) (run.atFive rule (run.start+0))
        (run.atFive rule (run.start+0+1))).fifth = _
      rw [show run.start+0-1 = run.start+(-1) by omega,show run.start+0+1 = run.start+1 by omega,
        same (-1) (by decide) (by decide),same 0 (by decide) (by decide),same 1 (by decide) (by decide)]
      rfl
    rw [prior]
    simp only [firstSixBit,if_neg (show ¬run.width < 5 by omega),if_neg (show ¬run.width < 7 by omega)]
    have result := firstSix_nine high run.leftPulse
    change ((short.atSix rule).get ⟨0,by change 0 < 9; decide⟩).fifth = _ at result
    rw [short.atSix_get] at result
    exact result
  · have same := afterExchange_no_translation run high 0
    have values := congrArg (fun columns : Vector FifthColumn run.width => (columns.get ⟨0,positive⟩).fifth) same
    change ((run.atSix rule).get ⟨0,positive⟩).fifth = _ at values
    rw [run.atSix_get] at values
    change run.readSix high ⟨0,positive⟩ = _ at values
    rw [values]
    exact firstSix_small ⟨run.width,by omega⟩ high run.leftPulse run.rightPulse positive

/-- The second cell at age seven distinguishes exactly widths five and seven. -/
def secondSevenBit (width : Nat) (pulse : Bool) : Bool :=
  if width = 5 then pulse else if width = 7 then !pulse else false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem seventhPrefix_bounded (high left right : Bool) :
    ∀ (w : Fin 10) (i : Fin 2),
      ((((FifthRunProgram.mk 0 w.val left right).afterExchange high 1)[i.val]?).getD
        (FifthColumn.seed false)).fifth = (i.val == 1 && secondSevenBit w.val left) := by
  cases high <;> cases left <;> cases right <;> decide +kernel

private theorem seventhPrefix_wide (run : FifthRunProgram) (high : Bool) (wide : 9 ≤ run.width)
    (i : Fin run.width) (near : i.val < 2) :
    (seventhColumn run high (run.start+i.val)).fifth = false := by
  let sample : FifthRunProgram := ⟨0,9,run.leftPulse,false⟩
  let j : Fin sample.width := ⟨i.val,by change i.val < 9; omega⟩
  have atSample := seventhPrefix_bounded high run.leftPulse false ⟨9,by decide⟩ ⟨i.val,near⟩
  change ((((sample.afterExchange high 1)[i.val]?).getD (FifthColumn.seed false))).fifth =
    (i.val == 1 && secondSevenBit 9 run.leftPulse) at atSample
  rw [Vector.getElem?_eq_getElem j.isLt] at atSample
  change ((sample.afterExchange high 1).get j).fifth = _ at atSample
  rw [seventhColumn_get] at atSample
  have sampleBit : (seventhColumn sample high i.val).fifth = false := by
    simpa [sample,j,secondSevenBit] using atSample
  have same : seventhColumn run high (run.start+i.val) = seventhColumn sample high i.val := by
    apply seventhColumn_congr
    · intro d lo hi
      dsimp [sample]
      omega
    · intro d lo hi
      have fits : 9 ≤ sample.width := by change 9 ≤ 9; decide
      have same := atFive_prefix run sample (planarRule high) wide fits rfl ((i.val : Int)+d) (by omega) (by omega)
      simpa only [sample,Int.add_assoc,Int.zero_add] using same
  rw [same,sampleBit]

/-- At age seven the first cell is dark. The second uses only the closer pulse,
with opposite signs in runs of widths five and seven. -/
theorem FifthRunProgram.readSeven_prefix (run : FifthRunProgram) (high : Bool) (i : Fin run.width)
    (near : i.val < 2) : run.read high 7 i = (i.val == 1 && secondSevenBit run.width run.leftPulse) := by
  have pos := i.isLt
  by_cases active : fifthRunExpiry run.width ≤ 7
  · have tiny : run.width < 5 := by simp only [fifthRunExpiry,Nat.max_def] at active; split at active <;> omega
    simp [FifthRunProgram.read,active,secondSevenBit,show run.width ≠ 5 by omega,show run.width ≠ 7 by omega]
  · simp only [FifthRunProgram.read,if_neg active,show ¬ (7 : Nat) < 6 by decide,if_false]
    change ((run.afterExchange high 1).get i).fifth = _
    by_cases wide : 9 ≤ run.width
    · rw [seventhColumn_get,seventhPrefix_wide run high wide i near]
      simp [secondSevenBit,show run.width ≠ 5 by omega,show run.width ≠ 7 by omega]
    · rw [afterExchange_no_translation]
      have bit := seventhPrefix_bounded high run.leftPulse run.rightPulse ⟨run.width,by omega⟩ ⟨i.val,near⟩
      change ((((FifthRunProgram.mk 0 run.width run.leftPulse run.rightPulse).afterExchange high 1)[i.val]?).getD
        (FifthColumn.seed false)).fifth = _ at bit
      simpa only [Vector.getElem?_eq_getElem pos] using bit

private def seventhAt (run : FifthRunProgram) (high : Bool) (x : Int) : FifthColumn :=
  if run.start ≤ x ∧ x < run.start+run.width then seventhColumn run high x else FifthColumn.seed false

private theorem seventhAt_exact (run : FifthRunProgram) (high : Bool) (x : Int) :
    readFifthColumn (run.afterExchange high 1) (x-run.start) = seventhAt run high x := by
  unfold readFifthColumn seventhAt
  split
  · rename_i fits
    let i : Fin run.width := ⟨(x-run.start).toNat,(Int.toNat_lt fits.1).mpr fits.2⟩
    have loc : run.start+(i.val : Int) = x := by dsimp [i]; omega
    rw [if_pos (by omega)]
    change (run.afterExchange high 1).get i = _
    rw [seventhColumn_get,loc]
  · rename_i outside
    rw [if_neg (fun h => outside (by omega))]
    rfl

private def eighthColumn (run : FifthRunProgram) (high : Bool) (x : Int) : FifthColumn :=
  FifthColumn.next (planarRule high) (seventhAt run high (x-1)) (seventhAt run high x) (seventhAt run high (x+1))

private theorem eighthColumn_get (run : FifthRunProgram) (high : Bool) (i : Fin run.width) :
    (run.afterExchange high 2).get i = eighthColumn run high (run.start+i.val) := by
  let x := run.start+(i.val : Int)
  have l : x-1-run.start = (i.val : Int)-1 := by dsimp [x]; omega
  have m : x-run.start = (i.val : Int) := by dsimp [x]; omega
  have r : x+1-run.start = (i.val : Int)+1 := by dsimp [x]; omega
  change (stepFifthPiece (planarRule high) (run.afterExchange high 1))[i.val] = eighthColumn run high x
  simp only [stepFifthPiece,Vector.getElem_ofFn,eighthColumn,← seventhAt_exact,l,m,r]
  have pos := i.isLt
  simp only [readFifthColumn,show 0 ≤ (i.val : Int) ∧ (i.val : Int) < run.width by omega,
    true_and,dif_pos,Int.toNat_ofNat]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem eighthPrefix_bounded (high left right : Bool) :
    ∀ (w : Fin 12) (i : Fin 3),
      ((((FifthRunProgram.mk 0 w.val left right).afterExchange high 2)[i.val]?).getD
        (FifthColumn.seed false)).fifth =
          (if i.val = 1 then secondSevenBit w.val left else i.val == 2 && w.val == 5 && (left || right)) := by
  cases high <;> cases left <;> cases right <;> decide +kernel

private theorem eighthPrefix_wide (run : FifthRunProgram) (high : Bool) (wide : 11 ≤ run.width)
    (i : Fin run.width) (near : i.val < 3) :
    (eighthColumn run high (run.start+i.val)).fifth = false := by
  let sample : FifthRunProgram := ⟨0,11,run.leftPulse,false⟩
  let j : Fin sample.width := ⟨i.val,by change i.val < 11; omega⟩
  have atSample := eighthPrefix_bounded high run.leftPulse false ⟨11,by decide⟩ ⟨i.val,near⟩
  change ((((sample.afterExchange high 2)[i.val]?).getD (FifthColumn.seed false))).fifth =
    (if i.val = 1 then secondSevenBit 11 run.leftPulse else
      i.val == 2 && (11 : Nat) == 5 && (run.leftPulse || false)) at atSample
  rw [Vector.getElem?_eq_getElem j.isLt] at atSample
  change ((sample.afterExchange high 2).get j).fifth = _ at atSample
  rw [eighthColumn_get] at atSample
  have sampleBit : (eighthColumn sample high i.val).fifth = false := by
    simpa [sample,j,secondSevenBit] using atSample
  have localColumn (d : Int) (lo : -1 ≤ d) (hi : d ≤ 1) :
      seventhAt run high (run.start+(i.val : Int)+d) = seventhAt sample high ((i.val : Int)+d) := by
    have fits : (run.start ≤ run.start+(i.val : Int)+d ∧ run.start+(i.val : Int)+d < run.start+run.width) ↔
        sample.start ≤ (i.val : Int)+d ∧ (i.val : Int)+d < sample.start+sample.width := by dsimp [sample]; omega
    unfold seventhAt
    split
    · rename_i inside
      rw [if_pos (fits.mp inside)]
      apply seventhColumn_congr
      · intro e lower upper
        dsimp [sample]
        omega
      · intro e lower upper
        have agrees := atFive_prefix_of_width run sample (planarRule high) rfl
          ((i.val : Int)+d+e) (by omega) (by dsimp [sample]; omega)
        simpa only [sample,Int.add_assoc,Int.zero_add] using agrees
    · rename_i outside
      rw [if_neg (outside ∘ fits.mpr)]
  have first := localColumn (-1) (by omega) (by omega)
  have middle := localColumn 0 (by omega) (by omega)
  have last := localColumn 1 (by omega) (by omega)
  simp only [Int.add_zero] at middle
  change (eighthColumn run high (run.start+i.val)).fifth = _
  rw [eighthColumn,Int.sub_eq_add_neg,first,middle,last]
  exact sampleBit

/-- At age eight the second cell keeps its age-seven bit, and the third
can be live only at width five. -/
theorem FifthRunProgram.readEight_prefix (run : FifthRunProgram) (high : Bool) (i : Fin run.width)
    (near : i.val < 3) :
    run.read high 8 i = (if i.val = 1 then secondSevenBit run.width run.leftPulse else
      i.val == 2 && run.width == 5 && (run.leftPulse || run.rightPulse)) := by
  have pos := i.isLt
  by_cases expired : fifthRunExpiry run.width ≤ 8
  · have tiny : run.width < 5 := by simp only [fifthRunExpiry,Nat.max_def] at expired; split at expired <;> omega
    simp [FifthRunProgram.read,expired,secondSevenBit,show run.width ≠ 5 by omega,show run.width ≠ 7 by omega]
  · simp only [FifthRunProgram.read,if_neg expired,show ¬ (8 : Nat) < 6 by decide,if_false]
    change ((run.afterExchange high 2).get i).fifth = _
    by_cases wide : 11 ≤ run.width
    · rw [eighthColumn_get,eighthPrefix_wide run high wide i near]
      simp [secondSevenBit,show run.width ≠ 5 by omega,show run.width ≠ 7 by omega]
    · rw [afterExchange_no_translation]
      have bit := eighthPrefix_bounded high run.leftPulse run.rightPulse ⟨run.width,by omega⟩ ⟨i.val,near⟩
      change ((((FifthRunProgram.mk 0 run.width run.leftPulse run.rightPulse).afterExchange high 2)[i.val]?).getD
        (FifthColumn.seed false)).fifth = _ at bit
      simpa only [Vector.getElem?_eq_getElem pos] using bit

theorem FifthRunProgram.readEight_width_five_center (run : FifthRunProgram) (high : Bool)
    (width : run.width = 5) (i : Fin run.width) (center : i.val = 2) :
    run.read high 8 i = (run.leftPulse || run.rightPulse) := by
  rw [run.readEight_prefix high i (by omega),center,width]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem bounded_forget (high left right : Bool) : ∀ w : Fin 10,
    (FifthRunProgram.mk 0 w.val left right).afterExchange high (fifthPortsSettled w.val-6) =
      (FifthRunProgram.mk 0 w.val false false).afterExchange high (fifthPortsSettled w.val-6) := by
  cases high <;> cases left <;> cases right <;> decide +kernel

private theorem run_at_seven_wide (run : FifthRunProgram) (high : Bool) (wide : 9 ≤ run.width) :
    run.afterExchange high 1 = run.withoutPulses.afterExchange high 1 := by
  let zero := run.withoutPulses
  let sample := FifthRunProgram.mk 0 9 run.leftPulse run.rightPulse
  let sampleZero := FifthRunProgram.mk 0 9 false false
  have sameSample : sample.afterExchange high 1 = sampleZero.afterExchange high 1 :=
    bounded_forget high run.leftPulse run.rightPulse ⟨9,by decide⟩
  have zeroStart : zero.start = run.start := rfl
  have zeroWidth : zero.width = run.width := rfl
  have zeroEnd : zero.finish = run.finish := rfl
  apply Vector.ext
  intro j fits
  let i : Fin run.width := ⟨j,fits⟩
  let q : Fin zero.width := ⟨j,fits⟩
  let x := run.start+(j : Int)
  change (run.afterExchange high 1).get i = (zero.afterExchange high 1).get q
  rw [seventhColumn_get run high i,seventhColumn_get zero high q]
  change seventhColumn run high x = seventhColumn zero high x
  by_cases first : j ≤ 1
  · let key : Fin 9 := ⟨j,by omega⟩
    have read := congrArg (fun (vec : Vector FifthColumn 9) => vec.get key) sameSample
    change (sample.afterExchange high 1).get key = (sampleZero.afterExchange high 1).get key at read
    rw [seventhColumn_get sample high key,seventhColumn_get sampleZero high key] at read
    have normalized : seventhColumn sample high j = seventhColumn sampleZero high j := by
      simpa only [sample,sampleZero,key,Int.zero_add] using read
    have move (actual reference : FifthRunProgram) (width : 9 ≤ actual.width) (origin : actual.start+(j : Int) = x)
        (localStart : reference.start = 0) (localWidth : reference.width = 9)
        (same : actual.leftPulse = reference.leftPulse) : seventhColumn actual high x = seventhColumn reference high j := by
      apply seventhColumn_congr
      · intro d lo hi
        rw [← origin,localStart,localWidth]
        omega
      · intro d lo hi
        have aLoc : x+d = actual.start+((j : Int)+d) := by omega
        have vLoc : (j : Int)+d = reference.start+((j : Int)+d) := by omega
        calc
          _ = actual.atFive (planarRule high) (actual.start+((j : Int)+d)) := congrArg _ aLoc
          _ = reference.atFive (planarRule high) (reference.start+((j : Int)+d)) :=
            atFive_prefix actual reference _ width (by omega) same ((j : Int)+d) (by omega) (by omega)
          _ = _ := congrArg _ vLoc.symm
    exact (move run sample wide rfl rfl rfl rfl).trans
      (normalized.trans (move zero sampleZero (by simpa only [zeroWidth] using wide) rfl rfl rfl rfl).symm)
  · by_cases last : run.width ≤ j+2
    · let d := (j : Int)-((run.width : Int)-1)
      have near : -1 ≤ d ∧ d ≤ 0 := by dsimp [d]; omega
      let key : Fin 9 := ⟨(8+d).toNat,by omega⟩
      have place : (key.val : Int) = 8+d := by dsimp [key]; omega
      have read := congrArg (fun (vec : Vector FifthColumn 9) => vec.get key) sameSample
      change (sample.afterExchange high 1).get key = (sampleZero.afterExchange high 1).get key at read
      rw [seventhColumn_get sample high key,seventhColumn_get sampleZero high key] at read
      have normalized : seventhColumn sample high (8+d) = seventhColumn sampleZero high (8+d) := by
        have starts₁ : sample.start = 0 := rfl
        have starts₂ : sampleZero.start = 0 := rfl
        simpa only [starts₁,starts₂,Int.zero_add,place] using read
      have move (actual reference : FifthRunProgram) (width : 9 ≤ actual.width) (origin : actual.finish+d = x)
          (localEnd : reference.finish = 8) (localWidth : reference.width = 9)
          (same : actual.rightPulse = reference.rightPulse) : seventhColumn actual high x = seventhColumn reference high (8+d) := by
        have aEnd : actual.finish = actual.start+(actual.width : Int)-1 := rfl
        have bEnd : reference.finish = reference.start+(reference.width : Int)-1 := rfl
        apply seventhColumn_congr
        · intro j lo hi
          rw [← origin,← localEnd]
          omega
        · intro j lo hi
          have aLoc : x+j = actual.finish+(d+j) := by omega
          have vLoc : 8+d+j = reference.finish+(d+j) := by omega
          rw [aLoc,vLoc]
          exact atFive_suffix actual reference _ width (by omega) same (d+j) (by omega) (by omega)
      have origin : run.finish+d = x := by dsimp [FifthRunProgram.finish,d,x]; omega
      exact (move run sample wide origin rfl rfl rfl).trans
        (normalized.trans (move zero sampleZero (by simpa only [zeroWidth] using wide)
          (by simpa only [zeroEnd] using origin) rfl rfl rfl).symm)
    · apply seventhColumn_congr
      · intro d _ _
        rw [zeroStart,zeroWidth]
      · intro d lo hi
        have left : x+d ≠ run.start-1 := by dsimp [x]; omega
        have right : x+d ≠ run.start+run.width := by dsimp [x]; omega
        simp only [FifthRunProgram.atFive,zeroStart,zeroWidth,zeroEnd,if_neg left,if_neg right]

/-- Once the finite prefix has synchronized, subsequent runs do not
depend on either incoming pulse. The bound covers arbitrary width. -/
theorem FifthRunProgram.afterExchange_forget (run : FifthRunProgram) (high : Bool)
    (delta : Nat) (late : fifthPortsSettled run.width ≤ delta+6) :
    run.afterExchange high delta = run.withoutPulses.afterExchange high delta := by
  let bound := fifthPortsSettled run.width-6
  have same : run.afterExchange high bound = run.withoutPulses.afterExchange high bound := by
    by_cases small : run.width < 9
    · rw [afterExchange_no_translation run,afterExchange_no_translation run.withoutPulses]
      exact bounded_forget high run.leftPulse run.rightPulse ⟨run.width,by omega⟩
    · have one : bound = 1 := by
        simp [bound,fifthPortsSettled,show run.width ≠ 5 by omega,show run.width ≠ 7 by omega,
          show ¬ run.width < 5 by omega]
      rw [one]
      exact run_at_seven_wide run high (by omega)
  have age : delta = bound+(delta-bound) := by dsimp [bound]; omega
  unfold afterExchange at same ⊢
  rw [age,iterate_split,iterate_split,same]

theorem FifthRunProgram.read_forget (run : FifthRunProgram) (high : Bool) (t : Nat)
    (i : Fin run.width) (late : fifthPortsSettled run.width ≤ t) :
    run.read high t i = run.withoutPulses.read high t i := by
  have widthEq : run.withoutPulses.width = run.width := rfl
  have past : ¬ t < 6 := by have six := settled_ge_six run.width; omega
  unfold read
  simp only [widthEq,past,if_false]
  by_cases extinct : fifthRunExpiry run.width ≤ t
  · simp only [if_pos extinct]
  · simp only [if_neg extinct]
    have same := run.afterExchange_forget high (t-6) (by omega)
    exact congrArg (fun data : Vector FifthColumn run.width => (data.get i).fifth) same

/-- Before the exchange or after synchronization, a run's readout can
be evaluated without inspecting either port input. -/
def FifthRunProgram.compileForTime (row : Int → Bool) (a : Int) (width t : Nat) : FifthRunProgram :=
  let inputs := if t < 6 ∨ fifthPortsSettled width ≤ t then (false,false)
    else (fifthPulse row (a-1),fifthPulse row (a+width))
  ⟨a,width,inputs.1,inputs.2⟩

theorem FifthRunProgram.compileForTime_read (row : Int → Bool) (high : Bool) (a : Int) (width t : Nat)
    (i : Fin width) :
    (FifthRunProgram.compileForTime row a width t).read high t i =
      (FifthRunProgram.ofSeed row a width).read high t i := by
  let eval := fun p : Bool × Bool => (FifthRunProgram.mk a width p.1 p.2).read high t i
  let original := (fifthPulse row (a-1),fifthPulse row (a+width))
  change eval (if t < 6 ∨ fifthPortsSettled width ≤ t then (false,false) else original) = eval original
  by_cases early : t < 6
  · rw [if_pos (Or.inl early)]
    simp only [eval,original,FifthRunProgram.read,FifthRunProgram.finish,if_pos early]
  · by_cases done : fifthPortsSettled width ≤ t
    · have same := (FifthRunProgram.ofSeed row a width).read_forget high t i done
      rw [if_pos (Or.inr done)]
      exact same.symm
    · rw [if_neg (fun h => h.elim early done)]

/-- Both exceptions to early erasure are sharp, with a differing
central fifth-line cell at their respective last ages. -/
theorem fifthPorts_exception_witnesses (high : Bool) :
    (((FifthRunProgram.mk 0 5 true true).afterExchange high 3).get ⟨2,by decide⟩).fifth = true ∧
    (((FifthRunProgram.mk 0 5 false false).afterExchange high 3).get ⟨2,by decide⟩).fifth = false ∧
    (((FifthRunProgram.mk 0 7 true true).afterExchange high 5).get ⟨3,by decide⟩).fifth = false ∧
    (((FifthRunProgram.mk 0 7 false false).afterExchange high 5).get ⟨3,by decide⟩).fifth = true := by
  cases high <;> decide +kernel

private def firstAtSix (run : FifthRunProgram) (high : Bool) : Bool :=
  (readFifthColumn (run.afterExchange high 0) 0).fifth

set_option maxRecDepth 4096 in
private theorem bounded_firstAtSix (high : Bool) :
    ∀ k : Fin 5, firstAtSix ⟨0,k.val+5,true,false⟩ high ≠
      firstAtSix ⟨0,k.val+5,false,false⟩ high := by
  cases high <;> decide +kernel

/-- At age six the first cell can still distinguish port values in
every run of width at least five. -/
theorem fifthPorts_age_six_witness (high : Bool) (a : Int) (width : Nat) (wide : 5 ≤ width) :
    let run : FifthRunProgram := ⟨a,width,true,false⟩
    (readFifthColumn (run.afterExchange high 0) 0).fifth ≠
      (readFifthColumn (run.withoutPulses.afterExchange high 0) 0).fifth := by
  let run : FifthRunProgram := ⟨a,width,true,false⟩
  change firstAtSix run high ≠ firstAtSix run.withoutPulses high
  by_cases small : width < 9
  · let k : Fin 5 := ⟨width-5,by omega⟩
    have count : k.val+5 = width := by dsimp [k]; omega
    unfold firstAtSix
    rw [afterExchange_no_translation run,afterExchange_no_translation run.withoutPulses]
    simpa only [count] using bounded_firstAtSix high k
  · have move (l : Bool) : firstAtSix ⟨a,width,l,false⟩ high = firstAtSix ⟨0,9,l,false⟩ high := by
      let actual : FifthRunProgram := ⟨a,width,l,false⟩
      let reference : FifthRunProgram := ⟨0,9,l,false⟩
      have atActual : sixthColumn actual high a =
          FifthColumn.next (planarRule high) (actual.atFive (planarRule high) (a-1))
            (actual.atFive (planarRule high) a) (actual.atFive (planarRule high) (a+1)) := by
        rw [sixthColumn_exact,if_pos]
        change a ≤ a ∧ a < a+width
        omega
      have atRef : sixthColumn reference high 0 =
          FifthColumn.next (planarRule high) (reference.atFive (planarRule high) (-1))
            (reference.atFive (planarRule high) 0) (reference.atFive (planarRule high) 1) := by
        have room : reference.start ≤ 0 ∧ (0 : Int) < reference.start+reference.width := by
          change 0 ≤ (0 : Int) ∧ 0 < (0 : Int)+9
          decide
        rw [sixthColumn_exact,if_pos room]
        rfl
      have same (d : Int) (lower : -1 ≤ d) (upper : d ≤ 1) :
          actual.atFive (planarRule high) (a+d) = reference.atFive (planarRule high) d := by
        have read := atFive_prefix actual reference (planarRule high) (by change 9 ≤ width; omega)
          (by change 9 ≤ (9 : Nat); omega) rfl d (by omega) (by omega)
        simpa only [actual,reference,Int.zero_add] using read
      have equal : sixthColumn actual high a = sixthColumn reference high 0 := by
        have lRead := same (-1) (by omega) (by omega)
        have mRead := same 0 (by omega) (by omega)
        have rRead := same 1 (by omega) (by omega)
        rw [show a+(-1) = a-1 by omega] at lRead
        simp only [Int.add_zero] at mRead
        rw [atActual,atRef,lRead,mRead,rRead]
      simpa only [firstAtSix,sixthColumn,actual,reference,Int.sub_self] using congrArg FifthColumn.fifth equal
    change firstAtSix ⟨a,width,true,false⟩ high ≠ firstAtSix ⟨a,width,false,false⟩ high
    rw [move true,move false]
    exact bounded_firstAtSix high ⟨4,by decide⟩

end CVLab.PeriodicColumns
