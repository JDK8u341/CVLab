import CVLab.ExteriorCutPinned
import CVLab.PackedExteriorCut

namespace CVLab.CausalColumnSeam.ExteriorCut

def fiveTime (stage : Fin 5) : Fin 6 := ⟨stage.val+1,by have fit := stage.isLt; omega⟩

def fiveQuery (stage : Fin 5) : QuietProbe.Observation 6 :=
  if stage = 4 then ⟨1,0,false,by decide,by decide⟩ else ⟨0,0,stage.val < 3,by decide,by decide⟩

def fivePinned : PinnedBank 5 4 6 :=
  ⟨⟨fiveTime,fun stage => [fiveQuery stage]⟩,
    fun y => if -5 ≤ y then (61767 : Nat).testBit (y+5).toNat else false,
    fun i => (#v[2,3,3,2,1,3,3,0,1,1] : Vector (Row 2) 10).get i⟩

private theorem five_delay_zero (stage : Fin 5) : (fiveQuery stage).delay = 0 := by
  by_cases last : stage = 4 <;> simp [fiveQuery,last]

private def fiveCheck (high : Bool) (rows : Int → Row 2) (stage : Fin 5) : Bool :=
  pointCheck high (fiveTime stage).val fivePinned.line rows (fiveQuery stage).center (fiveQuery stage).live

private theorem fiveCheck_exact (high : Bool) (rows : Int → Row 2) (stage : Fin 5) :
    fiveCheck high rows stage = true ↔ fivePinned.holds high rows stage := by
  change fiveCheck high rows stage = true ↔ ∀ q ∈ [fiveQuery stage], physical q high (fiveTime stage).val 0 fivePinned.line rows
  simpa only [List.mem_singleton,forall_eq,Int.zero_add,fiveCheck] using
    pointCheck_exact (fiveQuery stage) (five_delay_zero stage) high (fiveTime stage).val 0 fivePinned.line rows

private def fivePrefixRows (a b c d e : Row 2) (i : Fin 6) : Row 2 :=
  (#v[0,a,b,c,d,e] : Vector (Row 2) 6).get i

private def fillFive (a b c d e : Row 2) : Int → Row 2 := fivePinned.fill (fivePrefixRows a b c d e)

private theorem fillFive_same (rows : Int → Row 2) (pinned : fivePinned.pinned rows) :
    ∀ j : Int, -4 ≤ j → j ≤ 6 →
      fillFive (rows (-4)) (rows (-3)) (rows (-2)) (rows (-1)) (rows 0) j = rows j := by
  intro j lo hi
  apply fivePinned.fill_agrees _ rows pinned j (by omega)
  intro i place
  have fits := i.isLt
  have kind : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases kind with atOne|atTwo|atThree|atFour|atFive
  · rw [show i = 1 from Fin.ext atOne] at place ⊢
    rw [show j = -4 by omega]
    rfl
  · rw [show i = 2 from Fin.ext atTwo] at place ⊢
    rw [show j = -3 by omega]
    rfl
  · rw [show i = 3 from Fin.ext atThree] at place ⊢
    rw [show j = -2 by omega]
    rfl
  · rw [show i = 4 from Fin.ext atFour] at place ⊢
    rw [show j = -1 by omega]
    rfl
  · rw [show i = 5 from Fin.ext atFive] at place ⊢
    rw [show j = 0 by omega]
    rfl

private theorem fiveCheck_congr (high : Bool) (rows other : Int → Row 2) (stage : Fin 5)
    (same : ∀ j : Int, -4 ≤ j → j ≤ 6 → rows j = other j) : fiveCheck high rows stage = fiveCheck high other stage := by
  apply pointCheck_congr
  intro j lo hi
  have phase : (fiveTime stage).val = stage.val+1 := rfl
  have inStages := stage.isLt
  change ((fiveQuery stage).center : Int)-((fiveTime stage).val : Int) ≤ j at lo
  change j ≤ ((fiveQuery stage).center : Int)+((fiveTime stage).val : Int) at hi
  rw [phase] at lo hi
  apply same
  · by_cases last : stage = 4
    · subst stage
      change 1-5 ≤ j at lo
      omega
    · have diff : stage.val ≠ 4 := fun h => last (Fin.ext h)
      have center : (fiveQuery stage).center = 0 := by unfold fiveQuery; rw [if_neg last]
      rw [center] at lo
      omega
  · have center : (fiveQuery stage).center ≤ 1 := by by_cases last : stage = 4 <;> simp [fiveQuery,last]
    omega

private theorem first_rows_irrelevant (high : Bool) (a b c d e : Row 2) (stage : Fin 5) (early : stage.val < 2) :
    fiveCheck high (fillFive a b c d e) stage = fiveCheck high (fillFive 0 0 c d e) stage := by
  apply pointCheck_congr
  intro j lo hi
  apply fivePinned.fill_congr
  intro i place
  have branch : stage ≠ 4 := fun e => by subst stage; omega
  have center : (fiveQuery stage).center = 0 := by unfold fiveQuery; rw [if_neg branch]
  have phase : (fiveTime stage).val = stage.val+1 := rfl
  change ((fiveQuery stage).center : Int)-((fiveTime stage).val : Int) ≤ j at lo
  rw [center,phase] at lo
  have fits := i.isLt
  have kind : i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases kind with atThree|atFour|atFive
  · rw [show i = 3 from Fin.ext atThree]; rfl
  · rw [show i = 4 from Fin.ext atFour]; rfl
  · rw [show i = 5 from Fin.ext atFive]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem after_two : ∀ (high : Bool) (c d e : Row 2),
    fiveCheck high (fillFive 0 0 c d e) 0 = true → fiveCheck high (fillFive 0 0 c d e) 1 = true → d = 0 ∧ e = 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem final_refusal : ∀ (high : Bool) (a b c : Row 2),
    fiveCheck high (fillFive a b c 0 2) 1 = true →
    fiveCheck high (fillFive a b c 0 2) 2 = true →
    fiveCheck high (fillFive a b c 0 2) 3 = true →
    fiveCheck high (fillFive a b c 0 2) 4 = false := by
  decide +kernel

private def witnessPrefix (drop : Fin 5) : Fin 6 → Row 2 :=
  (#v[fivePrefixRows 0 0 0 1 1,fivePrefixRows 0 0 3 0 2,fivePrefixRows 0 3 1 0 2,
    fivePrefixRows 2 3 2 0 2,fivePrefixRows 0 0 0 0 2] : Vector (Fin 6 → Row 2) 5).get drop

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem five_witnesses : ∀ (high : Bool) (drop stage : Fin 5), stage ≠ drop →
    fiveCheck high (fivePinned.fill (witnessPrefix drop)) stage = true := by
  decide +kernel

private theorem five_impossible (high : Bool) :
    ¬ (∃ rows, fivePinned.pinned rows ∧ ∀ stage, fivePinned.holds high rows stage) := by
  rintro ⟨rows,pinned,all⟩
  let a := rows (-4)
  let b := rows (-3)
  let c := rows (-2)
  let d := rows (-1)
  let e := rows 0
  have valid (stage : Fin 5) : fiveCheck high (fillFive a b c d e) stage = true := by
    rw [fiveCheck_congr high _ rows stage (fillFive_same rows pinned)]
    exact (fiveCheck_exact high rows stage).mpr (all stage)
  have before (stage : Fin 5) (early : stage.val < 2) : fiveCheck high (fillFive 0 0 c d e) stage = true := by
    rw [← first_rows_irrelevant high a b c d e stage early]
    exact valid stage
  obtain ⟨takenD,takenE⟩ := after_two high c d e (before 0 (by decide)) (before 1 (by decide))
  have remaining (stage : Fin 5) : fiveCheck high (fillFive a b c 0 2) stage = true := by
    simpa only [takenD,takenE] using valid stage
  have reject := final_refusal high a b c (remaining 1) (remaining 2) (remaining 3)
  rw [remaining 4] at reject
  contradiction

/-- Every four of these five cut requests admit one exterior at a
    fixed ten-row boundary. All five together have no such exterior. -/
theorem five_way_obstruction (high : Bool) :
    (∀ drop : Fin 5, ∃ rows, fivePinned.pinned rows ∧ ∀ stage, stage ≠ drop → fivePinned.holds high rows stage) ∧
    ¬ (∃ rows, fivePinned.pinned rows ∧ ∀ stage, fivePinned.holds high rows stage) := by
  refine ⟨?_,five_impossible high⟩
  intro drop
  let rows := fivePinned.fill (witnessPrefix drop)
  exact ⟨rows,fivePinned.fill_pinned _,fun stage keep =>
    (fiveCheck_exact high rows stage).mp (five_witnesses high drop stage keep)⟩

end CVLab.CausalColumnSeam.ExteriorCut
