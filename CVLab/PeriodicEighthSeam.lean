import CVLab.PeriodicSeventhSeam
import CVLab.PeriodicEighthWitness
import CVLab.Certificates.EighthHighCenter
import CVLab.Certificates.EighthLifeCenter

namespace CVLab.PeriodicColumns

private theorem eighthAfterOne_exact (high : Bool) (row : Int → Bool) (t : Nat) (x : Int) :
    runColumnCone (EighthColumn.next (planarRule high)) t
      (Vector.ofFn fun i => ⟨⟨SixthColumn.eroded (rowErode row (x-t+i.val)),false⟩,false⟩) =
      (eighthReplay (planarRule high) row (t+1)).column x := by
  let rule := planarRule high
  have first : eighthReplay rule row 1 =
      (((((((rowErode row,rowErode row),rowErode row),fun _ => false),fun _ => false),fun _ => false),
        fun _ => false),fun _ => false) := by
    exact Prod.ext ((eighth_prefix rule row 1).trans (seventh_first high row)) (by cases high <;> rfl)
  have step := runColumnCone_exact (eighthTick rule) EighthRows.column (EighthColumn.next rule)
    (eighthTick_column rule) t (eighthReplay rule row 1) x
  rw [first] at step
  change _ = (iterate (eighthTick rule) (t+1) (eighthSeed row)).column x
  rw [show t+1 = 1+t by omega,iterate_split]
  change _ = (iterate (eighthTick rule) t (eighthReplay rule row 1)).column x
  rw [first]
  exact step

private theorem eighth_gap_sample (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (t l r : Nat) (shape : l+3+r = 2*t+1) (place : (l : Int)+1 = t) :
    checkEighthGap high t l r shape (sampleWord (rowErode row) (z-l-1) l)
        (sampleWord (rowErode row) (z+2) r) =
      (eighthReplay (planarRule high) row (t+1)).column z := by
  unfold checkEighthGap erodedGapEighth erodedGapSeventh
  rw [erodedGapColumns_exact row z hole]
  have input : (((Vector.ofFn (fun (i : Fin (l+3+r)) => SixthColumn.eroded
        (rowErode row (z-l-1+i.val)))).map (fun c => SeventhColumn.mk c false)).map
        (fun c => EighthColumn.mk c false)).cast shape =
      Vector.ofFn (fun i : Fin (2*t+1) => EighthColumn.mk
        (SeventhColumn.mk (SixthColumn.eroded (rowErode row (z-t+i.val))) false) false) := by
    apply Vector.ext
    intro i fits
    simp only [Vector.getElem_cast,Vector.getElem_map,Vector.getElem_ofFn]
    rw [show z-(l : Int)-1+i = z-t+i by omega]
  rw [input]
  exact eighthAfterOne_exact high row t z

/-- The earliest uniform clock after which original seed holes stay
dark on the eighth moving line. -/
def eighthHoleSettled (high : Bool) : Nat := if high then 15 else 11

set_option maxHeartbeats 1000000 in
private theorem eighth_at_settled (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false) :
    (eighthReplay (planarRule high) row (eighthHoleSettled high)).2 z = false := by
  cases high
  · let left := z-(9 : Nat)-1
    let right := z+2
    have result := eighth_life_at_eleven_check (sampleWord (rowErode row) left 9)
      (sampleWord (rowErode row) right 9) (eroded_sample_single row left 9 4 (by decide))
      (eroded_sample_single row right 9 2 (by decide)) (eroded_sample_double row left 9 1 (by decide))
      (eroded_sample_double row right 9 4 (by decide))
    rw [eighth_gap_sample false row z hole 10 9 9 rfl (by decide)] at result
    simpa only [EighthRows.column] using result
  · have result := eighth_high_at_fifteen_check (sampleWord (rowErode row) (z-(13 : Nat)-1) 13)
      (sampleWord (rowErode row) (z+2) 13)
      (erodedInput_sample_valid row _) (erodedInput_sample_valid row _)
    rw [eighth_gap_sample true row z hole 14 13 13 rfl (by decide)] at result
    simpa only [EighthRows.column] using result

theorem eighth_hole_erodes (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (age : Nat) (late : seventhNeighborsSettled high ≤ age) :
    (eighthReplay (planarRule high) row (age+1)).2 z =
      rowErode (eighthReplay (planarRule high) row age).2 z := by
  let rule := planarRule high
  let f := (sixthReplay rule row age).2
  let g := (seventhReplay rule row age).2
  let h := (eighthReplay rule row age).2
  change innerStep rule (eighthReplay rule row age).1.1.2
    (eighthReplay rule row age).1.2 h z = rowErode h z
  rw [eighth_prefix,seventh_prefix]
  change innerStep rule f g h z = _
  have old : seventhErosionStart high ≤ seventhNeighborsSettled high := by cases high <;> decide
  have F (x : Int) (lo : z-1 ≤ x) (hi : x ≤ z+1) : f x = false :=
    sixth_near_after_start high row z hole age (Nat.le_trans old late) x lo hi
  have G (x : Int) (lo : z-1 ≤ x) (hi : x ≤ z+1) : g x = false :=
    seventh_near_after_neighbors high row z hole age late x lo hi
  rw [innerStep,innerCount,rowErode,F (z-1) (by omega) (by omega),F z (by omega) (by omega),
    F (z+1) (by omega) (by omega),G (z-1) (by omega) (by omega),G z (by omega) (by omega),
    G (z+1) (by omega) (by omega)]
  cases high <;> cases h (z-1) <;> cases h z <;> cases h (z+1) <;> decide

theorem eighth_hole_settled (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (age : Nat) (late : eighthHoleSettled high ≤ age) :
    (eighthReplay (planarRule high) row age).2 z = false := by
  have earlier : seventhNeighborsSettled high ≤ eighthHoleSettled high := by cases high <;> decide
  have fixed (n : Nat) : (eighthReplay (planarRule high) row (eighthHoleSettled high+n)).2 z = false := by
    induction n with
    | zero => exact eighth_at_settled high row z hole
    | succ n ih =>
      rw [show eighthHoleSettled high+(n+1) = eighthHoleSettled high+n+1 by omega,
        eighth_hole_erodes high row z hole _ (by omega),rowErode,ih,Bool.and_false,Bool.false_and]
  simpa only [show eighthHoleSettled high+(age-eighthHoleSettled high) = age by omega] using
    fixed (age-eighthHoleSettled high)

set_option maxHeartbeats 1000000 in
theorem eighth_hole_settled_sharp (high : Bool) :
    ∃ row : Int → Bool, row 0 = false ∧
      (eighthReplay (planarRule high) row (eighthHoleSettled high-1)).2 0 = true := by
  cases high
  · refine ⟨eighthLifeWitnessSeed,eighth_life_hole_at_ten.1,?_⟩
    rw [eighth_exact _ (ruleChoice false) _ 0]
    exact eighth_life_hole_at_ten.2
  · refine ⟨eighthWitnessSeed,eighth_highlife_hole_at_fourteen.1,?_⟩
    rw [eighth_exact _ (ruleChoice true) _ 0]
    exact eighth_highlife_hole_at_fourteen.2

end CVLab.PeriodicColumns
