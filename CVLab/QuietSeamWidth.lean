import CVLab.QuietSeamWitness

namespace CVLab.CausalColumnSeam.QuietProbe

private def narrowZero (high : Bool) (a b c : Row) : Bool :=
  (a.val < 4 && b.val < 4 && c.val < 4) && accepts high a b c 0

private theorem narrow_impossible (high : Bool) :
  (witnessRows (List.replicate 3 (narrowZero high))).isNone = true := by
  cases high <;> decide +kernel

/-- Three consecutive zero counts cannot all produce births in a
    two-column exterior that goes quiet ahead after the first step. -/
theorem two_columns_fail (high : Bool) (rows : Int → Row) (mid : Int)
    (narrow : ∀ y, mid-2 ≤ y → y ≤ mid+2 → (rows y).val < 4) :
    ¬ (∀ y, mid-1 ≤ y → y ≤ mid+1 →
      accepts high (rows (y-1)) (rows y) (rows (y+1)) 0 = true) := by
  intro all
  let tests := List.replicate 3 (narrowZero high)
  let stream (i : Nat) := rows (mid-2+(i : Int))
  have allowed (j : Fin tests.length) :
      tests[j] (stream j.val) (stream (j.val+1)) (stream (j.val+2)) = true := by
    have index := j.isLt
    have wide : tests.length = 3 := by simp [tests]
    have test : tests[j] = narrowZero high := by
      change tests[j.val] = narrowZero high
      simp only [tests,List.getElem_replicate]
    rw [test]
    have a := narrow (mid-2+(j.val : Int)) (by omega) (by omega)
    have b := narrow (mid-2+((j.val+1 : Nat) : Int)) (by omega) (by omega)
    have c := narrow (mid-2+((j.val+2 : Nat) : Int)) (by omega) (by omega)
    simp only [narrowZero,stream,decide_eq_true a,decide_eq_true b,decide_eq_true c,Bool.true_and]
    let center := mid-2+((j.val+1 : Nat) : Int)
    have fits := all center (by dsimp [center]; omega) (by dsimp [center]; omega)
    rw [show center-1 = mid-2+(j.val : Int) by dsimp [center]; omega,
      show center+1 = mid-2+((j.val+2 : Nat) : Int) by dsimp [center]; omega] at fits
    exact fits
  obtain ⟨suffix,fit⟩ := fitsFromStream tests stream allowed
  obtain ⟨word,success⟩ := witnessRows_complete tests (stream 0) (stream 1) suffix fit
  have no := narrow_impossible high
  change (witnessRows tests).isNone = true at no
  rw [success] at no
  contradiction

private def oneColumn (word : Fin 32) : Config := fun p =>
  if p.1 = 0 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 then word.val.testBit (p.2+2).toNat else false

private def boundaryWord (word : BitVec 5) : Int → Bool :=
  signal (height := 1) (delay := 1) word

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem one_column_replay : ∀ (high : Bool) (word : Fin 32),
    readout (probeRule high) 1 (boundaryWord 1) (oneColumn word) 0 =
      readout (probeRule high) 1 (boundaryWord 3) (oneColumn word) 0 := by
  decide +kernel

private theorem one_column_reduce (rule : Rule) (line : Int → Bool) (inside : Config)
    (narrow : ∀ x y, 1 ≤ x → inside (x,y) = false) :
    readout rule 1 line inside 0 = readout rule 1 line
      (oneColumn ⟨packBits (fun i => inside (0,(i : Int)-2)) 0 5,packBits_bound _ _⟩) 0 := by
  unfold readout
  apply evolve_local
  intro p close
  rcases p with ⟨x,y⟩
  change selectSites (fun p => decide (p.1 < 0)) (fun p => line p.2) inside (x,y) =
    selectSites (fun p => decide (p.1 < 0)) (fun p => line p.2) _ (x,y)
  by_cases neg : x < 0
  · simp [selectSites,neg]
  by_cases zero : x = 0
  · subst x
    have lo : -2 ≤ y := by omega
    have hi : y ≤ 2 := by omega
    have index : (y+2).toNat < 5 := by omega
    have clamp : max (y+2) 0 = y+2 := by omega
    simp [selectSites,oneColumn,lo,hi,testBit_packBits,index,clamp]
  · simp [selectSites,neg,oneColumn,zero,narrow x y (by omega)]

/-- Even without requiring a quiet first step, exteriors occupying
    only the first column do not distinguish all two-step signatures. -/
theorem one_column_collision (high : Bool) (inside : Config)
    (narrow : ∀ x y, 1 ≤ x → inside (x,y) = false) :
    readout (probeRule high) 1 (signal (height := 1) (delay := 1) (1 : BitVec 5)) inside 0 =
      readout (probeRule high) 1 (signal (height := 1) (delay := 1) (3 : BitVec 5)) inside 0 := by
  rw [one_column_reduce _ _ _ narrow,one_column_reduce _ _ _ narrow]
  exact one_column_replay high _

theorem one_column_collision_counts :
    ContiguousSeam.signature (height := 3) (1 : BitVec 5) 0 ≠
      ContiguousSeam.signature (height := 3) (3 : BitVec 5) 0 := by decide +kernel

private def twoColumn (word : Fin 1024) : Config := fun p =>
  if 0 ≤ p.1 ∧ p.1 < 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 then sampleProbeAt 1 0 word.val p else false

private theorem two_column_readout (high : Bool) (line : Int → Bool) (word : Fin 1024) :
    readout (probeRule high) 1 line (twoColumn word) 0 =
      readout (probeRule high) 1 line (sampleProbeAt 1 0 word.val) 0 := by
  unfold readout
  apply evolve_local
  intro p close
  rcases p with ⟨x,y⟩
  change selectSites (fun p => decide (p.1 < 0)) (fun p => line p.2) _ (x,y) =
    selectSites (fun p => decide (p.1 < 0)) (fun p => line p.2) _ (x,y)
  by_cases neg : x < 0
  · simp [selectSites,neg]
  have lo : -2 ≤ y := by omega
  have hi : y ≤ 2 := by omega
  by_cases near : x < 2
  · simp [selectSites,neg,twoColumn,show 0 ≤ x by omega,near,lo,hi]
  · simp only [selectSites,Prod.fst,decide_eq_false neg,Bool.false_eq_true,if_false,twoColumn,near,and_false,false_and]
    have inRaster : -1 ≤ x ∧ 0 ≤ y+2 := by omega
    unfold sampleProbeAt
    simp only [Prod.fst,Prod.snd,show ((1+1 : Nat) : Int) = 2 by decide,if_pos inRaster]
    symm
    change word.val.testBit (5*(if (x+1).toNat < 0 then (x+1).toNat else (x+1).toNat-1)+(y+2).toNat) = false
    simp only [Nat.not_lt_zero,if_false]
    apply Nat.testBit_lt_two_pow
    have index : 10 ≤ 5*((x+1).toNat-1)+(y+2).toNat := by omega
    exact Nat.lt_of_lt_of_le word.isLt (Nat.pow_le_pow_right (show 0 < 2 by decide) index)

private def widthTwoTests : List (Fin 1024) := [0,1,2,3,4,6,7,15,30,63,12,61]

private def sameResponses (high : Bool) (a b : BitVec 5) : Bool := widthTwoTests.all fun word =>
  let output := sampleLanes 1 high word.val
  output.testBit a.toNat == output.testBit b.toNat

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem two_column_table : ∀ (high : Bool) (a b : Fin 32) (row : Fin 3),
    sameResponses high (BitVec.ofFin a) (BitVec.ofFin b) = true →
      ContiguousSeam.signature (BitVec.ofFin a) row = ContiguousSeam.signature (BitVec.ofFin b) row := by
  decide +kernel

/-- At two steps two exterior columns suffice to recover the complete
    first-arrival signature for either rule. -/
theorem two_columns_suffice_at_two (high : Bool) (a b : BitVec 5)
    (same : ∀ inside : Config, (∀ x y, 2 ≤ x → inside (x,y) = false) →
      readout (probeRule high) 1 (signal (height := 1) (delay := 1) a) inside 0 =
        readout (probeRule high) 1 (signal (height := 1) (delay := 1) b) inside 0) :
    ∀ row : Fin 3, ContiguousSeam.signature a row = ContiguousSeam.signature b row := by
  intro row
  apply two_column_table high a.toFin b.toFin row
  apply List.all_eq_true.mpr
  intro word _
  have observed := same (twoColumn word) (fun x y beyond => by
    simp [twoColumn,show ¬ x < 2 by omega])
  rw [two_column_readout,two_column_readout] at observed
  rw [beq_iff_eq,sampleLanes_exact,sampleLanes_exact]
  exact observed

end CVLab.CausalColumnSeam.QuietProbe
