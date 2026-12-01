import CVLab.QuietSeamRelocation
import CVLab.QuietSeamSecondGrammar
import CVLab.QuietSeamSecondWidth
import CVLab.QuietSeamSecondObstruction

open CVLab CVLab.CausalColumnSeam

private def blank : Int → Bool := fun _ => false

private def bank : List (QuietProbe.Observation 5) :=
  [⟨0,0,true,by decide,by decide⟩,⟨2,1,false,by decide,by decide⟩,⟨4,0,true,by decide,by decide⟩]

private def lifeBlocked : List (QuietProbe.Observation 7) := [⟨3,3,true,by decide,by decide⟩]

#eval SecondCut.solveBank false 0 blank bank
#eval SecondCut.solveBank true 0 blank bank
#eval SecondCut.solveBank false 0 (SecondCut.wordLine 783) lifeBlocked

example : QuietProbe.RankFunction.eqCheck [⟨0,0⟩] [⟨0,1⟩] = true := by decide +kernel
example : QuietProbe.RankFunction.relocationCheck [⟨0,0⟩] [⟨0,1⟩] = false := by decide +kernel
example : QuietProbe.RankFunction.relocationCheck [⟨0,0⟩] [⟨0,0⟩,⟨1,1⟩] = true := by decide +kernel

example (high : Bool) : evolve (probeRule high) (2+94) (SecondCut.seed blank (SecondCut.clippedPeriod 94)) (96,0) = true :=
  SecondCut.clippedPeriod_arrives high 94

private def craftedRows (raster : Nat) (y : Int) : SecondCut.Row :=
  if -2 ≤ y then Fin.ofNat' 4 (raster >>> (2*(y+2).toNat)) else 0

private def craftedSeed (line raster : Nat) : Config := SecondCut.seed (SecondCut.wordLine line) (craftedRows raster)

private def thirdLayer (high : Bool) (line raster : Nat) : Config := evolve (probeRule high) 3 (craftedSeed line raster)

private def ThirdChecks (high : Bool) (line raster tail : Nat) (center : Int) : Prop :=
  ∀ i : Fin (2*tail+1),
    let y := center-(tail : Int)+(i.val : Int)
    thirdLayer high line raster (3,y) = true ∧ thirdLayer high line raster (4,y) = false ∧
      thirdLayer high line raster (5,y) = false

private theorem third_far (high : Bool) (line raster : Nat) (x y : Int) (beyond : 6 ≤ x) :
    thirdLayer high line raster (x,y) = false := by
  have blankStep : step (probeRule high) (fun _ => false) = fun _ => false := by
    funext p
    cases high <;> simp [step,neighborCount,probeRule,life,highLife,moore]
  have blankLayer : evolve (probeRule high) 3 (fun _ => false) (x,y) = false := by
    change step (probeRule high) (step (probeRule high) (step (probeRule high) (fun _ => false))) (x,y) = _
    simp only [blankStep]
  rw [← blankLayer]
  apply evolve_local
  intro p close
  have away : 3 ≤ p.1 := by omega
  have natural : p.1.toNat = p.1.toNat-3+3 := by omega
  unfold craftedSeed SecondCut.seed
  rw [if_pos (by omega : 0 ≤ p.1)]
  change SecondCut.initialAt _ _ p.1.toNat = false
  rw [natural]
  rfl

private theorem thirdArrives (high : Bool) (line raster tail : Nat) (center : Int)
    (checked : ThirdChecks high line raster tail center) :
    CutClear (thirdLayer high line raster) 3 tail center ∧
      evolve (probeRule high) (3+tail) (craftedSeed line raster) (3+(tail : Int),center) = true := by
  have localFacts (y : Int) (lo : center-(tail : Int) ≤ y) (hi : y ≤ center+(tail : Int)) :
      thirdLayer high line raster (3,y) = true ∧ thirdLayer high line raster (4,y) = false ∧
        thirdLayer high line raster (5,y) = false := by
    let i : Fin (2*tail+1) := ⟨(y-center+(tail : Int)).toNat,by omega⟩
    have aligned : center-(tail : Int)+(i.val : Int) = y := by dsimp [i]; omega
    have found := checked i
    rwa [aligned] at found
  have clear : CutClear (thirdLayer high line raster) 3 tail center := by
    intro x y xLo _ lo hi
    have position : x = 4 ∨ x = 5 ∨ 6 ≤ x := by omega
    rcases position with rfl | rfl | far
    · exact (localFacts y lo hi).2.1
    · exact (localFacts y lo hi).2.2
    · exact third_far high line raster x y far
  have rule : probeRule high = life ∨ probeRule high = highLife := by cases high <;> simp [probeRule]
  exact ⟨clear,(clear_after_evolve (probeRule high) rule (craftedSeed line raster) 3 tail 3 center clear).mpr
    (fun y lo hi => (localFacts y lo hi).1)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem lifeThirdWitness : CutClear (thirdLayer false 783 79044) 3 2 3 ∧
    evolve life 5 (craftedSeed 783 79044) (5,3) = true := by
  apply thirdArrives false _ _ 2 3
  unfold ThirdChecks
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem highLifeThirdWitness : CutClear (thirdLayer true 13121355872 9134926481268224432) 3 14 15 ∧
    evolve highLife 17 (craftedSeed 13121355872 9134926481268224432) (17,15) = true := by
  apply thirdArrives true _ _ 14 15
  unfold ThirdChecks
  decide +kernel

#print axioms QuietProbe.RankFunction.relocationCheck_exact
#print axioms QuietProbe.RankTransfer.relocationCheck_context
#print axioms QuietProbe.planarSlice_noUnit
#print axioms clear_after_evolve
#print axioms SecondCut.cell_exact
#print axioms SecondCut.solveBank_exact
#print axioms SecondCut.solveForm_exact
#print axioms SecondCut.clippedPeriod_arrives
#print axioms SecondCut.first_cleared_failure
#print axioms SecondCut.oneColumn_fails
#print axioms SecondCut.life_secondCut_collision
#print axioms SecondCut.highLife_secondCut_collision
#print axioms lifeThirdWitness
#print axioms highLifeThirdWitness
