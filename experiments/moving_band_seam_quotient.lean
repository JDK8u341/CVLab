import CVLab.MovingBandSeamQuotient

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut (MovingBand)
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand.SeamChain

private def dark : MovingBand 1 := fun _ _ => false
private def lower : MovingBand 1 := fun y _ => y == 3
private def upper : MovingBand 1 := fun y x => y == 5 && x.val == 0

/-- The early representative for the left edge fails at the right edge. -/
private def keepLeftOnly (rule : Rule) : List (MovingBand 1) :=
  representatives rule (some 0) none [lower,dark]

theorem one_sided_deletion_loses_witness (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    donorKey rule (some 0) none lower = donorKey rule (some 0) none dark ∧
    (solveCandidates rule supported [dark] [⟨0,[lower]⟩,⟨4,[upper]⟩]).isSome = false ∧
    (solveCandidates rule supported [dark] [⟨0,[lower,dark]⟩,⟨4,[upper]⟩]).isSome = true := by
  rcases supported with rfl|rfl <;> decide +kernel

private def runExample (rule : Rule) (supported : rule = life ∨ rule = highLife) : Bool :=
  !(solveCandidates rule supported [dark] [⟨0,keepLeftOnly rule⟩,⟨4,[upper]⟩]).isSome &&
    (solveReduced rule supported [dark] [⟨0,[lower,dark]⟩,⟨4,[upper]⟩]).isSome

#guard runExample life (.inl rfl) && runExample highLife (.inr rfl)

private def remote (mark : Int) : MovingBand 2 := fun y x => y == mark && x.val == 0

private def remotePool : List (MovingBand 2) :=
  (List.range 64).map fun (i : Nat) => remote (-(i : Int)-20)

#guard (representatives life (some 0) (some 4) remotePool).length == 1
#guard (representatives highLife (some 0) (some 4) remotePool).length == 1
#guard (representatives highLife none none ([] : List (MovingBand 2))).isEmpty

private def remoteDiverges (rule : Rule) (supported : rule = life ∨ rule = highLife) : Bool :=
  match solveReduced (width := 2) rule supported [] [], solveReduced rule supported remotePool [] with
  | none, some kept => kept.val.query rule 0 (-20) 0 && !kept.val.query rule 0 (-21) 0
  | _, _ => false

#guard remoteDiverges life (.inl rfl)
#guard remoteDiverges highLife (.inr rfl)

private def nonQuiet (col : Nat) : MovingBand 2 := fun y x => y == 0 && x.val == col

#guard (representatives life (some 0) none [nonQuiet 0,nonQuiet 1,nonQuiet 2]).length == 1

private def singleAt (col : Nat) : MovingBand 1 := fun y x => y == 1 && x.val == col

private def fullRow : MovingBand 1 := fun y _ => y == 1

private def failed : MovingBand 1 := fun y _ => y == 0

/-- The two isolated positions have different raw profiles but identical
    tested behavior. The pool also contains the other three exact classes. -/
private def twoColumnClasses (rule : Rule) : Bool :=
  let pool := [dark,singleAt 0,singleAt 1,fullRow,failed]
  let kept := representatives rule (some 0) none pool
  let first := (makeCompactSeamProfile rule (singleAt 0) 0).directionKey true
  let second := (makeCompactSeamProfile rule (singleAt 1) 0).directionKey true
  first != second && kept.length == 4

#guard twoColumnClasses life && twoColumnClasses highLife
