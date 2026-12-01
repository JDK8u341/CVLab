import CVLab.OneColumnTwoStepScan
import CVLab.BlankWestSharedEast

open CVLab CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep

#guard (List.range 13).map size == [1,22,54,114,238,490,994,2010,4050,8130,16306,32674,65410]

private def firstWest : Port 1 := bits (1 : Window)
private def secondWest : Port 1 := bits (3 : Window)
private def allLive : Port 1 := bits (31 : Window)

#guard encode firstWest == encode secondWest
#guard encode firstWest != encode allLive
#guard decode (encode allLive) (0 : Fin 1) == 21

example (high : Bool) :
    ∀ east i, measured high firstWest east i = measured high secondWest east i :=
  (profile_iff_observations high ..).mp ((encode_eq_iff ..).mp (by decide +kernel))

example (high : Bool) (height : Nat) (positive : 0 < height) :
    ¬ (∃ code : Port height → Fin (2^(height+3)),
      ExactCutCode (acceptsRequest high) (acceptsRequest high) code) := by
  intro fits
  have := (minimum_bits high height (height+3) positive).mp fits
  omega

#guard (List.range 13).map deficit == [15,10,10,14,18,22,30,38,46,62,78,94,126]

example {states : Nat} (candidate : LocalDfaCode.Machine states 22) (entry : Fin states)
    (equal : ∀ word, candidate.final (candidate.scan entry word) = acceptsSuffix start word) :
    30 ≤ states :=
  minimum_states candidate entry equal

section SharedEast

open CVLab.CausalColumnSeam.ExteriorCut
open CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep.SharedEast

private def blankWest : Port 3 := fun _ => false

private def allLiveRequests : Requests 3 := fun _ value => value

-- No single eastern column realizes three consecutive live outputs on a blank west.
theorem shared_east_no_triple (high : Bool) (east : Int → Row 1) :
    ¬ (∀ row, measured high blankWest east row = true) := by
  intro all
  have feasible := (verify_exact high blankWest allLiveRequests).mpr ⟨east,all⟩
  have rejected : verify blankWest allLiveRequests = false := by decide +kernel
  rw [rejected] at feasible
  cases feasible

private def pairRequest (except : Fin 3) : Requests 3 :=
  fun row value => (row == except) || value

private theorem pairAccepted (except : Fin 3) : verify blankWest (pairRequest except) = true := by
  revert except
  decide +kernel

-- Each proper subrequest has a finite completion.
theorem shared_east_each_pair (high : Bool) (except : Fin 3) :
    ∃ east : Int → Row 1, ∀ row, row ≠ except → measured high blankWest east row = true := by
  obtain ⟨candidate,found⟩ := Option.isSome_iff_exists.mp
    ((witness_isSome blankWest (pairRequest except)).trans (pairAccepted except))
  refine ⟨finiteEast candidate,fun row other => ?_⟩
  have satisfied := witness_replays high blankWest candidate (pairRequest except) found row
  simpa only [pairRequest,beq_eq_false_iff_ne.mpr other,Bool.false_or] using satisfied

#guard !(witness blankWest allLiveRequests).isSome
#guard (List.finRange 3).all (fun except => (witness blankWest (pairRequest except)).isSome)

#guard BlankWest.obstruction 1 == [true,true,false,false,false,true,false,false,false,true,true]
#guard (List.range 12).all (fun n => !(BlankWest.accepts (BlankWest.obstruction n)))
#guard (List.range 12).all (fun n => BlankWest.accepts (BlankWest.obstruction n).tail)
#guard (List.range 12).all (fun n => BlankWest.accepts (BlankWest.obstruction n).dropLast)

#print axioms shared_east_no_triple
#print axioms shared_east_each_pair
#print axioms witness_replays
#print axioms BlankWest.physical_obstructions

end SharedEast
