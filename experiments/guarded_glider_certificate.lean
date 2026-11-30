import CVLab.DelayedGliderReceiver
import CVLab.GuardedGliderSlots
import CVLab.ReturnGliderRelay
import CVLab.FiveInputGliderChain
import CVLab.ParallelRepeatedGliderRelay
import CVLab.FiveInputRelayComposition

open CVLab CVLab.GuardedGliderOutput

example (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 4000000000011 (withReceiver 1000000000000 true true true true)
      (1000000000002,1000000000003) = true :=
  distantReceiver_and rule supported 1000000000000 true true true true (by decide)

example (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 4000000000011 (withReceiver 1000000000000 true true false true)
      (1000000000002,1000000000003) = false :=
  distantReceiver_and rule supported 1000000000000 true true false true (by decide)

private def placed (slot : Fin 3) : ParallelSlot := ⟨(24*(slot.val : Int),0),true,true,slot != 1⟩

private theorem spaced : PlacedApart placed := by
  have all : ∀ a b : Fin 3, a < b →
      transverseCoord (placed a).anchor+24 ≤ transverseCoord (placed b).anchor := by decide +kernel
  exact all

example (rule : Rule) (supported : rule = life ∨ rule = highLife) (cycle : Nat) (late : 2 ≤ cycle) :
    ∀ i, evolve rule (9+4*cycle) (parallelInitial placed) ((placed i).markAt cycle) = (i != 1) := by
  intro i
  simpa only [ParallelSlot.payload,placed,Bool.true_and] using parallelRead rule supported placed spaced cycle late i

example (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 7999999999985 (ReturnRelay.initial 1000000000000 true true true true) (5,5) = true :=
  ReturnRelay.returnMarker_and rule supported 1000000000000 999999999990 true true true true (by decide) (by decide)

example (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 7999999999986 (ReturnRelay.initial 1000000000000 false false true false) (2,5) = true :=
  (ReturnRelay.firstTickAfterWindow_fails rule supported 1000000000000 (by decide)).2

example (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 8000000000049 (FiveInput.initial 1000000000000 true true true true true)
      (1999999999991,1999999999993) = true :=
  FiveInput.outputMarker_and rule supported 1000000000000 1000000000000 true true true true true (by decide)

example (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 8000000000049 (FiveInput.initial 1000000000000 true false true true true)
      (1999999999991,1999999999993) = false :=
  FiveInput.outputMarker_and rule supported 1000000000000 1000000000000 true false true true true (by decide)

open CVLab.RepeatedGliderRelay

example (high : Bool) : readAdjacent high 1000000 (fun _ => true) = true :=
  (readAdjacent_exact high 1000000 (fun _ => true)).trans (List.all_eq_true.mpr fun _ _ => rfl)

example (high : Bool) : readAdjacent high 1000000 (fun i => i.val != 0) = false := by
  rw [readAdjacent_exact,List.finRange_succ]
  rfl

example (phase : Fin 4) : FiveInput.forwardPhase 7 true true phase = (glider false).phaseCells phase := by
  have phases : ∀ phase : Fin 4, FiveInput.forwardPhase 7 true true phase = (glider false).phaseCells phase := by
    decide +kernel
  exact phases phase

example (high fourth fifth a b c extra : Bool) :
    evolve (PlanarRaster.rasterRule high) 4000000000120
      (FiveInputRelayComposition.initial 1000000000000 [⟨0,extra⟩] fourth fifth a b c)
      (1000000000006,1000000000014) = (a && b && c && fifth && fourth && extra) := by
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using
    FiveInputRelayComposition.marker_and high 1000000000000 [⟨0,extra⟩] fourth fifth a b c
      (by change 199 ≤ 1000000000000; decide) (by simp) 0

example (high : Bool) : evolve (PlanarRaster.rasterRule high) 4916
    (FiveInputRelayComposition.initial 199 [⟨0,true⟩] true true true true true) (1205,1213) = true :=
  FiveInputRelayComposition.marker_and high 199 [⟨0,true⟩] true true true true true (by decide) (by simp) 1000
