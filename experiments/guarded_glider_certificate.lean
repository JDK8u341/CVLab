import CVLab.DelayedGliderReceiver
import CVLab.GuardedGliderSlots
import CVLab.ReturnGliderRelay
import CVLab.FiveInputGliderChain
import CVLab.ParallelRepeatedGliderRelay
import CVLab.FiveInputRelayComposition
import CVLab.RelayDiagonalSpacing
import CVLab.StoppedRelayNetwork
import CVLab.FiveInputStoppedRelay
import CVLab.ParallelFiveInputSources
import CVLab.ParallelStoppedChains
import CVLab.SharpStoppedSpacing
import CVLab.IndexedChainQueries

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

private def compactRelays : List Slot := [⟨0,true⟩,⟨3,true⟩,⟨5,true⟩,⟨0,true⟩]

example (high a : Bool) : evolve (PlanarRaster.rasterRule high) 877
    (FiveInputRelayComposition.initial 128 compactRelays true true a true true) (187,213) = a := by
  have read := FiveInputRelayComposition.output_of_room high 128 compactRelays true true a true true
    (by decide) (by decide) (by simp [compactRelays]) 0 (187,213) (by decide)
  have alive : orbit false (finish (FiveInputRelayComposition.firstCut 128) compactRelays).anchor 0 (187,213) = true := by
    decide +kernel
  change _ = (a && true && true && true && true && compactRelays.all Slot.present &&
    orbit false (finish (FiveInputRelayComposition.firstCut 128) compactRelays).anchor 0 (187,213)) at read
  rw [alive] at read
  cases a <;> exact read

private def freeSuffix : List Slot := [⟨0,true⟩,⟨2,false⟩,⟨1,true⟩]

example (high : Bool) :
    let first := freeSuffix.map (fun slot => {slot with present := true})
    evolve (PlanarRaster.rasterRule high) 1011
      (FiveInputRelayComposition.initial 128 (first++freeSuffix) true true true true true) (215,253) = false := by
  dsimp only
  exact FiveInputRelayComposition.output_fixed_distance high freeSuffix 0 (215,253) (by decide)

example (high : Bool) : evolve (PlanarRaster.rasterRule high) 2
    (configOr (finitePattern [(-14,-10),(-13,-10),(-13,-9)]) (finitePattern (glider false).piece.cells)) (-12,-8) = true :=
  (RelayDiagonalSpacing.phaseZero_read_two_fails high).2.2.1

private def origin : Seam := ⟨0,(0,0)⟩

private def longReturn : List Slot := [⟨0,true⟩,⟨1000000000000,true⟩]

example (high : Bool) : evolve (PlanarRaster.rasterRule high) 8000000000206
    (configOr (StoppedRelayNetwork.stops origin longReturn) (controls (schedule origin longReturn) 0)) =
    StoppedRelayNetwork.stops origin longReturn := by
  rw [← StoppedRelayNetwork.trace_before high origin longReturn 0 (by decide),StoppedRelayNetwork.evolve_exact]
  exact StoppedRelayNetwork.settles high origin longReturn 4000000000064 (by decide)

private def distantSlot : List Slot := [⟨1000000000000,true⟩]

example (high : Bool) : evolve (PlanarRaster.rasterRule high) 4000000000071
    (StoppedRelayNetwork.initial origin distantSlot true) (1000000000006,1000000000014) = true :=
  StoppedRelayNetwork.output high origin distantSlot true 0 (1000000000006,1000000000014) (by decide)

example (high : Bool) : evolve (PlanarRaster.rasterRule high) 4000000000632
    (FiveInput.stoppedInitial 128 distantSlot true true true true true) (1000000000134,1000000000142) = true :=
  FiveInputStoppedRelay.output high 128 distantSlot true true true true true (by decide) (by simp [distantSlot]) 0
    (by decide +kernel) (1000000000134,1000000000142) (by decide)

example : evolve life 2432
    (FiveInput.stoppedInitial 128 [⟨0,true⟩] true true false true true) (584,592) = false :=
  FiveInputStoppedRelay.output_all false 128 [⟨0,true⟩] true true false true true (by decide) 1800
    (584,592) (by decide)

example (high : Bool) : evolve (PlanarRaster.rasterRule high) 8000000001920
    (FiveInput.stoppedInitial 1000000000000 distantSlot true true false true true)
    (2000000000456,2000000000464) = false :=
  FiveInputStoppedRelay.output_all high 1000000000000 distantSlot true true false true true (by decide) 1800
    (2000000000456,2000000000464) (by decide)

example (high : Bool) : evolve (PlanarRaster.rasterRule high) 561
    (FiveInput.stoppedInitial 128 [] true true true true true) (119,121) = true :=
  FiveInputStoppedRelay.output_all high 128 [] true true true true true (by decide) 0 (119,121) (by decide)

private def queriedSlots : List Slot := [⟨0,true⟩,⟨5,true⟩]

example : evolve life 104 (FiveInput.stoppedInitial 128 queriedSlots true true false true true) (-2,13) = true := by
  have exactFrame := congrFun (FiveInputStoppedRelay.queryAt_exact false 128 queriedSlots true true false true true (by decide) 104) (-2,13)
  exact exactFrame.trans (by decide +kernel)

example : evolve highLife 500 (FiveInput.stoppedInitial 128 queriedSlots true true true true true) (122,124) = true := by
  have exactFrame := congrFun (FiveInputStoppedRelay.queryAt_exact true 128 queriedSlots true true true true true (by decide) 500) (122,124)
  exact exactFrame.trans (by decide +kernel)

example : evolve highLife 600 (FiveInput.stoppedInitial 128 queriedSlots true true true true true) (128,129) = true := by
  have exactFrame := congrFun (FiveInputStoppedRelay.queryAt_exact true 128 queriedSlots true true true true true (by decide) 600) (128,129)
  exact exactFrame.trans (by decide +kernel)

example : evolve life 1500 (FiveInput.stoppedInitial 128 queriedSlots true true false true true) (-35,8) = true := by
  have exactFrame := congrFun (FiveInputStoppedRelay.queryAt_exact false 128 queriedSlots true true false true true (by decide) 1500) (-35,8)
  exact exactFrame.trans (by decide +kernel)

example : evolve life 8000000000632
    (FiveInput.stoppedInitial 1000000000000 distantSlot true true true true true) (2000000000134,2000000000142) = true := by
  have exactFrame := congrFun (FiveInputStoppedRelay.queryAt_exact false 1000000000000 distantSlot true true true true true (by decide) 8000000000632) (2000000000134,2000000000142)
  exact exactFrame.trans (by decide +kernel)

private def parallelSourceSlots : List ParallelFiveInputSources.SourceSlot :=
  [⟨(0,0),128,by decide⟩,⟨(90,0),1000000000000,by decide⟩]

private theorem parallelSourceSpacing :
    ParallelFiveInputSources.Spaced (FiveInput.sourceStride false) parallelSourceSlots := by
  unfold ParallelFiveInputSources.Spaced
  decide +kernel

private def parallelSourceInputs (i : Fin parallelSourceSlots.length) : ParallelFiveInputSources.SourceInputs :=
  ⟨true,true,i.val == 0,true,true⟩

example : evolve life 561 (ParallelFiveInputSources.placedSeed parallelSourceSlots parallelSourceInputs)
    (119,121) = true :=
  ParallelFiveInputSources.placed_output false parallelSourceSlots parallelSourceSpacing parallelSourceInputs ⟨0,by decide⟩ 0 0
    (119,121) (by decide)

example : evolve life 4000000000049 (ParallelFiveInputSources.placedSeed parallelSourceSlots parallelSourceInputs)
    (1000000000081,999999999993) = false :=
  ParallelFiveInputSources.placed_output false parallelSourceSlots parallelSourceSpacing parallelSourceInputs ⟨1,by decide⟩ 0 0
    (1000000000081,999999999993) (by decide)

example : ¬ ParallelFiveInputSources.GuaranteesStride true 26 := by
  rw [ParallelFiveInputSources.guaranteesStride_iff]
  decide

private def parallelChains : List ParallelStoppedChains.ChainSlot :=
  [⟨⟨(0,0),163,by decide⟩,[0,3]⟩,⟨⟨(32,0),128,by decide⟩,[0,1,6]⟩]

private def parallelChainInputs : ParallelStoppedChains.Fillings parallelChains := fun i =>
  ⟨⟨true,true,i.val == 1,true,true⟩,fun _ => true⟩

private theorem parallelChainSpacing : ParallelStoppedChains.Spaced true parallelChains :=
  (ParallelStoppedChains.checkSpacing_exact true parallelChains).mp (by decide +kernel)

set_option maxRecDepth 6000 in
example : evolve highLife 802 (ParallelStoppedChains.initial parallelChains parallelChainInputs) (203,191) = true :=
  ParallelStoppedChains.output true parallelChains parallelChainSpacing parallelChainInputs
    ⟨1,by decide⟩ 0 (203,191) (by decide)

set_option maxRecDepth 6000 in
example : evolve highLife 855 (ParallelStoppedChains.initial parallelChains parallelChainInputs) (187,201) = false :=
  ParallelStoppedChains.output true parallelChains parallelChainSpacing parallelChainInputs
    ⟨0,by decide⟩ 0 (187,201) (by decide)

example : ParallelStoppedChains.GuaranteesDepthStride false 1000000000000 6000000000043 := by
  rw [ParallelStoppedChains.guaranteesDepthStride_iff]
  decide

example : ¬ ParallelStoppedChains.GuaranteesDepthStride true 1000000000000 6000000000013 := by
  rw [ParallelStoppedChains.guaranteesDepthStride_iff]
  decide

example : ¬ ParallelStoppedChains.GuaranteesDepthStride false 7 89 := by
  rw [ParallelStoppedChains.guaranteesDepthStride_iff]
  decide

set_option maxRecDepth 6000 in
example : IndexedChainQueries.read (IndexedChainQueries.compile true parallelChains parallelChainInputs) 802 (203,191) =
    true :=
  (congrFun (IndexedChainQueries.read_exact true parallelChains parallelChainSpacing parallelChainInputs 802) (203,191)).symm.trans
    (ParallelStoppedChains.output true parallelChains parallelChainSpacing parallelChainInputs
      ⟨1,by decide⟩ 0 (203,191) (by decide))

example : IndexedChainQueries.read (IndexedChainQueries.compile true [] (fun i => Fin.elim0 i)) 0 (0,0) = false := by
  decide +kernel
