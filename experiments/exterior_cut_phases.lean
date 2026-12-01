import CVLab.ExteriorCutGrammar
import CVLab.MovingExteriorBank
import CVLab.AdaptiveBandHalo
import CVLab.MovingBandExtinction
import CVLab.ShiftedExteriorBand
import CVLab.ExteriorCutThreeWay
import CVLab.ExteriorCutFourWay
import CVLab.ExteriorCutFiveWay
import CVLab.ExteriorCutSixWay
import CVLab.ExteriorCutAbsorb
import CVLab.PhysicalSeamRank
import CVLab.PhysicalRankPanels
import CVLab.SharedSeamRankSize
import CVLab.SharedSeamRankExamples

open CVLab CVLab.CausalColumnSeam CVLab.CausalColumnSeam.ExteriorCut

private def blank : Int → Bool := fun _ => false

private inductive Outer : Nat → Type
  | block : Outer 3

private inductive Inner : Nat → Type
  | center : Inner 1

private def parent : Form Outer 2 5 := .place 1 (by decide) (.hole .block)

private def replacement : ∀ {n}, Outer n → Form Inner 2 n
  | _, .block => .both (.observe 0 ⟨1,1,false,by decide,by decide⟩) (.place 1 (by decide) (.hole .center))

private def bindings (live : Bool) : ∀ {n}, Inner n → Requests 2 n
  | _, .center => fun stage =>
    if stage = 0 then [] else [⟨0,0,stage == 1 && live,by decide,by decide⟩]

example (high live : Bool) :
    (parent.substitute replacement).solves (bindings live) threeTime high (-4) blank 1 =
      parent.solves (fun name => ((replacement name).compile (bindings live) threeTime).requests) threeTime high (-4) blank 1 :=
  parent.solves_substitute replacement (bindings live) threeTime high (-4) blank 1

#guard (parent.substitute replacement).solves (bindings false) threeTime false (-4) blank 1 == true
#guard (parent.substitute replacement).solves (bindings false) threeTime true (-4) blank 1 == true
#guard (parent.substitute replacement).solves (bindings true) threeTime false (-4) blank 1 == false
#guard (parent.substitute replacement).solves (bindings true) threeTime true (-4) blank 1 == false
#guard (parent.substitute replacement).verify (bindings false) threeTime true (-4) blank (fun _ => (0 : Row 1)) == true
#guard (parent.substitute replacement).verify (bindings true) threeTime true (-4) blank (fun _ => (0 : Row 1)) == false
#guard (parent.substitute replacement).verifyPacked (bindings false) threeTime true (-4) blank (fun _ => (0 : Row 1)) == true
#guard (parent.substitute replacement).verifyPacked (bindings true) threeTime true (-4) blank (fun _ => (0 : Row 1)) == false
#guard (parent.substitute replacement).verifyBand (bindings false) threeTime false (-4) blank (fun _ => (0 : Row 1)) == true
#guard (parent.substitute replacement).verifyBand (bindings true) threeTime true (-4) blank (fun _ => (0 : Row 1)) == false
#guard (parent.substitute replacement).solvesSparse (bindings false) threeTime false (-4) blank 1 == true
#guard (parent.substitute replacement).solvesSparse (bindings true) threeTime true (-4) blank 1 == false
#guard (parent.substitute replacement).solvesMoving (bindings false) threeTime false (-4) blank 1 == true
#guard (parent.substitute replacement).solvesMoving (bindings true) threeTime true (-4) blank 1 == false

private def sixCuts : Bank 5 5 1 := ⟨id,fun _ => [⟨0,0,false,by decide,by decide⟩]⟩

#guard sixCuts.accepts true (-8) blank 0 == true
#guard sixCuts.acceptsSparse true (-8) blank 0 == true
#guard sixCuts.acceptsMoving true (-8) blank 0 == true

private def longBank : Bank 2 2 18 :=
  ⟨id,fun stage => if stage = 0 then
    [⟨2,0,false,by decide,by decide⟩,⟨3,1,false,by decide,by decide⟩,⟨12,0,false,by decide,by decide⟩]
  else if stage = 1 then [⟨4,2,false,by decide,by decide⟩]
  else [⟨14,3,false,by decide,by decide⟩]⟩

#guard longBank.thresholdKeys.length == 3
#guard longBank.acceptsSparse true (-8) blank 1 == true
#guard longBank.verifyPacked false (-8) blank (fun _ => (0 : Row 1)) == true
#guard longBank.acceptsMoving true (-8) blank 1 == true
#guard ((List.range' 1 18).map longBank.crossingTuples).sum == 26
#guard longBank.crossingThresholds 0 0 == [1]
#guard longBank.crossingThresholds 0 3 == [1,4]
#guard longBank.crossingThresholds 0 5 == [1]
#guard longBank.crossingThresholds 1 6 == [1,4]
#guard longBank.crossingThresholds 1 7 == [1]

private def wideDead : QuietProbe.Observation 5 := ⟨2,2,false,by decide,by decide⟩

private def latePoint (live : Bool) : QuietProbe.Observation 5 := ⟨2,0,live,by decide,by decide⟩

private def spread (live : Bool) : Bank 3 2 5 :=
  ⟨threeTime,fun stage => if stage = 0 then [wideDead] else if stage = 2 then [latePoint live] else []⟩

private def mergeChoice (live : Bool) : (spread live).LastTransfer (0 : Fin 2) where
  ordered := by change 1 ≤ 3; decide
  leftFits := by
    intro q member
    change q ∈ [latePoint live] at member
    have equality := List.mem_singleton.mp member
    subst q
    change 0 + 2 ≤ 2
    decide
  rightFits := by
    intro q member
    change q ∈ [latePoint live] at member
    have equality := List.mem_singleton.mp member
    subst q
    change 2 + (0 + 2) < 5
    decide
  covered := by
    intro q member i lo hi
    change q ∈ [latePoint live] at member
    have equality := List.mem_singleton.mp member
    subst q
    apply (QuietProbe.coverage_iff _ _).mpr
    exact ⟨wideDead,by change wideDead ∈ [wideDead]; simp,lo,hi⟩

private def mergeAndShrink (live : Bool) : Bank 2 1 5 :=
  (mergeChoice live).absorb.rebound 2 (by
    intro stage
    change stage.val+1 ≤ 2
    have fits := stage.isLt
    omega)

example (high live : Bool) : (mergeAndShrink live).acceptsSparse high (-9) blank 1 = (spread live).acceptsSparse high (-9) blank 1 := by
  rw [mergeAndShrink,Bank.rebound_acceptsSparse,(mergeChoice live).acceptsSparse_eq]

#guard (mergeAndShrink false).acceptsSparse false (-9) blank 1 == true
#guard (mergeAndShrink true).acceptsSparse true (-9) blank 1 == false

private def crossing : Bank 1 0 13 := ⟨fun _ => 1,fun _ => [(PhysicalRank.deadProbe 6 3 (by decide)).val]⟩

#guard crossing.verifyPacked false 0 (PhysicalRank.finiteLine 6) (PhysicalRank.representative 4) == true
#guard crossing.verifyPacked false 0 (PhysicalRank.finiteLine 6) (PhysicalRank.representative 3) == false
#guard crossing.verifyPacked true 0 (PhysicalRank.finiteLine 6) (PhysicalRank.representative 4) == true
#guard crossing.verifyPacked true 0 (PhysicalRank.finiteLine 6) (PhysicalRank.representative 3) == false

example (high : Bool) :
    ¬ (∃ code : PhysicalRank.Panels high 2 2 → Fin 8,
      ExactCutCode PhysicalRank.panelPasses PhysicalRank.panelFollows code) := by
  rw [PhysicalRank.panel_code_size]
  decide

example (high : Bool) : ¬ (∃ code : PhysicalRank.History high 4 → Fin 4,
    ExactCutCode (PhysicalRank.sharedPasses 5) (PhysicalRank.sharedFollows (halo := 5)) code) := by
  rw [PhysicalRank.shared_code_size]
  decide

example (high : Bool) :
    ∃ code : PhysicalRank.History high 4 → Fin 5,
      ExactCutCode (PhysicalRank.sharedPasses 5) (PhysicalRank.sharedFollows (halo := 5)) code :=
  (PhysicalRank.shared_code_size high 4 5 5).mpr (by decide)

#guard SharedExamples.partialCrossing.coveredBy [SharedExamples.partialEarly]
#guard SharedExamples.partialCrossing.resume false 1 0 SharedExamples.partialLine SharedExamples.partialRows 7
#guard SharedExamples.partialCrossing.resume true 1 0 SharedExamples.partialLine SharedExamples.partialRows 7

private def spareDepth : Bank 7 1 3 :=
  ⟨fun stage => if stage = 0 then 1 else 0,fun _ => [⟨1,1,false,by decide,by decide⟩]⟩

#guard spareDepth.maxPhase.val == 1
#guard spareDepth.verifyBand false (-3) blank (fun _ => (0 : Row 1))
#guard MovingBand.traceUpdates 2 1 6 == 108
#guard ((List.range 7).map (Patch.updateCount 3 1)).sum == 763

private def distinguishingRows : MovingBand.Raster 2 3 :=
  #v[#v[true,true,false],#v[true,false,true],#v[true,true,false]]

private def algebraicOutput {rule : Rule} (encoding : LocalPolynomialRule rule) : Vector Bool 3 :=
  (MovingBand.layer (MovingBand.polynomialTrace encoding 1 1 distinguishingRows) 1).get 0

#guard (algebraicOutput lifeLocalPolynomial).toList == [false,true,false]
#guard (algebraicOutput highLifeLocalPolynomial).toList == [true,true,false]

private def isolatedOuter : MovingBand.Raster 6 11 :=
  .ofFn fun y => .ofFn fun x => x.val == 0 || (x.val == 6 && y.val == 10)

#guard MovingBand.traceUpdates 6 1 5 == 175
#guard MovingBand.wedgeBudget 6 1 == 16
#guard MovingBand.wedgeBudget 5 2 == 12
#guard (MovingBand.adaptiveTrace life 1 5 isolatedOuter).updates == 79
#guard (MovingBand.adaptiveTrace highLife 1 5 isolatedOuter).updates == 79
#guard ((List.finRange 6).map fun t => ((MovingBand.adaptiveTrace life 1 5 isolatedOuter).layer t).width) ==
  [6,0,0,0,0,0]

example (high : Bool) :
    ((MovingBand.adaptiveTrace (probeRule high) 1 12 (MovingBand.haloRaster 12 false)).layer
      (Fin.last 12)).front 0 = true ∧
    ((MovingBand.adaptiveTrace (probeRule high) 1 12 (MovingBand.haloRaster 12 true)).layer
      (Fin.last 12)).front 0 = false :=
  MovingBand.halo_front_separates high 11

example : ((MovingBand.filledRow 8).run life 4).read 0 4 = true :=
  (MovingBand.filledRow_tip life (.inl rfl) 8 4 0).mpr (by decide)

example : ((MovingBand.filledRow 8).run highLife 5).read 0 5 = false := by
  cases tip : ((MovingBand.filledRow 8).run highLife 5).read 0 5
  · rfl
  · have impossible := (MovingBand.filledRow_tip highLife (.inr rfl) 8 5 0).mp tip
    omega

example : MovingBand.EastSufficient life 6 (-4) 2 :=
  (MovingBand.rational_halo_iff life (.inl rfl) 0 1 3 2 4 (by decide)).mpr (by decide)

example : ¬ MovingBand.EastSufficient highLife 6 (-3) 2 := by
  intro keeps
  have tooSmall := (MovingBand.rational_halo_iff highLife (.inr rfl) 0 1 3 2 3 (by decide)).mp keeps
  omega

private def sampleSlow (rule : Rule) (hole : Option Int) : Bool :=
  (MovingBand.observeShifted rule 0 1 6 2 (MovingBand.edgeSeed (-4) 6 hole) 0 0).front 0

#guard sampleSlow life none
#guard sampleSlow highLife none
#guard !(sampleSlow life (some 0))
#guard !(sampleSlow highLife (some 6))

example (high : Bool) : ¬ (∃ rows, threePinned rows ∧ ∀ stage, threePhysical high rows stage) :=
  (three_way_obstruction high).2.2.2

#print axioms Patch.evolveInterior_sample
#print axioms Patch.updateCount_bound
#print axioms evaluate_exact
#print axioms cleared_independent
#print axioms physical_earlier_iff
#print axioms ConditionalRanks.scan_exact
#print axioms ConditionalRanks.execute_merge
#print axioms ConditionalRanks.hasScore_exact
#print axioms Bank.accepts_complete
#print axioms Form.substitute_assoc
#print axioms Form.verify_exact
#print axioms Form.solves_exact
#print axioms three_way_obstruction
#print axioms combine_three_through_two
#print axioms four_way_obstruction
#print axioms five_way_obstruction
#print axioms six_way_obstruction
#print axioms cutCells_exact
#print axioms wordTrace_exact
#print axioms Form.verifyPacked_exact
#print axioms ConditionalRanks.Sparse.read_scan
#print axioms ConditionalRanks.Sparse.finishRank_agrees
#print axioms ConditionalRanks.Sparse.single_probe_distinguishes
#print axioms Form.solvesSparse_exact
#print axioms Bank.LastTransfer.holds_iff
#print axioms Bank.rebound_acceptsSparse
#print axioms ConditionalRanks.Moving.read_scan
#print axioms ConditionalRanks.Moving.scan_split
#print axioms Bank.crossingThresholds_exact
#print axioms Form.solvesMoving_exact
#print axioms PhysicalRank.sample_rank
#print axioms PhysicalRank.rank_code_size
#print axioms physical_packPanels
#print axioms PhysicalRank.panel_code_size
#print axioms deadRange_later_rank
#print axioms CrossingQuery.resume_exact
#print axioms exactSharedCode
#print axioms PhysicalRank.shared_code_size
#print axioms PhysicalRank.shared_stage_code_size
#print axioms SharedExamples.partial_not_full
#print axioms SharedExamples.collision_fronts
#print axioms SharedExamples.collision_requires_more
#print axioms MovingBand.run_exact
#print axioms MovingBand.project_run
#print axioms MovingBand.suffix_run
#print axioms MovingBand.traceUpdates_formula
#print axioms MovingBand.traceUpdates_lt_contracting
#print axioms MovingBand.run_agrees_outer
#print axioms MovingBand.exists_difference_third
#print axioms MovingBand.polynomialTrace_eq
#print axioms Bank.verifyBand_exact
#print axioms Form.verifyBand_substitute
#print axioms MovingBand.compact_minimal
#print axioms MovingBand.adaptiveSample_minimal
#print axioms MovingBand.adaptiveLayer_exact
#print axioms MovingBand.adaptiveTrace_width_monotone
#print axioms MovingBand.adaptiveTrace_updates_sum
#print axioms MovingBand.halo_one_cell
#print axioms MovingBand.halo_front_separates
#print axioms MovingBand.InWedge.run
#print axioms MovingBand.physical_extinct_from
#print axioms MovingBand.filledRow_tip
#print axioms MovingBand.wedgeBudget_formula
#print axioms MovingBand.physical_extinct_by_wedge
#print axioms MovingBand.edgeSeed_point_flip
#print axioms MovingBand.edgeSeed_changes_one
#print axioms MovingBand.eastSufficient_iff
#print axioms MovingBand.observeShifted_exact
#print axioms MovingBand.no_constant_west_halo
