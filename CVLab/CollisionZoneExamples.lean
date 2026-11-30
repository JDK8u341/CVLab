import CVLab.ContactComponents
import CVLab.ExactReplayContact
import CVLab.Certificates.CollisionZoneData
import CVLab.RepeatedGliderRelay

namespace CVLab.CollisionZones.Examples

open RepeatedGliderRelay PeriodicContact

private abbrev rule := PlanarRaster.rasterRule

private def trackBox : PlanarRaster := ⟨(-15,-12),40,43⟩
private def box : PlanarRaster := ⟨(-1,0),15,17⟩

private def offset (delta : Point) (cert : PeriodicPieceCertificate) : PeriodicPieceCertificate :=
  ⟨⟨cert.piece.cells.map (fun p => add p delta),cert.piece.drift⟩,
    fun phase => (cert.phaseCells phase).map (fun p => add p delta)⟩

private def pair (anchor : Point) : List PlacedTrack :=
  [⟨anchor,trackBox,glider false⟩,⟨anchor,trackBox,offset (0,-10) (glider true)⟩]

def pairZone (anchor : Point) : Zone :=
  ⟨anchor,box,pair anchor,Data.pairFrames,Data.pairExit⟩

def distant : List Zone :=
  [pairZone (0,0),pairZone (1000000000000,-1000000000000)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 150000000 in
theorem distant_checked (high : Bool) : checked high 4 52 5 4 distant = true := by
  cases high <;> decide +kernel

theorem distant_components :
    (trackComponents 4 52 (incoming distant)).map (List.map Fin.val) = [[0,1],[2,3]] := by decide +kernel

theorem distant_flight (high : Bool) (age : Nat) :
    evolve (rule high) (57+age) (placedSeed (incoming distant)) =
      finitePattern ((outgoing distant).flatMap (PlacedTrack.frame 4 age)) := by
  apply batch_then_flight (distant_checked high) (by decide) (by decide)
  intro limit atLimit
  have never : contactClock 4 (outgoing distant) = none := by decide +kernel
  rw [never] at atLimit
  cases atLimit

private def spectators : List PlacedTrack :=
  Data.lateInput.map fun track => ⟨(0,0),trackBox,track⟩

def joinZone : Zone :=
  ⟨(0,0),box,pair (0,0) ++ spectators,Data.mergedFrames,Data.mergedExits⟩

private def candidateReplays : List Replay :=
  [(pairZone (0,0)).replay 4 52,⟨(0,0),box,spectators.flatMap (PlacedTrack.frame 4 52),Data.lateFrames⟩]

def mergedReplay : List Replay :=
  [⟨(0,0),box,candidateReplays.flatMap (fun replay => replay.frame 3),Data.mergedFrames.drop 3⟩]

theorem joining_components :
    (trackComponents 4 52 (incoming [joinZone])).map (List.map Fin.val) = [[0,1],[2]] := by decide +kernel

theorem joining_first_cross : firstCross 5 candidateReplays = some 3 := by decide +kernel

theorem joining_first_mismatch (high : Bool) : firstMismatch (rule high) 5 candidateReplays = some 3 := by
  cases high <;> decide +kernel

private def earlyCandidateReplays : List Replay :=
  let tracks : List PlacedTrack := [⟨(0,0),trackBox,glider false⟩,⟨(0,0),trackBox,offset (0,-5) (glider true)⟩]
  tracks.map fun track => ⟨(0,0),box,track.frame 4 55,[track.frame 4 56,track.frame 4 57]⟩

/-- The first geometric candidate can be crossed without a discrepancy.
    The sparse rule check finds the genuinely failing transition. -/
theorem geometry_can_lead (high : Bool) :
    firstCross 2 earlyCandidateReplays = some 0 ∧ firstMismatch (rule high) 2 earlyCandidateReplays = some 1 := by
  cases high <;> decide +kernel

private def earlyPrefix : List Replay :=
  earlyCandidateReplays.map fun replay => { replay with transient := replay.transient.take 1 }

theorem exact_checker_accepts_early_candidate (high : Bool) :
    checkStage high 1 earlyPrefix = false ∧ checkContactStage high 1 earlyPrefix = true := by
  cases high <;> decide +kernel

theorem joining_shared_witness (high : Bool) :
    contactMismatch (rule high) candidateReplays 3 = some (3,9) := by
  cases high <;> decide +kernel

theorem split_rejected (high : Bool) : checkStage high 5 candidateReplays = false := by
  apply Bool.eq_false_iff.mpr
  intro done
  have separate := ((checkStage_iff ..).mp done).2
  rw [joining_first_cross] at separate
  cases separate

set_option maxRecDepth 24000 in
set_option maxHeartbeats 150000000 in
private theorem split_checked (high : Bool) :
    candidateReplays.all (Replay.checked high 5) = true ∧
      checkStage high 6 mergedReplay = true ∧ checkHandoff candidateReplays 3 mergedReplay = true := by
  cases high <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 150000000 in
theorem joined_checked (high : Bool) : checked high 4 52 9 4 [joinZone] = true := by
  cases high <;> decide +kernel

/-- The computed two-zone cut remains valid through generation 55. Then a
    new shared certificate continues both zones, before either must be periodic. -/
theorem joining_trace (high : Bool) (age : Nat) (within : age ≤ 6) :
    evolve (rule high) (55+age) (placedSeed (incoming [joinZone])) = replayView mergedReplay age := by
  have entry := evolve_through_batch (joined_checked high) (by decide) 0 (by decide)
  have same : view 4 52 0 [joinZone] = replayView candidateReplays 0 := by
    rw [view_at_cut,replayView_cells]
    apply sameSupport_sound
    decide +kernel
  have total : 55+age = 52+(3+age) := by omega
  rw [total,evolve_add]
  rw [show evolve (rule high) 52 (placedSeed (incoming [joinZone])) = _ by simpa only [Nat.add_zero] using entry,same]
  exact splice_at_cross (split_checked high).1 joining_first_cross
    (split_checked high).2.1 (split_checked high).2.2 age within

theorem joining_first_difference (high : Bool) :
    evolve (rule high) 56 (placedSeed (incoming [joinZone])) (4,9) = true ∧
      replayView candidateReplays 4 (4,9) = false := by
  have atSite := congrFun (joining_trace high 1 (by decide)) (4,9)
  exact ⟨atSite.trans (by decide +kernel),by decide +kernel⟩

/-- The merged event gives two outgoing pieces, with no further candidate
    in their joint certified flight. -/
theorem joining_exit_flight (high : Bool) (age : Nat) :
    evolve (rule high) (61+age) (placedSeed (incoming [joinZone])) =
      finitePattern ((outgoing [joinZone]).flatMap (PlacedTrack.frame 4 age)) := by
  apply batch_then_flight (joined_checked high) (by decide) (by decide)
  intro limit atLimit
  have never : contactClock 4 (outgoing [joinZone]) = none := by decide +kernel
  rw [never] at atLimit
  cases atLimit

end CVLab.CollisionZones.Examples
