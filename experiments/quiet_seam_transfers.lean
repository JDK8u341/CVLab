import CVLab.QuietSeamBankPlacement
import CVLab.QuietSeamBankObstruction

open CVLab.CausalColumnSeam.QuietProbe
open RankTransfer

private def blank : Int → Bool := fun _ => false

private def observations : List (Observation 5) :=
  [⟨0,0,true,by decide,by decide⟩,⟨2,1,false,by decide,by decide⟩,⟨4,0,true,by decide,by decide⟩]

private def monitor (high : Bool) : Nat → MonitorRow := planarChecks high 0 blank observations

private def compareSplit (high : Bool) : Bool :=
  let a := CompiledSlice.build (monitor high) 0 2
  let b := CompiledSlice.build (monitor high) (0+2) 3
  eqCheck (a.join b).transfer (CompiledSlice.build (monitor high) 0 5).transfer

private def liveRow (high : Bool) : MonitorRow := planarChecks high 0 blank (singletonLives 1) 0

private def repeatLive (high : Bool) (copies : Nat) : Bool :=
  hasRank (act (shift 0 (repeatBlocks (compile [liveRow high]) 1 copies)) startRanks)

private theorem liveRow_matches (high : Bool) (span i : Nat) (bound : i < span) :
    planarChecks high 0 blank (singletonLives span) i = (liveRow high).translate i := by
  have settings (n j : Nat) (fits : j < n) :
      coverage (singletonLives n) j = true ∧ liveCoverage (singletonLives n) j = true ∧
      deadDeadline (singletonLives n) j = 0 := by
    let row : Fin n := ⟨j,fits⟩
    have within : livePoint row ∈ singletonLives n := List.mem_map.mpr ⟨row,CVLab.mem_finRange _,rfl⟩
    refine ⟨(coverage_iff ..).mpr ⟨livePoint row,within,by simp [livePoint,Observation.lo,row],
        by simp [livePoint,Observation.hi,row]⟩,
      (liveCoverage_iff ..).mpr ⟨livePoint row,within,rfl,by simp [livePoint,Observation.lo,row],
        by simp [livePoint,Observation.hi,row]⟩,?_⟩
    apply Nat.eq_zero_of_le_zero
    apply (deadDeadline_iff ..).mpr
    intro q seen dead _
    obtain ⟨tag,_,rfl⟩ := List.mem_map.mp seen
    contradiction
  obtain ⟨clear,live,deadline⟩ := settings span i bound
  obtain ⟨clear₀,live₀,deadline₀⟩ := settings 1 0 (by decide)
  have seam (j : Nat) : seamCounts 0 blank j = 0 := rfl
  simp only [liveRow,planarChecks,bankMonitor,MonitorRow.translate,clear,live,deadline,clear₀,live₀,deadline₀,seam,
    RankFunction.shiftIndex,Nat.reduceAdd,show (2 : Nat) ≠ 0 by decide,if_neg,if_false,Nat.zero_le,if_true,Nat.zero_add]
  rw [Nat.add_comm i 2]

private theorem liveRow_expands (high : Bool) (origin copies : Nat) :
    repeatedRows [liveRow high] 1 origin copies =
      (List.range' origin copies).map (fun i => (liveRow high).translate i) := by
  induction copies generalizing origin with
  | zero => rfl
  | succ copies ih => simp only [repeatedRows,List.range'_succ,List.map_cons,List.map_nil,List.cons_append,List.nil_append,ih]

theorem repeatLive_physical (high : Bool) (copies : Nat) :
    repeatLive high copies = true ↔
      ∃ rows : Int → Row, ∀ q ∈ singletonLives copies, q.physical high 0 blank rows := by
  apply repeatedPlanarBank_exact
  rw [liveRow_expands]
  unfold monitorSlice
  apply List.map_congr_left
  intro i inside
  have valid := (List.mem_range'_1.mp inside).2
  exact (liveRow_matches high copies i (by omega)).symm

private def identityClause : RankFunction := [⟨0,0⟩]
private def unitClause : RankFunction := [⟨0,1⟩]

theorem equal_before_relocation (rank : Nat) : RankFunction.eval identityClause rank = RankFunction.eval unitClause rank := by
  cases rank <;> simp [RankFunction.eval_cons,RankClause.eval,identityClause,unitClause] <;> omega

theorem different_after_relocation : RankFunction.eval (RankFunction.shift 1 identityClause) 1 ≠
    RankFunction.eval (RankFunction.shift 1 unitClause) 1 := by decide +kernel

#eval compareSplit false
#eval compareSplit true
#eval repeatLive false 1000000000
#eval repeatLive true 1000000000

#print axioms RankFunction.eval_compose
#print axioms RankFunction.shift_compose
#print axioms RankTransfer.compile_append
#print axioms RankTransfer.eqCheck_context
#print axioms planarSlice_entry_bound
#print axioms BankForm.compiled_solves_exact
#print axioms planarSlice_place
#print axioms RankTransfer.repeat_exact
#print axioms RankTransfer.repeat_entry_bound
#print axioms repeatedPlanarBank_exact
#print axioms repeatLive_physical
#print axioms different_after_relocation
