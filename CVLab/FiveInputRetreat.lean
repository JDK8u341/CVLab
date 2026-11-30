import CVLab.FiveInputGliderChain
import CVLab.Certificates.FiveInputRetreatData

namespace CVLab.GuardedGliderOutput.FiveInput

private def retreatBox : PlanarRaster := ⟨(-44,-23),81,59⟩

private abbrev rule := PlanarRaster.rasterRule

set_option maxRecDepth 40000 in
set_option maxHeartbeats 380000000 in
private theorem checkedRetreat : ∀ (high : Bool) (input : Fin 8) (fifth : Bool),
    let cert := retreatResult high input fifth
    let seed := normalizedRetreat high input fifth
    cert.checked retreatBox high seed = true ∧ cert.period = 4 ∧
      retreatBox.checksContained high cert.cut seed (fun p => decide (-40 ≤ p.1 ∧ longitudinal p ≤ 59)) = true ∧
      cert.pieces.all (fun part => decide (-1 ≤ part.piece.drift.1 ∧ longitudinal part.piece.drift ≤ 0) &&
        (List.range 4).all (fun phase => (part.phaseCells phase).all
          (fun p => decide (-40 ≤ p.1 ∧ longitudinal p ≤ 59)))) = true := by
  decide +kernel

/-- The normalized collision with the stationary part of the original
    source has uniform westward speed and longitudinal support bounds. -/
theorem normalizedRetreat_bounds (high : Bool) (input : Fin 8) (fifth : Bool) (time : Nat) (p : Point)
    (live : evolve (rule high) time (finitePattern (normalizedRetreat high input fifth)) p = true) :
    -40-(time/4 : Nat) ≤ p.1 ∧ longitudinal p ≤ 59 := by
  let cert := retreatResult high input fifth
  have ⟨steps,period,contained,shape⟩ := checkedRetreat high input fifth
  change cert.period = 4 at period
  by_cases early : time ≤ cert.cut
  · have capped := of_decide_eq_true (PlanarRaster.checksContained_sound contained time early p live)
    omega
  · let cycles := (time-cert.cut)/4
    let phase := (time-cert.cut)%4
    have clock : time = cert.cut+(cert.period*cycles+phase) := by rw [period]; dsimp [cycles,phase]; omega
    have phaseBound : phase < cert.period := by rw [period]; dsimp [phase]; omega
    rw [clock,MovingCutCertificate.evolve_checked_cells steps cycles phase phaseBound] at live
    obtain ⟨part,kept,contains⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp live)
    obtain ⟨q,used,rfl⟩ := List.mem_map.mp contains
    have ⟨speed,frames⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shape part kept)
    have before := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp frames phase (List.mem_range.mpr (by omega))) q used)
    have drift := of_decide_eq_true speed
    have xShift := Int.mul_le_mul_of_nonneg_left drift.1 (by omega : 0 ≤ (cycles : Int))
    have lShift := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (cycles : Int)) drift.2
    unfold longitudinal at before lShift ⊢
    rw [Int.mul_add] at lShift
    simp only [Int.mul_neg,Int.mul_one] at xShift
    simp only [PeriodicPiece.view,PeriodicPiece.displacement,add,Prod.fst,Prod.snd]
    dsimp [cycles] at xShift lShift ⊢
    omega

theorem life011Retreat_cut : (retreatResult false 3 true).cut = 642 := rfl

end CVLab.GuardedGliderOutput.FiveInput
