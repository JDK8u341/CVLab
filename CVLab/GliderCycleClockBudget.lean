import CVLab.GliderCycleClockSearch
import CVLab.TwoHitQueryCapacity
import CVLab.TwoHitFixedCapacity

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.SingleClock

open AdaptiveCellQueries

/-- Any deterministic adaptive policy may choose coordinates and return a
    decoder for the entire plane. The only information supplied is its cell reads. -/
theorem adaptive_budget_iff (H budget : Nat) :
    (∃ (State : Type) (p : Policy State Config), ∀ i : Fin H,
      (AdaptiveCellQueries.trace p (frame i.val) p.start budget).2 = some (frame i.val)) ↔ searchBudget H ≤ budget := by
  constructor
  · rintro ⟨State,p,correct⟩
    have cap := two_hit_capacity p budget (fun i : Fin H => frame i.val)
      (fun i : Fin H => frame i.val) (fun i j eq => Fin.ext ((frame_inj _ _).mp eq))
      (two_hits H) correct
    cases H with
    | zero => exact Nat.zero_le _
    | succ h =>
      cases h with
      | zero => exact Nat.zero_le _
      | succ h => change (h+3)/2 ≤ budget; omega
  · intro fits
    exact ⟨_,planePolicy 0 H,fun i =>
      planePolicy_exact 0 H i.val budget (Nat.zero_le _) (by simp) fits⟩

/-- The fixed and adaptive models have the same output contract. -/
theorem fixed_plane_budget_iff (H budget : Nat) :
    (∃ (sites : List Point) (answer : List Bool → Config), sites.length ≤ budget ∧
      ∀ i : Fin H, answer (sites.map (frame i.val)) = frame i.val) ↔ fixedClockBudget H ≤ budget := by
  constructor
  · rintro ⟨sites,answer,fits,ok⟩
    have separates (i j : Fin H) (same : sites.map (frame i.val) = sites.map (frame j.val)) : i=j :=
      Fin.ext ((frame_inj _ _).mp ((ok i).symm.trans ((congrArg answer same).trans (ok j))))
    have cap := two_hit_fixed_capacity sites (fun i : Fin H => frame i.val) separates (two_hits H)
    unfold fixedClockBudget
    omega
  · intro fits
    obtain ⟨sites,dec,len,ok⟩ := (fixed_budget_iff H budget).mpr fits
    exact ⟨sites,fun bits => frame (dec bits),len,fun i => congrArg frame (ok i)⟩

/-- The exact query saving from adaptivity is unbounded already on this
    single five-cell translating seed. -/
theorem six_cycle_gap (n : Nat) :
    fixedClockBudget (6*(n+1)) = searchBudget (6*(n+1)) + (n+1) := by
  have h : 6*(n+1) = (6*n+4)+2 := by omega
  rw [h]
  simp only [fixedClockBudget, searchBudget]
  omega

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.SingleClock
