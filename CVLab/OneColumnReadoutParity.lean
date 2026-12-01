import CVLab.OneColumnRunSolver

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse

private def full : Line := fun _ => true

theorem outer_live_iff (east : Line) (time : Nat) (row : Int) :
    (run time empty east).2 row = true ↔
      ∀ j, row-(time : Int) ≤ j → j ≤ row+(time : Int) → east j = true := by
  have reads := MovingBand.last_live_iff (paired empty east) life (.inl rfl) time row
  rw [run_paired] at reads
  exact reads

private theorem uniform_step (bit : Bool) :
    inner (fun _ => bit) full = fun _ => !bit := by
  funext y
  cases bit <;> rfl

private theorem uniform_run (time : Nat) :
    run time empty full = ((fun _ => time % 2 == 1),full) := by
  induction time with
  | zero => rfl
  | succ time prior =>
    rw [run,prior,uniform_step,show outer full = full from rfl]
    congr 1
    funext row
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq]
    omega

/-- A live outer cell fixes the entire initial eastern interval that a
    smaller cone can read. Every such front sample consequently has known parity. -/
theorem forced_under_live_outer (east : Line) (time earlier : Nat) (row sample : Int)
    (lit : (run time empty east).2 row = true)
    (low : row-(time : Int) ≤ sample-(earlier : Int))
    (high : sample+(earlier : Int) ≤ row+(time : Int)) :
    seen (run earlier empty east) sample = (earlier % 2 == 1,true) := by
  have filled := (outer_live_iff east time row).mp lit
  have reads := run_local empty east empty full earlier sample (by
    intro j jLow jHigh
    exact ⟨rfl,filled j (by omega) (by omega)⟩)
  rw [uniform_run] at reads
  exact Prod.ext reads.1 reads.2

theorem live_outer_forces_parity (east : Line) (time : Nat) (row : Int)
    (lit : (run time empty east).2 row = true) :
    (run time empty east).1 row = (time % 2 == 1) :=
  congrArg Prod.fst (forced_under_live_outer east time time row row lit (by omega) (by omega))

/-- This consequence may link requests at distinct rows and times. -/
theorem physical_forced_under_live_outer (high : Bool) (grid : Config) (column : Int)
    (eastBlank : ∀ p, column+1 < p.1 → grid p = false)
    (westBlank : ∀ y, grid (column,y) = false)
    (time earlier : Nat) (row sample : Int)
    (lit : (physicalTracks high grid column time).2 row = true)
    (low : row-(time : Int) ≤ sample-(earlier : Int))
    (upper : sample+(earlier : Int) ≤ row+(time : Int)) :
    seen (physicalTracks high grid column earlier) sample = (earlier % 2 == 1,true) := by
  rw [tracks_exact high grid column time eastBlank westBlank] at lit
  rw [tracks_exact high grid column earlier eastBlank westBlank]
  exact forced_under_live_outer _ time earlier row sample lit low upper

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse
