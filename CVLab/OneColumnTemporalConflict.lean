import CVLab.OneColumnReadoutParity

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.Temporal

private def blockInterval (cycles : Nat) (row : Int) (left right : Fin 3) : Line :=
  interval (row-4*(cycles : Int)-2-(left.val : Int)) (row+4*(cycles : Int)+2+(right.val : Int))

private def residual (left right : Fin 3) : Line :=
  interval (-1-(left.val : Int)) (1+(right.val : Int))

private theorem central_replay (cycles phase : Nat) (row : Int) (left right : Fin 3) :
    (run (4*cycles+1+phase) empty (blockInterval cycles row left right)).1 row =
      (run phase (residual left right) (residual left right)).1 0 := by
  unfold blockInterval
  let lo : Int := row-4*(cycles : Int)-2-(left.val : Int)
  let hi : Int := row+4*(cycles : Int)+2+(right.val : Int)
  change (run (4*cycles+1+phase) empty (interval lo hi)).1 row = _
  rw [show 4*cycles+1+phase = 1+(4*cycles+phase) by omega,run_add 1 (4*cycles+phase),first_interval]
  rw [run_add (4*cycles) phase,interval_blocks cycles _ _ (by dsimp [lo,hi]; omega)]
  have shifted : interval (lo+1+4*(cycles : Int)) (hi-1-4*(cycles : Int)) =
      translate row (residual left right) := by
    funext y
    have same :
        (lo+1+4*(cycles : Int) ≤ y ∧ y ≤ hi-1-4*(cycles : Int)) ↔
        (-1-(left.val : Int) ≤ y-row ∧ y-row ≤ 1+(right.val : Int)) := by dsimp [lo,hi]; omega
    simp only [interval,translate,residual,same]
  rw [shifted,run_translate]
  change (run phase (residual left right) (residual left right)).1 (row-row) = _
  rw [Int.sub_self]

private theorem live_outer_block (cycles : Nat) (row : Int) (left right : Fin 3) :
    (run (4*cycles+3) empty (blockInterval cycles row left right)).2 row = true ↔
      1 ≤ left.val ∧ 1 ≤ right.val := by
  rw [outer_live_iff]
  simp only [blockInterval,interval,decide_eq_true_eq]
  constructor
  · intro all
    have lower := (all (row-(4*cycles+3 : Nat)) (by omega) (by omega)).1
    have upper := (all (row+(4*cycles+3 : Nat)) (by omega) (by omega)).2
    omega
  · rintro ⟨left,right⟩ j lo hi
    exact ⟨by omega,by omega⟩

private theorem second_reads (left right : Fin 3) (leftFits : 1 ≤ left.val) (rightFits : 1 ≤ right.val) :
    (run 3 (residual left right) (residual left right)).1 0 = true ↔ left = 1 ∧ right = 1 := by
  revert left right
  decide +kernel

private def active (bit : Bool) : Fin 3 := if bit then 2 else 1

private theorem exact_mid_window (east : Line) (cycles : Nat) (row : Int)
    (filled : ∀ y, row-(4*cycles+3 : Nat) ≤ y → y ≤ row+(4*cycles+3 : Nat) → east y = true) :
    let a := active (east (row-(4*cycles+4 : Nat)))
    let b := active (east (row+(4*cycles+4 : Nat)))
    (run (4*cycles+4) empty east).1 row =
      (run (4*cycles+4) empty (blockInterval cycles row a b)).1 row := by
  dsimp only
  apply (run_local empty _ empty _ (4*cycles+4) row ?_).1
  intro y lower upper
  refine ⟨rfl,?_⟩
  have earlyFits := show row-(4*cycles+4 : Nat) ≤ y by omega
  have lateFits := show y ≤ row+(4*cycles+4 : Nat) by omega
  by_cases borderLow : y = row-(4*cycles+4 : Nat)
  · rw [borderLow]
    unfold blockInterval interval active
    cases l : east (row-(4*cycles+4 : Nat)) <;> cases r : east (row+(4*cycles+4 : Nat))
    · exact (decide_eq_false (by simp; omega)).symm
    · exact (decide_eq_false (by simp; omega)).symm
    · exact (decide_eq_true (by simp; omega)).symm
    · exact (decide_eq_true (by simp; omega)).symm
  · by_cases borderHigh : y = row+(4*cycles+4 : Nat)
    · rw [borderHigh]
      unfold blockInterval interval active
      cases l : east (row-(4*cycles+4 : Nat)) <;> cases r : east (row+(4*cycles+4 : Nat))
      · exact (decide_eq_false (by simp; omega)).symm
      · exact (decide_eq_true (by simp; omega)).symm
      · exact (decide_eq_false (by simp; omega)).symm
      · exact (decide_eq_true (by simp; omega)).symm
    · rw [filled y (by omega) (by omega)]
      unfold blockInterval interval active
      cases l : east (row-(4*cycles+4 : Nat)) <;> cases r : east (row+(4*cycles+4 : Nat)) <;>
        exact (decide_eq_true (by simp; omega)).symm

theorem forced_third (east : Line) (cycles : Nat) (row : Int)
    (first : (run (4*cycles+3) empty east).2 row = true)
    (second : (run (4*cycles+4) empty east).1 row = true) :
    (run (4*cycles+5) empty east).1 row = true := by
  have filled := (outer_live_iff east (4*cycles+3) row).mp first
  have same := exact_mid_window east cycles row filled
  dsimp only at same
  rw [same,show 4*cycles+4 = 4*cycles+1+3 by omega,central_replay] at second
  have enough (b : Bool) : 1 ≤ (active b).val := by cases b <;> decide +kernel
  have darks := (second_reads _ _ (enough _) (enough _)).mp second
  have fromActive (b : Bool) (same : active b = 1) : b = false := by
    cases b
    · rfl
    · exact ((by decide : active true ≠ 1) same).elim
  have lower := fromActive _ darks.1
  have upper := fromActive _ darks.2
  let lo := row-(4*cycles+3 : Nat)
  let hi := row+(4*cycles+3 : Nat)
  have isolated := isolateRun_exact east lo hi filled (by
    have coord : lo-1 = row-(4*cycles+4 : Nat) := by dsimp [lo]; omega
    rwa [coord]) (by
    have coord : hi+1 = row+(4*cycles+4 : Nat) := by dsimp [hi]; omega
    rwa [coord]) (4*cycles+5) row (by dsimp [lo]; omega) (by dsimp [hi]; omega)
  have outcome := (contact_after_blocks cycles lo).1
  have last : lo+8*(cycles : Int)+6 = hi := by dsimp [lo,hi]; omega
  have middle : lo+4*(cycles : Int)+3 = row := by dsimp [lo]; omega
  rw [last,middle] at outcome
  exact isolated.1.trans outcome


theorem no_first_second_without_third (cycles : Nat) (row : Int) :
    ¬ ∃ east : Line,
      (run (4*cycles+3) empty east).2 row = true ∧
      (run (4*cycles+4) empty east).1 row = true ∧
      (run (4*cycles+5) empty east).1 row = false := by
  rintro ⟨east,first,second,third⟩
  rw [forced_third east cycles row first second] at third
  cases third

theorem omit_first (cycles : Nat) (row : Int) :
    ∃ east : Line, (run (4*cycles+4) empty east).1 row = true ∧
      (run (4*cycles+5) empty east).1 row = false := by
  refine ⟨blockInterval cycles row 0 2,?_⟩
  rw [show 4*cycles+4 = 4*cycles+1+3 by omega,show 4*cycles+5 = 4*cycles+1+4 by omega,
    central_replay,central_replay]
  decide +kernel

theorem omit_second (cycles : Nat) (row : Int) :
    ∃ east : Line, (run (4*cycles+3) empty east).2 row = true ∧
      (run (4*cycles+5) empty east).1 row = false := by
  refine ⟨blockInterval cycles row 1 2, (live_outer_block cycles row 1 2).mpr (by decide),?_⟩
  rw [show 4*cycles+5 = 4*cycles+1+4 by omega,central_replay]
  decide +kernel

theorem omit_third (cycles : Nat) (row : Int) :
    ∃ east : Line, (run (4*cycles+3) empty east).2 row = true ∧
      (run (4*cycles+4) empty east).1 row = true := by
  refine ⟨blockInterval cycles row 1 1, (live_outer_block cycles row 1 1).mpr (by decide),?_⟩
  rw [show 4*cycles+4 = 4*cycles+1+3 by omega,central_replay]
  decide +kernel

theorem physical_third (high : Bool) (grid : Config) (column row : Int) (cycles : Nat)
    (eastBlank : ∀ p, column+1 < p.1 → grid p = false)
    (westBlank : ∀ y, grid (column,y) = false)
    (first : (physicalTracks high grid column (4*cycles+3)).2 row = true)
    (second : (physicalTracks high grid column (4*cycles+4)).1 row = true) :
    (physicalTracks high grid column (4*cycles+5)).1 row = true := by
  rw [tracks_exact high grid column _ eastBlank westBlank] at first second ⊢
  exact forced_third _ cycles row first second

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.Temporal
