import CVLab.QuietSeamSecondBank
import CVLab.QuietSeamWidth

namespace CVLab.CausalColumnSeam.SecondCut

private def cycle : Vector Row 14 := #v[3,1,1,0,3,3,1,1,1,3,3,0,1,1]

def periodRows (j : Int) : Row := cycle.get ⟨(j%14).toNat,by omega⟩

private theorem period_mod (a b : Int) (same : a%14 = b%14) : periodRows a = periodRows b := by
  unfold periodRows
  congr 1
  exact Fin.ext (congrArg Int.toNat same)

private theorem period_window (j : Int) : window periodRows j = window periodRows (j%14) := by
  funext i
  unfold window
  apply period_mod
  omega

private def blank : Int → Bool := fun _ => false

private theorem period_checked : ∀ (high : Bool) (phase : Fin 14),
    clear high (window blank (phase.val : Int)) (window periodRows (phase.val : Int)) = true ∧
    pulse high (window blank (phase.val : Int)) (window periodRows (phase.val : Int)) = true := by
  decide +kernel

theorem period_properties (high : Bool) (j : Int) :
    clear high (window blank j) (window periodRows j) = true ∧ pulse high (window blank j) (window periodRows j) = true := by
  let phase : Fin 14 := ⟨(j%14).toNat,by omega⟩
  have move : (phase.val : Int) = j%14 := by dsimp [phase]; omega
  have verified := period_checked high phase
  rw [move] at verified
  rw [period_window j]
  exact verified

def clippedPeriod (tail : Nat) (j : Int) : Row :=
  if -(tail : Int)-2 ≤ j ∧ j ≤ (tail : Int)+2 then periodRows j else 0

theorem clippedPeriod_support (tail : Nat) (j : Int) (off : j < -(tail : Int)-2 ∨ (tail : Int)+2 < j) :
    clippedPeriod tail j = 0 := if_neg (by omega)

private theorem clipped_window (tail : Nat) (j : Int) (lo : -(tail : Int) ≤ j) (hi : j ≤ (tail : Int)) :
    window (clippedPeriod tail) j = window periodRows j := by
  funext i
  have size := i.isLt
  unfold window clippedPeriod
  rw [if_pos (by omega)]

theorem clippedPeriod_clear (high : Bool) (tail : Nat) (j : Int) (lo : -(tail : Int) ≤ j) (hi : j ≤ (tail : Int)) :
    clear high (window blank j) (window (clippedPeriod tail) j) = true := by
  rw [clipped_window tail j lo hi]
  exact (period_properties high j).1

/-- A shared period-fourteen two-column seed produces a live
    earliest-arrival readout at every time from generation two onward. -/
theorem clippedPeriod_arrives (high : Bool) (tail : Nat) :
    evolve (probeRule high) (2+tail) (seed blank (clippedPeriod tail)) (2+(tail : Int),0) = true := by
  have cleared : ∀ j, (0 : Int)-(tail : Int) ≤ j → j ≤ (0 : Int)+(tail : Int) →
      clear high (window blank j) (window (clippedPeriod tail) j) = true :=
    fun j lo hi => clippedPeriod_clear high tail j (by omega) (by omega)
  apply (quiet_second_exact high tail blank (clippedPeriod tail) 0 cleared).mpr
  intro j lo hi
  rw [clipped_window tail j (by omega) (by omega)]
  exact (period_properties high j).2

theorem clippedPeriod_first_ahead (high : Bool) (tail : Nat) :
    step (probeRule high) (seed blank (clippedPeriod tail)) (2,0) = true := by
  have same : step (probeRule high) (seed blank (clippedPeriod tail)) (2,0) =
      step (probeRule high) (seed blank periodRows) (2,0) := by
    apply step_local
    intro p near
    unfold seed clippedPeriod
    rw [if_pos (by omega : -(tail : Int)-2 ≤ p.2 ∧ p.2 ≤ (tail : Int)+2)]
  rw [same]
  cases high <;> decide +kernel

def embedRow (row : Row) : QuietProbe.Row := ⟨row.val,by have := row.isLt; omega⟩

private theorem initialAsExterior (bit : Bool) (row : Row) (x : Int) (positive : 0 < x) :
    initialAt bit row x.toNat = QuietProbe.reads (embedRow row) x := by
  have places : x = 1 ∨ x = 2 ∨ x = 3 ∨ 4 ≤ x := by omega
  rcases places with rfl | rfl | rfl | later
  · rfl
  · rfl
  · change false = row.val.testBit 2
    exact (Nat.testBit_lt_two_pow row.isLt).symm
  · have off : ¬ (1 ≤ x ∧ x ≤ 3) := by omega
    simp only [QuietProbe.reads,if_neg off]
    rw [show x.toNat = x.toNat-3+3 by omega]
    rfl

theorem seed_paste (line : Int → Bool) (rows : Int → Row) : seed line rows = ContiguousSeam.paste line
    (fun _ => false) (QuietProbe.exterior (fun y => embedRow (rows y))) := by
  funext p
  by_cases neg : p.1 < 0
  · simp [seed,ContiguousSeam.paste,neg,show ¬ 0 ≤ p.1 by omega]
  by_cases zero : p.1 = 0
  · simp [seed,ContiguousSeam.paste,zero,initialAt]
  have pos : 0 < p.1 := by omega
  simp only [seed,ContiguousSeam.paste,if_pos (show 0 ≤ p.1 by omega),if_neg neg,if_pos pos,QuietProbe.exterior,
    Prod.fst,Prod.snd,Int.sub_add_cancel]
  exact initialAsExterior _ _ _ pos

/-- On an empty seam, two columns and first-step clearance cannot
    produce the very readout realized by the second-step period. -/
theorem first_cleared_failure (high : Bool) (tail : Nat) (rows : Int → Row)
    (quiet : ∀ j, -((tail+1 : Nat) : Int) ≤ j → j ≤ ((tail+1 : Nat) : Int) →
      QuietProbe.quiet high (embedRow (rows (j-1))) (embedRow (rows j)) (embedRow (rows (j+1))) = true) :
    evolve (probeRule high) (2+tail) (seed blank rows) (2+(tail : Int),0) = false := by
  let embedded := fun y => embedRow (rows y)
  apply Bool.eq_false_iff.mpr
  intro live
  have reads : readout (probeRule high) (tail+1) blank (QuietProbe.exterior embedded) 0 = true := by
    rw [← east_exact _ _ _ (fun _ => false),← seed_paste]
    have time : tail+1+1 = 2+tail := by omega
    have coord : ((tail+1 : Nat) : Int)+1 = 2+(tail : Int) := by omega
    rwa [time,coord]
  have all := (QuietProbe.quiet_readout high (tail+1) 0 blank embedded (fun j l r => quiet j (by omega) (by omega))).mp reads
  apply QuietProbe.two_columns_fail high embedded 0 (fun j _ _ => (rows j).isLt)
  intro j lo hi
  have yes := all j (by omega) (by omega)
  have blankCount : verticalCount blank j = 0 := rfl
  rw [blankCount] at yes
  exact Bool.and_eq_true_iff.mpr ⟨quiet j (by omega) (by omega),yes⟩

end CVLab.CausalColumnSeam.SecondCut
