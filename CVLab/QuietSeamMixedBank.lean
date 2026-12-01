import CVLab.QuietSeamJointRanks
import CVLab.QuietSeamSecondPeriod

namespace CVLab.CausalColumnSeam.SecondCut

open QuietProbe (coverage liveCoverage deadDeadline bankGuard deadlineRows deadlineRows_exact slotDeadlines_exact)

def firstClear (high : Bool) (rows : Fin 5 → Row) : Bool :=
  QuietProbe.quiet high (embedRow (rows 1)) (embedRow (rows 2)) (embedRow (rows 3))

def firstPulse (high : Bool) (line : Fin 5 → Bool) (rows : Fin 5 → Row) : Bool :=
  QuietProbe.active high (embedRow (rows 1)) (embedRow (rows 2)) (embedRow (rows 3)) 1
    (tripleCount (line 1) (line 2) (line 3))

def localFirstClear (high : Bool) (rows : Nat → Row) (i : Nat) : Bool := firstClear high (streamFrame rows i)

def localFirstPulse (high : Bool) (origin : Int) (line : Int → Bool) (rows : Nat → Row) (i : Nat) : Bool :=
  firstPulse high (window line (origin+(i : Int))) (streamFrame rows i)

def firstChecks (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (QuietProbe.Observation span))
    (i : Nat) : Check :=
  let input := window line (origin+(i : Int))
  let needed := coverage queries i
  let live := liveCoverage queries i
  { test := fun rows =>
      let on := firstPulse high input rows
      if (!needed || firstClear high rows) && (!live || on) then some on else none
    stamp := i+2
    deadline := deadDeadline queries i }

theorem runFirst_exact (high : Bool) (origin : Int) (line : Int → Bool) (queries : List (QuietProbe.Observation span))
    (rows : Nat → Row) :
    0 < run (firstChecks high origin line queries) rows span ↔
      ∀ q ∈ queries, q.satisfied (localFirstClear high rows) (localFirstPulse high origin line rows) := by
  rw [run_eq_monitor]
  let front := localFirstPulse high origin line rows
  let clear := localFirstClear high rows
  let guard := fun (i : Nat) (_ _ _ : QuietProbe.Row) => bankGuard queries (clear i) (front i) i
  let live := fun (i : Nat) (_ _ _ : QuietProbe.Row) => front i
  change 0 < QuietProbe.runRows (deadlineRows guard live (deadDeadline queries)) (fun _ => 0) span ↔ _
  rw [deadlineRows_exact]
  exact slotDeadlines_exact queries clear front

private theorem middle_window {A : Type} (line : Int → A) (y : Int) :
    window line y 1 = line (y-1) ∧ window line y 2 = line y ∧ window line y 3 = line (y+1) := by
  unfold window
  constructor
  · congr 1; omega
  · constructor <;> congr 1 <;> omega

private theorem window_to_first (origin : Int) (rows : Int → Row) (i : Nat) :
    embedRow (sampledRows origin rows (i+1)) = QuietProbe.windowRows origin (fun y => embedRow (rows y)) i := by
  unfold sampledRows QuietProbe.windowRows
  simp only [Int.natCast_add,Int.natCast_one]
  congr 2
  omega

def firstPhysical (q : QuietProbe.Observation span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row) : Prop := q.physical high origin line (fun y => embedRow (rows y))

theorem firstPhysical_exact (q : QuietProbe.Observation span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row) : firstPhysical q high origin line rows ↔
      q.satisfied (localFirstClear high (sampledRows origin rows)) (localFirstPulse high origin line (sampledRows origin rows)) := by
  have clear : QuietProbe.rowClear high (QuietProbe.windowRows origin (fun y => embedRow (rows y))) =
      localFirstClear high (sampledRows origin rows) := by
    funext i
    change QuietProbe.quiet high (QuietProbe.windowRows origin _ i) (QuietProbe.windowRows origin _ (i+1))
      (QuietProbe.windowRows origin _ (i+2)) = QuietProbe.quiet high (embedRow (sampledRows origin rows (i+1)))
      (embedRow (sampledRows origin rows (i+2))) (embedRow (sampledRows origin rows (i+3)))
    rw [window_to_first origin rows i,window_to_first origin rows (i+1),window_to_first origin rows (i+2)]
  have pulse : QuietProbe.rowFront high (QuietProbe.seamCounts origin line)
      (QuietProbe.windowRows origin (fun y => embedRow (rows y))) = localFirstPulse high origin line (sampledRows origin rows) := by
    funext i
    unfold QuietProbe.rowFront localFirstPulse firstPulse
    have h := middle_window line (origin+(i : Int))
    change _ = QuietProbe.active high (embedRow (sampledRows origin rows (i+1))) (embedRow (sampledRows origin rows (i+2)))
      (embedRow (sampledRows origin rows (i+3))) 1
      (tripleCount (window line (origin+(i : Int)) 1) (window line (origin+(i : Int)) 2) (window line (origin+(i : Int)) 3))
    rw [window_to_first origin rows i,window_to_first origin rows (i+1),window_to_first origin rows (i+2),h.1,h.2.1,h.2.2]
    rfl
  unfold firstPhysical
  rw [q.physical_iff,clear,pulse]

structure MixedBank (span : Nat) where
  early : List (QuietProbe.Observation span)
  late : List (QuietProbe.Observation span)

def MixedBank.checks (bank : MixedBank span) (high : Bool) (origin : Int) (line : Int → Bool) (i : Nat) : JointCheck :=
  ⟨firstChecks high origin line bank.early i,bankChecks high origin line bank.late i⟩

def MixedBank.accepts (bank : MixedBank span) (high : Bool) (origin : Int) (line : Int → Bool) : Bool :=
  hasJoint (scanJoint (bank.checks high origin line) (span+2) span)

def MixedBank.physical (bank : MixedBank span) (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row) : Prop :=
  (∀ q ∈ bank.early, firstPhysical q high origin line rows) ∧ (∀ q ∈ bank.late, SecondCut.physical q high origin line rows)

theorem MixedBank.accepts_supported (bank : MixedBank span) (high : Bool) (origin : Int) (line : Int → Bool) :
    bank.accepts high origin line = true →
      ∃ rows, bank.physical high origin line rows ∧
        ∀ y, y < origin-2 ∨ origin+(span : Int)+1 < y → rows y = 0 := by
  let checks := bank.checks high origin line
  have stamps (i : Nat) (bound : i < span) : (checks i).early.stamp < span+2 := by change i+2 < span+2; omega
  unfold accepts
  rw [hasJoint_exact _ _ _ (by omega) stamps]
  rintro ⟨stream,first,late⟩
  let rows := placeRows origin span stream
  have samples (s : Nat → Check) : run s (sampledRows origin rows) span = run s stream span := by
    apply run_congr
    exact fun i fits => sample_placed origin span stream i fits
  have validEarly := (runFirst_exact high origin line bank.early _).mp ((samples (fun i => (checks i).early)).symm ▸ first)
  have validLate := (runBank_exact high origin line bank.late _).mp ((samples (fun i => (checks i).late)).symm ▸ late)
  exact ⟨rows,⟨fun q h => (firstPhysical_exact q high origin line rows).mpr (validEarly q h),
    fun q h => (physical_exact q high origin line rows).mpr (validLate q h)⟩,placeRows_support origin span stream⟩

theorem MixedBank.accepts_exact (bank : MixedBank span) (high : Bool) (origin : Int) (line : Int → Bool) :
    bank.accepts high origin line = true ↔ ∃ rows, bank.physical high origin line rows := by
  constructor
  · intro accepted
    obtain ⟨rows,verified,_⟩ := bank.accepts_supported high origin line accepted
    exact ⟨rows,verified⟩
  · rintro ⟨rows,early,late⟩
    have stamps (i : Nat) (bound : i < span) : ((bank.checks high origin line) i).early.stamp < span+2 := by
      change i+2 < span+2
      omega
    unfold accepts
    rw [hasJoint_exact _ _ _ (by omega) stamps]
    exact ⟨sampledRows origin rows,(runFirst_exact high origin line bank.early _).mpr (fun q h =>
      (firstPhysical_exact q high origin line rows).mp (early q h)),
      (runBank_exact high origin line bank.late _).mpr (fun q h => (physical_exact q high origin line rows).mp (late q h))⟩

end CVLab.CausalColumnSeam.SecondCut
