import CVLab.SharedSeamRanks
import CVLab.PackedExteriorBank

namespace CVLab.CausalColumnSeam.ExteriorCut.SharedExamples

private def intervalCheck (q : QuietProbe.Observation span) (high : Bool) (phase : Nat)
    (line : Int → Bool) (rows : Int → Row width) : Bool :=
  checkInterval q (fun i => clearAt high phase line rows (i : Int)) (frontRows high phase 0 line rows)

private theorem intervalCheck_exact (q : QuietProbe.Observation span) (high : Bool) (phase : Nat)
    (line : Int → Bool) (rows : Int → Row width) :
    intervalCheck q high phase line rows = true ↔ physical q high phase 0 line rows := by
  have frontEq : frontRows high phase 0 line rows = fun i : Nat => frontAt high phase line rows (i : Int) := by
    funext i
    change frontAt high phase line rows (0+(i : Int)) = frontAt high phase line rows (i : Int)
    rw [Int.zero_add]
  rw [intervalCheck,checkInterval_exact,physical_exact,frontEq]
  simp only [Int.zero_add]

def partialLine (y : Int) : Bool := decide (-6 ≤ y ∧ y ≤ 15)

def partialRows (y : Int) : Row 2 :=
  if y = 9 then 3 else if y = 4 ∨ y = 11 then 1 else 0

def partialEarly : QuietProbe.Observation 13 := ⟨4,3,false,by decide,by decide⟩

def partialCrossing : CrossingQuery 13 6 :=
  ⟨1,⟨6,4,false,by decide,by decide⟩,by decide,by decide,by decide⟩

private theorem partialCovered (high : Bool) : partialCrossing.CoveredPrefix high 1 0 partialLine partialRows := by
  apply partialCrossing.coveredBy_sound [partialEarly] high 1 0 partialLine partialRows (by decide +kernel)
  intro q belongs
  rw [List.mem_singleton] at belongs
  subst q
  apply (intervalCheck_exact _ _ _ _ _).mp
  cases high <;> decide +kernel

/-- Partial promotion works even though a live cell ahead of phase one
    invalidates full promotion of this same observation. -/
theorem partial_not_full (high : Bool) :
    partialCrossing.CoveredPrefix high 1 0 partialLine partialRows ∧
      partialCrossing.resume high 1 0 partialLine partialRows
        (QuietProbe.latestDead (frontRows high 1 0 partialLine partialRows) 6) = true ∧
      physical partialCrossing.query high 2 0 partialLine partialRows ∧
      clearAt high 1 partialLine partialRows 10 = false := by
  have resumed : partialCrossing.resume high 1 0 partialLine partialRows
        (QuietProbe.latestDead (frontRows high 1 0 partialLine partialRows) 6) = true := by
    cases high <;> decide +kernel
  exact ⟨partialCovered high,resumed,
    (partialCrossing.resume_exact high 1 0 partialLine partialRows (partialCovered high)).mp resumed,
    by cases high <;> decide +kernel⟩

def collisionLine (y : Int) : Bool := decide (y = -1 ∨ (2 ≤ y ∧ y ≤ 5))

def collisionRows (extra : Bool) (y : Int) : Row 1 :=
  if y = 0 ∨ y = 1 ∨ (extra = true ∧ y = -1) then 1 else 0

def collisionEarly : QuietProbe.Observation 4 := ⟨0,0,true,by decide,by decide⟩

def collisionProbe : CrossingQuery 4 2 :=
  ⟨1,⟨2,1,false,by decide,by decide⟩,by decide,by decide,by decide⟩

def collisionPasses (high : Bool) (_ : Unit) (extra : Bool) : Prop :=
  physical collisionEarly high 1 0 collisionLine (collisionRows extra)

def collisionFollows (high : Bool) (_ : Unit) (extra : Bool) : Prop :=
  physical collisionProbe.query high 2 0 collisionLine (collisionRows extra)

theorem collision_suffix : SameSuffix (collisionRows false) (collisionRows true) 0 := by
  intro y nonneg
  have away : y ≠ -1 := by omega
  simp [collisionRows,away]

theorem collision_fronts (high : Bool) : ∀ i : Fin 2,
    frontRows high 1 0 collisionLine (collisionRows false) i.val =
      frontRows high 1 0 collisionLine (collisionRows true) i.val := by
  cases high <;> decide +kernel

theorem collision_rank (high : Bool) :
    QuietProbe.latestDead (frontRows high 1 0 collisionLine (collisionRows false)) 2 =
      QuietProbe.latestDead (frontRows high 1 0 collisionLine (collisionRows true)) 2 := by
  cases high <;> decide +kernel

theorem collision_one_cell (p : Point) :
    seed collisionLine (collisionRows false) p ≠ seed collisionLine (collisionRows true) p ↔ p = (1,-1) := by
  rcases p with ⟨x,y⟩
  by_cases near : y = -1
  · subst y
    by_cases zero : x < 0
    · have away : x ≠ 1 := by omega
      have neg : ¬ 0 ≤ x := by omega
      simp [seed,neg,away]
    · by_cases far : 1 < x
      · have blankA := seed_far collisionLine (collisionRows false) (p := (x,-1)) far
        have blankB := seed_far collisionLine (collisionRows true) (p := (x,-1)) far
        have away : x ≠ 1 := by omega
        simp [blankA,blankB,away]
      · have small : x = 0 ∨ x = 1 := by omega
        rcases small with rfl | rfl <;> decide +kernel
  · have rows : collisionRows false y = collisionRows true y := by simp [collisionRows,near]
    simp [seed,rows,near]

/-- These two histories collide in early rank and in all available
    initial rows, but actual left and right observations reject the join. -/
theorem collision_conflict (high : Bool) :
    CutConflict (collisionPasses high) (collisionFollows high) false true := by
  refine ⟨(),(),?_,?_,?_⟩
  · apply (intervalCheck_exact _ _ _ _ _).mp
    cases high <;> decide +kernel
  · apply (intervalCheck_exact _ _ _ _ _).mp
    cases high <;> decide +kernel
  · rintro ⟨extra,left,right⟩
    cases extra
    · have accepted := (intervalCheck_exact _ _ _ _ _).mpr right
      have rejects : intervalCheck collisionProbe.query high 2 collisionLine (collisionRows false) = false := by
        cases high <;> decide +kernel
      rw [rejects] at accepted
      contradiction
    · have accepted := (intervalCheck_exact _ _ _ _ _).mpr left
      have rejects : intervalCheck collisionEarly high 1 collisionLine (collisionRows true) = false := by
        cases high <;> decide +kernel
      rw [rejects] at accepted
      contradiction

theorem collision_requires_more (high : Bool) {Code : Type} (encode : Bool → Code)
    (exact : ExactCutCode (collisionPasses high) (collisionFollows high) encode) :
    encode false ≠ encode true :=
  (exactCutCode_iff_conflicts _ _ encode).mp exact _ _ (collision_conflict high)

theorem first_gap_min_cut (q : CrossingQuery span cut) (gap : q.elapsed = 1) : 2 ≤ cut := by
  have starts := q.starts
  have past := q.past
  omega

theorem changed_exterior_min_width (line : Int → Bool) (a b : Int → Row width) (point : Point)
    (changes : seed line a point ≠ seed line b point) : 1 ≤ width := by
  cases width with
  | zero =>
    have same : a = b := by
      funext y
      exact Fin.ext (by have first := (a y).isLt; have second := (b y).isLt; omega)
    exact False.elim (changes (congrArg (fun rows => seed line rows point) same))
  | succ => omega

end CVLab.CausalColumnSeam.ExteriorCut.SharedExamples
