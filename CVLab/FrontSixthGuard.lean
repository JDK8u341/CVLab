import CVLab.PeriodicFifthTerminal
import CVLab.FrontStream

namespace CVLab.FrontSixth

open PeriodicColumns

/-- The sixth moving line, in the same coordinates as the five-line front. -/
def read (high : Bool) (t : Nat) (row : Int → Bool) (x : Int) : Bool :=
  (sixthReplay (planarRule high) row t).2 x

theorem read_planar (high : Bool) (t : Nat) (row : Int → Bool) (x : Int) :
    read high t row x = evolve (planarRule high) t (rowSeed 0 row) (x,-(t : Int)+5) := by
  simpa only [read,Int.zero_sub] using sixth_exact (planarRule high) (ruleChoice high) row 0 t x

theorem read_agrees (high : Bool) (t : Nat) (row other : Int → Bool) (x : Int)
    (same : ∀ z, x-(t : Int) ≤ z → z ≤ x+t → row z = other z) :
    read high t row x = read high t other x := by
  change ((sixthReplay (planarRule high) row t).column x).sixth =
    ((sixthReplay (planarRule high) other t).column x).sixth
  rw [← sixthCone_exact,← sixthCone_exact]
  apply congrArg SixthColumn.sixth
  unfold sixthCone
  apply congrArg (runColumnCone (SixthColumn.next (planarRule high)) t)
  apply Vector.ext
  intro i inside
  simp only [Vector.getElem_ofFn,same (x-(t : Int)+i) (by omega) (by omega)]

/-- At late ages, the sixth line inside any seed run depends only on the run. -/
theorem inRun (high : Bool) {row other : Int → Bool} (run : FrontPair.Run row)
    (live : ∀ z, run.lo ≤ z → z ≤ run.hi → other z = true)
    (before : other (run.lo-1) = false) (after : other (run.hi+1) = false)
    (t : Nat) (late : 60 ≤ t) (x : Int) (inside : run.lo ≤ x ∧ x ≤ run.hi) :
    read high t row x = read high t other x := by
  by_cases wide : run.lo+19 ≤ run.hi
  · exact congrArg SixthColumn.sixth
      (sixth_run_forget high row other _ _ wide run.live live run.before run.after before after
        t (by omega) x inside.1 inside.2)
  · let width := (run.hi-run.lo+1).toNat
    have span : run.lo+(width : Int) = run.hi+1 := by dsimp [width]; omega
    have bound : width ≤ 19 := by dsimp [width]; omega
    have expires : sixthRunExpiry width ≤ t := by
      dsimp [sixthRunExpiry,fifthRunExpiry]
      omega
    have a := sixth_run_expired high row run.lo width t
      (fun z lo hi => run.live z lo (by omega)) run.before (span ▸ run.after) expires x inside.1 (by omega)
    have b := sixth_run_expired high other run.lo width t
      (fun z lo hi => live z lo (by omega)) before (span ▸ after) expires x inside.1 (by omega)
    exact a.trans b.symm

theorem inRun_isolated (high : Bool) {row : Int → Bool} (run : FrontPair.Run row)
    (t : Nat) (late : 60 ≤ t) (x : Int) (inside : run.lo ≤ x ∧ x ≤ run.hi) :
    read high t row x = readSixthIsolated high run.lo run.hi t x := by
  rw [readSixthIsolated_exact high run.lo run.hi t x (by omega)]
  exact inRun high run (fun _ lo hi => decide_eq_true ⟨lo,hi⟩)
    (decide_eq_false (by omega)) (decide_eq_false (by omega)) t late x inside

/-- The same eight-column margin applies to the sixth line for every
    single-row seed at late ages. -/
theorem central_of_live (high : Bool) (t : Nat) (late : 60 ≤ t) (row : Int → Bool) (x : Int)
    (value : read high t row x = true) :
    ∀ z, x-(t : Int)+8 ≤ z → z ≤ x+t-8 → row z = true := by
  let cut := FrontStream.clipped row t x
  have clipped := (read_agrees high t cut row x (fun _ lo hi => if_pos ⟨lo,hi⟩)).trans value
  cases FrontStream.locate row t x 0 (by omega) (fun _ lo hi => False.elim (by omega)) with
  | dead empty =>
    exact False.elim (Bool.false_ne_true ((sixth_hole_after_nine high cut x empty t (by omega)).symm.trans clipped))
  | live run inside =>
    have lit := (inRun_isolated high run t late x inside).symm.trans clipped
    have middle := readSixthIsolated_support high run.lo run.hi t x (by omega) (by omega) lit
    intro z lower upper
    have live := run.live z (by omega) (by omega)
    exact (if_pos (by omega : x-(t : Int) ≤ z ∧ z ≤ x+t)).symm.trans live

theorem dark_if_hole (high : Bool) (t : Nat) (late : 60 ≤ t) (row : Int → Bool) (x z : Int)
    (lo : x-(t : Int)+8 ≤ z) (hi : z ≤ x+t-8) (hole : row z = false) : read high t row x = false := by
  apply Bool.eq_false_iff.mpr
  intro lit
  exact Bool.false_ne_true (hole.symm.trans (central_of_live high t late row x lit z lo hi))

def side (right : Bool) (guard z : Int) : Prop :=
  if right then guard ≤ z else z ≤ guard

/-- A common dead guard separates the sixth-line read on either chosen side
    from all changes on the other side, at every age at least sixty. -/
theorem side_agrees (high right : Bool) (t : Nat) (late : 60 ≤ t)
    (row other : Int → Bool) (guard x : Int) (chosen : side right guard x)
    (dead : row guard = false) (same : ∀ z, side right guard z → row z = other z) :
    read high t row x = read high t other x := by
  let a := FrontStream.clipped row t x
  let b := FrontStream.clipped other t x
  have deadA : a guard = false := by simp [a,FrontStream.clipped,dead]
  have matchSide (z : Int) (onSide : side right guard z) : a z = b z := by
    simp [a,b,FrontStream.clipped,same z onSide]
  rw [← read_agrees high t a row x (fun z lo hi => if_pos ⟨lo,hi⟩),
    ← read_agrees high t b other x (fun z lo hi => if_pos ⟨lo,hi⟩)]
  cases FrontStream.locate row t x 0 (by omega) (fun _ l r => False.elim (by omega)) with
  | dead empty =>
    change a x = false at empty
    exact (sixth_hole_after_nine high a x empty t (by omega)).trans
      (sixth_hole_after_nine high b x ((matchSide x chosen).symm.trans empty) t (by omega)).symm
  | live run inside =>
    have outside : ¬ (run.lo ≤ guard ∧ guard ≤ run.hi) := by
      intro hit
      exact Bool.false_ne_true (deadA.symm.trans (run.live guard hit.1 hit.2))
    have runSide (z : Int) (lo : run.lo-1 ≤ z) (hi : z ≤ run.hi+1) : side right guard z := by
      cases right <;> simp only [side,if_true,if_false,Bool.false_eq_true] at chosen ⊢ <;> omega
    exact inRun high run
      (fun z lo hi => (matchSide z (runSide z (by omega) (by omega))).symm.trans (run.live z lo hi))
      ((matchSide _ (runSide _ (by omega) (by omega))).symm.trans run.before)
      ((matchSide _ (runSide _ (by omega) (by omega))).symm.trans run.after) t late x inside

end CVLab.FrontSixth
