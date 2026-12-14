import CVLab.PeriodicSeventhMargin
import CVLab.PeriodicSeventhIsolation
import CVLab.FrontStream

namespace CVLab.FrontSeventh

open PeriodicColumns

def read (high : Bool) (t : Nat) (row : Int → Bool) (x : Int) : Bool :=
  (seventhReplay (planarRule high) row t).2 x

theorem read_planar (high : Bool) (t : Nat) (row : Int → Bool) (x : Int) :
    read high t row x = evolve (planarRule high) t (rowSeed 0 row) (x,-(t : Int)+6) := by
  simpa only [read,Int.zero_sub] using seventh_exact (planarRule high) (ruleChoice high) row 0 t x

theorem read_agrees (high : Bool) (t : Nat) (row other : Int → Bool) (x : Int)
    (same : ∀ z, x-(t : Int) ≤ z → z ≤ x+t → row z = other z) :
    read high t row x = read high t other x :=
  congrArg SeventhColumn.seventh (seventh_congr high row other t x same)

private theorem at_hole (high : Bool) (t : Nat) (late : 77 ≤ t) (row : Int → Bool)
    (x : Int) (dead : row x = false) : read high t row x = false := by
  have settled : seventhHoleSettled high ≤ 11 := by cases high <;> decide
  exact seventh_hole_settled high row x dead t (by omega)

/-- The age threshold uses the existing worst-case expiry for short runs;
    it is not claimed to be the first valid clock. -/
theorem inRun (high : Bool) {row other : Int → Bool} (run : FrontPair.Run row)
    (live : ∀ z, run.lo ≤ z → z ≤ run.hi → other z = true)
    (before : other (run.lo-1) = false) (after : other (run.hi+1) = false)
    (t : Nat) (late : 77 ≤ t) (x : Int) (inside : run.lo ≤ x ∧ x ≤ run.hi) :
    read high t row x = read high t other x := by
  by_cases wide : run.lo+21 ≤ run.hi
  · exact congrArg SeventhColumn.seventh
      (seventh_run_forget high row other _ _ wide run.live live run.before run.after before after
        t (by omega) x inside.1 inside.2)
  let width := (run.hi-run.lo+1).toNat
  have span : run.lo+(width : Int) = run.hi+1 := by dsimp [width]; omega
  have expires := Nat.le_trans (seventhSmallRun_budget width (by dsimp [width]; omega)) late
  have a := seventh_run_expired high row run.lo width t
    (fun z lo hi => run.live z lo (by omega)) run.before (span ▸ run.after) expires x inside.1 (by omega)
  have b := seventh_run_expired high other run.lo width t
    (fun z lo hi => live z lo (by omega)) before (span ▸ after) expires x inside.1 (by omega)
  exact a.trans b.symm

theorem isolated (high : Bool) {row : Int → Bool} (run : FrontPair.Run row)
    (t : Nat) (late : 77 ≤ t) (x : Int) (inside : run.lo ≤ x ∧ x ≤ run.hi) :
    read high t row x = read high t (liveInterval run.lo run.hi) x :=
  inRun high run (fun _ lo hi => decide_eq_true ⟨lo,hi⟩)
    (decide_eq_false (by omega)) (decide_eq_false (by omega)) t late x inside

/-- Every lit site forces an all-live central interval of the original seed.
    No finiteness, periodicity or zero-context hypothesis on the row. -/
theorem central_of_live (high : Bool) (t : Nat) (late : 77 ≤ t) (row : Int → Bool) (x : Int)
    (lit : read high t row x = true) :
    ∀ z, x-(t : Int)+9 ≤ z → z ≤ x+t-9 → row z = true := by
  let cut := FrontStream.clipped row t x
  have clipped := (read_agrees high t cut row x (fun _ lo hi => if_pos ⟨lo,hi⟩)).trans lit
  cases FrontStream.locate row t x 0 (by omega) (fun _ _ _ => False.elim (by omega)) with
  | dead empty => exact False.elim (Bool.false_ne_true ((at_hole high t late cut x empty).symm.trans clipped))
  | live run inside =>
    have active := (isolated high run t late x inside).symm.trans clipped
    let w := (run.hi-run.lo+1).toNat
    have right : run.lo+(w : Int)-1 = run.hi := by dsimp [w]; omega
    have valid := SeventhTerminal.interval_support high run.lo w t x (by omega) (by omega)
      (by rw [right]; exact active)
    intro z lo hi
    have live := run.live z (by omega) (by omega)
    exact (if_pos (by omega : x-(t : Int) ≤ z ∧ z ≤ x+t)).symm.trans live

theorem dark_if_hole (high : Bool) (t : Nat) (late : 77 ≤ t) (row : Int → Bool) (x z : Int)
    (lo : x-(t : Int)+9 ≤ z) (hi : z ≤ x+t-9) (hole : row z = false) : read high t row x = false := by
  apply Bool.eq_false_iff.mpr
  intro lit
  exact Bool.false_ne_true (hole.symm.trans (central_of_live high t late row x lit z lo hi))

def side (right : Bool) (guard z : Int) : Prop :=
  if right then guard ≤ z else z ≤ guard

/-- A common dead guard separates the seventh-line read on either chosen side
    from all changes on the other side, at every age at least seventy-seven. -/
theorem side_agrees (high right : Bool) (t : Nat) (late : 77 ≤ t)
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
    exact (at_hole high t late a x empty).trans
      (at_hole high t late b x ((matchSide x chosen).symm.trans empty)).symm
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

/-- Exact read at the first column not already forced dark by a dead cell
    at cut-8. The block to its left can be empty. External cells are arbitrary. -/
theorem edge_signal (high : Bool) (t : Nat) (late : 77 ≤ t) (row : Int → Bool) (a : Int) (w : Nat)
    (live : ∀ z, a ≤ z → z < a+w → row z = true)
    (before : row (a-1) = false) (after : row (a+w) = false) :
    read high t row (a+w+8-t) = SeventhTerminal.pulse high w t := by
  by_cases far : a+w+8-t < a
  · rw [dark_if_hole high t late row _ (a-1) (by omega) (by omega) before]
    symm
    unfold SeventhTerminal.pulse
    apply decide_eq_false
    split <;> omega
  have positive : 0 < w := by omega
  let run : FrontPair.Run row := ⟨a,a+w-1,fun z l h => live z l (by omega),before,
    by rw [show a+w-1+1 = a+w by omega]; exact after⟩
  exact (isolated high run t late (a+w+8-t) ⟨Int.le_of_not_gt far,by dsimp [run]; omega⟩).trans
    (SeventhTerminal.interval_edge high a w t positive (by omega))

/-- Eight is insufficient under either rule, at unbounded ages.
    The missing initial column is exactly the first cell beyond the live run. -/
theorem nine_needed (high : Bool) (i : Nat) :
    let w := 143+8*i
    let t := 78+4*i
    let x : Int := (w : Int)+8-t
    read high t (liveInterval 0 ((w : Int)-1)) x = true ∧
      liveInterval 0 ((w : Int)-1) (x+t-8) = false := by
  dsimp only
  constructor
  · have direct := SeventhTerminal.interval_edge high 0 (143+8*i) (78+4*i) (by omega) (by omega)
    rw [Int.zero_add] at direct
    refine direct.trans ?_
    unfold SeventhTerminal.pulse
    apply decide_eq_true
    split <;> omega
  · apply decide_eq_false
    omega

end CVLab.FrontSeventh
