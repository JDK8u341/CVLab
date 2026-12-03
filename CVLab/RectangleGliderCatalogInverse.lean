import CVLab.RectangleGliderCatalogAdvance
import CVLab.RectangleGliderClockFiber

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words

/-- The first multiple of sixteen that takes the target's earliest clock up
    to the delay, measured in whole rows. -/
private def rowsNeeded (time steps : Nat) : Nat := (steps-time+15)/16

private def retreatFields (H steps : Nat) (z : Word l r) (time : Nat) : Option (Fin (clockClasses l r H)) :=
  if openH : 0 < H then
    if z.val = 0 then some (encodeClock z ⟨0,openH⟩)
    else
      let rows := rowsNeeded time steps
      let sourceTime := time+16*rows-steps
      if fits : sourceTime < H ∧ rows < r then
        let w := laterWord z rows
        if w.val <<< (l*rows) = z.val then some (encodeClock w ⟨sourceTime,fits.1⟩) else none
      else none
  else none

/-- Recover the possible earlier catalog label at the specified horizon.
    The input provides only one target label. -/
def retreatClock (l r H steps : Nat) (target : Fin (clockClasses l r (H+steps))) :
    Option (Fin (clockClasses l r H)) :=
  let rep := representative l r (H+steps) target
  retreatFields H steps rep.1 rep.2.val

private theorem fields_sound (z : Word l r) (time H steps : Nat) (c : Fin (clockClasses l r H))
    (found : retreatFields H steps z time = some c) :
    decodeClock l r (H+steps) (advance c steps) = wordPlane l r z time := by
  unfold retreatFields at found
  split at found
  next openH =>
    split at found
    next dark =>
      cases found
      rw [advance_encode,decode_encode]
      exact ((wordPlane_dark_iff ..).mpr dark).trans ((wordPlane_dark_iff ..).mpr dark).symm
    next nz =>
      dsimp only at found
      split at found
      next fits =>
        split at found
        next clear =>
          cases found
          rw [advance_encode,decode_encode]
          let rows := rowsNeeded time steps
          have restored : time + 16*rows - steps + steps = time + 16*rows := by
            dsimp [rows,rowsNeeded]
            omega
          change wordPlane l r (laterWord z rows) (time+16*rows-steps+steps) = wordPlane l r z time
          rw [restored]
          exact ((laterWord_plane_iff z time rows).mpr clear).symm
        next => contradiction
      next => contradiction
  next => contradiction

private theorem representative_earliest (c : Fin (clockClasses l r H)) (w : Word l r) (t : Nat)
    (same : decodeClock l r H c = wordPlane l r w t) : (representative l r H c).2.val ≤ t := by
  let rep := representative l r H c
  have fixed := representative_encode rep.1 rep.2
  rw [show encodeClock rep.1 rep.2 = c from encode_representative c] at fixed
  have clock := congrArg (fun x : Word l r × Fin H => x.2.val) fixed
  exact Nat.le_trans (Nat.le_of_eq clock) (canonical_earliest rep.1 rep.2.val w t same)

private theorem retreat_exists (c : Fin (clockClasses l r H)) (steps : Nat)
    (target : Fin (clockClasses l r (H+steps))) (same : advance c steps = target) :
    (retreatClock l r H steps target).isSome = true := by
  let origin := representative l r H c
  let rep := representative l r (H+steps) target
  have enough : 0 < H := Nat.lt_of_le_of_lt (Nat.zero_le _) origin.2.isLt
  change (retreatFields H steps rep.1 rep.2.val).isSome = true
  unfold retreatFields
  rw [dif_pos enough]
  split
  next dark => rfl
  next nz =>
    have future : decodeClock l r (H+steps) target = wordPlane l r origin.1 (origin.2.val+steps) := by
      rw [← same,advance,decode_encode]; rfl
    have early := representative_earliest target origin.1 (origin.2.val+steps) future
    change rep.2.val ≤ origin.2.val+steps at early
    have sync := (wordPlane_eq_iff rep.1 origin.1 rep.2.val (origin.2.val+steps)).mp future
    have residue : rep.2.val%16 = (origin.2.val+steps)%16 := sync.resolve_left (fun dark => nz dark.1) |>.1
    let j := (origin.2.val+steps-rep.2.val)/16
    have align : origin.2.val+steps = rep.2.val+16*j := by dsimp [j]; omega
    have later : wordPlane l r rep.1 rep.2.val = wordPlane l r origin.1 (rep.2.val+16*j) :=
      align ▸ future
    have clear := ((later_plane_iff rep.1 origin.1 rep.2.val j).mp later).1
    let rows := rowsNeeded rep.2.val steps
    have closest : rows ≤ j := by dsimp [rows,rowsNeeded]; omega
    have fits : rep.2.val+16*rows-steps < H := by have := origin.2.isLt; omega
    have bottom := bottomClear_mono rep.1 closest clear
    have checks : rep.2.val+16*rows-steps < H ∧ rows < r :=
      ⟨fits,bottomClear_lt_height rep.1 nz rows bottom⟩
    dsimp only
    have lossless : (laterWord rep.1 rows).val <<< (l*rows) = rep.1.val := bottom
    rw [dif_pos checks,if_pos lossless]
    rfl

theorem retreatClock_eq_some_iff (l r H steps : Nat) (target : Fin (clockClasses l r (H+steps)))
    (c : Fin (clockClasses l r H)) :
    retreatClock l r H steps target = some c ↔ advance c steps = target := by
  constructor
  · intro found
    apply decodeClock_inj
    exact fields_sound _ _ _ _ c found
  · intro same
    obtain ⟨x,found⟩ := Option.isSome_iff_exists.mp (retreat_exists c steps target same)
    have sound : advance x steps = target := decodeClock_inj _ _ (fields_sound _ _ _ _ x found)
    rw [← (advance_inj x c steps).mp (sound.trans same.symm)]
    exact found

theorem retreatClock_eq_none_iff (l r H steps : Nat) (target : Fin (clockClasses l r (H+steps))) :
    retreatClock l r H steps target = none ↔ ¬ ∃ c, advance c steps = target := by
  constructor
  · rintro no ⟨c,found⟩
    have yes := (retreatClock_eq_some_iff ..).mpr found
    simp [no] at yes
  · intro absent
    cases h : retreatClock l r H steps target with
    | none => rfl
    | some c => exact False.elim (absent ⟨c,(retreatClock_eq_some_iff ..).mp h⟩)

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words
