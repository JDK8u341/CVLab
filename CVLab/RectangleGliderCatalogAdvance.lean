import CVLab.RectangleGliderClockCatalog

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words

/-- Advance the representative's clock in the enlarged horizon and rank its
    new plane. Only integer fields of one label are needed. -/
def advance (c : Fin (clockClasses l r H)) (steps : Nat) : Fin (clockClasses l r (H+steps)) :=
  let rep := representative l r H c
  encodeClock rep.1 (Fin.addNat rep.2 steps)

theorem wordPlane_advance (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (w : Word l r) (t steps : Nat) :
    wordPlane l r w (t+steps) = evolve rule steps (wordPlane l r w t) := by
  simpa only [wordCover_read] using read_advance rule supported (wordCover l r w) t steps

theorem decode_advance (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (c : Fin (clockClasses l r H)) (steps : Nat) :
    decodeClock l r (H+steps) (advance c steps) = evolve rule steps (decodeClock l r H c) := by
  rw [advance,decode_encode]
  exact wordPlane_advance rule supported _ _ steps

theorem advance_encode (w : Word l r) (t : Fin H) (steps : Nat) :
    advance (encodeClock w t) steps = encodeClock w (t.addNat steps) := by
  apply decodeClock_inj
  rw [decode_advance life (Or.inl rfl),decode_encode,decode_encode]
  exact (wordPlane_advance life (Or.inl rfl) w t.val steps).symm

theorem advance_zero (c : Fin (clockClasses l r H)) : advance c 0 = c := by
  apply decodeClock_inj
  rw [decode_advance life (Or.inl rfl)]
  rfl

private theorem cast_encode {H K : Nat} (eq : H = K) (w : Word l r) (t : Fin H) :
    (encodeClock w t).cast (congrArg (clockClasses l r) eq) = encodeClock w (t.cast eq) := by
  subst K
  rfl

theorem advance_add (c : Fin (clockClasses l r H)) (a b : Nat) :
    ((advance (advance c a) b).cast (congrArg (clockClasses l r) (Nat.add_assoc H a b))) =
      advance c (a+b) := by
  let rep := representative l r H c
  change ((advance (encodeClock rep.1 (rep.2.addNat a)) b).cast (congrArg (clockClasses l r) (Nat.add_assoc H a b))) = encodeClock rep.1 (rep.2.addNat (a+b))
  rw [advance_encode,cast_encode (Nat.add_assoc H a b)]
  apply congrArg (encodeClock rep.1)
  exact Fin.ext (Nat.add_assoc _ _ _)

/-- A common delay preserves and reflects equality, even across words of
    different widths or heights. The relative row displacement is preserved
    once the two glider clocks have the same residue modulo sixteen. -/
theorem wordPlane_advance_eq_iff (a : Word l r) (b : Word l' r') (s t steps : Nat) :
    wordPlane l r a (s+steps) = wordPlane l' r' b (t+steps) ↔
      wordPlane l r a s = wordPlane l' r' b t := by
  rw [wordPlane_eq_iff,wordPlane_eq_iff]
  have sync : (s+steps)%16 = (t+steps)%16 ↔ s%16 = t%16 := by omega
  rw [sync]
  have relative (same : s%16 = t%16) : rowShift (s+steps) (t+steps) = rowShift s t := by
    unfold rowShift
    omega
  by_cases h : s%16 = t%16
  · rw [relative h]
  · simp [h]

theorem advance_inj (c d : Fin (clockClasses l r H)) (steps : Nat) :
    advance c steps = advance d steps ↔ c = d := by
  constructor
  · intro eq
    have future := (encode_eq_iff ..).mp eq
    have past := (wordPlane_advance_eq_iff (representative l r H c).1 (representative l r H d).1
      (representative l r H c).2.val (representative l r H d).2.val steps).mp future
    exact decodeClock_inj c d past
  · rintro rfl; rfl

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words
