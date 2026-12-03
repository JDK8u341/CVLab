import CVLab.AdaptiveTranscriptCapacity
import CVLab.DelayedBlockPromisedLower

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ProbeComplexity

open AdaptiveCellQueries RuleCapacity

/-- Skip the unique dark label. Each remaining label describes a nonempty
    word and one of the three physical phases. -/
private def litLabel {n : Nat} (i : Fin (3*(2^n-1))) : Fin (clockClasses n) :=
  ⟨i.val+1,by have := i.isLt; unfold clockClasses; omega⟩

def promisedPlane {high : Bool} (atlas : Atlas high) (i : Fin (3*(2^n-1))) : Config :=
  renderRule atlas (wordSlice (labelWord (litLabel (n := n) i))) (labelTime (litLabel (n := n) i))

private theorem word_has_bit (w : Fin (2^n)) (lit : w.val ≠ 0) : ∃ i : Fin n, w.val.testBit i.val = true := by
  apply Classical.byContradiction
  intro dark
  apply lit
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  by_cases fits : j < n
  · apply Bool.eq_false_iff.mpr
    exact fun on => dark ⟨⟨j,fits⟩,on⟩
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt fits)))

private theorem promised_active (i : Fin (3*(2^n-1))) :
    ∃ j, member (wordSlice (labelWord (litLabel (n := n) i))) j = true := by
  have lit : (labelWord (litLabel (n := n) i)).val ≠ 0 := by simp [labelWord,litLabel]
  obtain ⟨j,on⟩ := word_has_bit _ lit
  exact ⟨j,(wordSlice_bit _ _).trans on⟩

/-- Different indices produce different full planes, with no observations
    of the word or phase granted to an identification policy. -/
theorem promisedPlane_injective {high : Bool} (atlas : Atlas high) (i j : Fin (3*(2^n-1)))
    (same : promisedPlane atlas (n := n) i = promisedPlane atlas (n := n) j) : i = j := by
  have bits := congrArg (fun f => answersLabel n ((probeSites high n).map f)) same
  dsimp only [promisedPlane] at bits
  simp only [answersLabel_exact,pack_wordSlice,clockLabel_word_time] at bits
  have eq := congrArg Fin.val bits
  exact Fin.ext (Nat.add_right_cancel eq)

/-- The indexing of 3·(2ⁿ−1) physical planes is also surjective precisely
    onto the promised family. This covers the empty index type when n=0. -/
theorem promisedPlane_range {high : Bool} (atlas : Atlas high) (f : Config) :
    (∃ i : Fin (3*(2^n-1)), promisedPlane atlas (n := n) i = f) ↔
      ∃ (a : Slice n) (t : Nat), (∃ j, member a j = true) ∧ renderRule atlas a t = f := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,_,promised_active i,rfl⟩
  · rintro ⟨a,t,⟨j,on⟩,rfl⟩
    let w := pack (member a)
    have lit : w.val ≠ 0 := by
      intro z
      have h := (pack_bit (member a) j).trans on
      change w.val.testBit j.val = true at h
      simp [z] at h
    let c := clockLabel w t
    have pos : 0 < c.val := by simp [c,clockLabel,lit]; omega
    have bound := c.isLt
    let i : Fin (3*(2^n-1)) := ⟨c.val-1,by unfold clockClasses at bound; omega⟩
    have fi : litLabel i = c := Fin.ext (by change c.val-1+1 = c.val; omega)
    refine ⟨i,?_⟩
    unfold promisedPlane
    rw [fi,← readClock_exact,pack_wordSlice,clockLabel_word_time]
    exact readClock_exact atlas a t

theorem promised_answer_capacity {high : Bool} (atlas : Atlas high) (n k : Nat)
    (policy : Policy State Config) (correct : IdentifiesNonempty atlas n k policy) :
    3*(2^n-1) ≤ 2^k := by
  exact answer_capacity policy k (promisedPlane atlas (n := n)) (promisedPlane atlas (n := n))
    (promisedPlane_injective atlas) (fun i => correct _ _ (promised_active i))

theorem promised_one_lower {high : Bool} (atlas : Atlas high) (k : Nat)
    (policy : Policy State Config) (correct : IdentifiesNonempty atlas 1 k policy) : 2 ≤ k := by
  have h := promised_answer_capacity atlas 1 k policy correct
  apply Nat.le_of_not_gt
  intro small
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 1 by omega)
  omega

theorem promised_two_lower {high : Bool} (atlas : Atlas high) (k : Nat)
    (policy : Policy State Config) (correct : IdentifiesNonempty atlas 2 k policy) : 4 ≤ k := by
  have h := promised_answer_capacity atlas 2 k policy correct
  apply Nat.le_of_not_gt
  intro small
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 3 by omega)
  omega

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.ProbeComplexity
