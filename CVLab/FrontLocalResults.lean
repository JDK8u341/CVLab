import CVLab.Certificates.FrontLocal4
import CVLab.Certificates.FrontLocal5
import CVLab.Certificates.FrontLocal6
import CVLab.Certificates.FrontLocal7

namespace CVLab.FrontLocalQuotient

open FrontLocalMachine

theorem four_minima (high : Bool) :
    Minimum high false 4 18 ∧ Minimum high false 5 21 ∧
      Minimum high false 6 30 ∧ Minimum high false 7 33 := by
  cases high
  · exact ⟨Age4.verifiedFourLife.minimum,Age5.verifiedFourLife.minimum,
      Age6.verifiedFourLife.minimum,Age7.verifiedFourLife.minimum⟩
  · exact ⟨Age4.verifiedFourHighLife.minimum,Age5.verifiedFourHighLife.minimum,
      Age6.verifiedFourHighLife.minimum,Age7.verifiedFourHighLife.minimum⟩

theorem life_five_minima :
    Minimum false true 4 26 ∧ Minimum false true 5 46 ∧
      Minimum false true 6 63 ∧ Minimum false true 7 62 :=
  ⟨Age4.verifiedLifeFive.minimum,Age5.verifiedLifeFive.minimum,
    Age6.verifiedLifeFive.minimum,Age7.verifiedLifeFive.minimum⟩

theorem highLife_five_minima :
    Minimum true true 4 26 ∧ Minimum true true 5 46 ∧
      Minimum true true 6 63 ∧ Minimum true true 7 60 :=
  ⟨Age4.verifiedHighLifeFive.minimum,Age5.verifiedHighLifeFive.minimum,
    Age6.verifiedHighLifeFive.minimum,Age7.verifiedHighLifeFive.minimum⟩

theorem ageFour_rule_classes (a b : Int → Bool) :
    Agrees false true 4 a b ↔ Agrees true true 4 a b :=
  (Age4.verifiedLifeFive.same_iff a b).symm.trans (Age4.verifiedHighLifeFive.same_iff a b)

theorem ageFive_rule_classes (a b : Int → Bool) :
    Agrees false true 5 a b ↔ Agrees true true 5 a b :=
  (Age5.verifiedLifeFive.same_iff a b).symm.trans (Age5.verifiedHighLifeFive.same_iff a b)

theorem ageSix_rule_classes (a b : Int → Bool) :
    Agrees false true 6 a b ↔ Agrees true true 6 a b :=
  (Age6.verifiedLifeFive.same_iff a b).symm.trans (Age6.verifiedHighLifeFive.same_iff a b)

private def blankFuture : Int → Bool := fun _ => false

private def spot (high : Bool) (t : Nat) (s : History t) : Bool :=
  (physicalRead high true t (-(t : Int)) (FrontPair.join (past s) blankFuture)).2

private theorem spot_table {candidate : Candidate t states} {high : Bool}
    (valid : Verified candidate high true) (s : History t) :
    spot high t s = (candidate.decode (candidate.classify s) blankFuture 0).2 := by
  simpa only [spot,Int.natCast_zero,Int.zero_sub] using
    congrArg Prod.snd (valid.read_history s blankFuture 0).symm

/-- The histories are empty or have live runs on `[-10,-6]` and
    `[-4,-2]`. The age-five pulse separates them at the seed hole. -/
theorem pulse_separates_four_class (high : Bool) :
    let a : History 5 := 0
    let b : History 5 := 479
    Agrees high false 5 (past a) (past b) ∧
      (past b (-5) = false) ∧ spot high 5 a = false ∧ spot high 5 b = true := by
  dsimp only
  cases high
  · refine ⟨(Age5.verifiedFourLife.history_agrees_iff _ _).mp (by decide +kernel),rfl,?_,?_⟩
    · rw [spot_table Age5.verifiedLifeFive]
      rfl
    · rw [spot_table Age5.verifiedLifeFive]
      rfl
  · refine ⟨(Age5.verifiedFourHighLife.history_agrees_iff _ _).mp (by decide +kernel),rfl,?_,?_⟩
    · rw [spot_table Age5.verifiedHighLifeFive]
      rfl
    · rw [spot_table Age5.verifiedHighLifeFive]
      rfl

/-- At age seven the Life and HighLife five-line equivalences are
    incomparable, with explicit witnesses in both directions. -/
theorem ageSeven_incomparable :
    (∃ a b, Agrees false true 7 a b ∧ ¬ Agrees true true 7 a b) ∧
      (∃ a b, Agrees true true 7 a b ∧ ¬ Agrees false true 7 a b) := by
  refine ⟨⟨past (0 : History 7),past (4094 : History 7),?_,?_⟩,
    ⟨past (508 : History 7),past (4094 : History 7),?_,?_⟩⟩
  · exact (Age7.verifiedLifeFive.history_agrees_iff _ _).mp (by decide +kernel)
  · intro same
    have collision := (Age7.verifiedHighLifeFive.history_agrees_iff _ _).mpr same
    exact (show Age7.highFive.classify 0 ≠ Age7.highFive.classify 4094 by decide +kernel) collision
  · exact (Age7.verifiedHighLifeFive.history_agrees_iff _ _).mp (by decide +kernel)
  · intro same
    have collision := (Age7.verifiedLifeFive.history_agrees_iff _ _).mpr same
    exact (show Age7.lifeFive.classify 508 ≠ Age7.lifeFive.classify 4094 by decide +kernel) collision

theorem ageSeven_first_bits :
    spot false 7 508 = true ∧ spot false 7 4094 = false ∧
      spot true 7 0 = false ∧ spot true 7 4094 = true := by
  simp only [spot_table Age7.verifiedLifeFive,spot_table Age7.verifiedHighLifeFive]
  decide +kernel

end CVLab.FrontLocalQuotient
