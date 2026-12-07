import CVLab.PeriodicFrontCut
import CVLab.PeriodicNinthWitness
import CVLab.Certificates.NinthOuterLife
import CVLab.Certificates.NinthInnerLife

namespace CVLab.PeriodicColumns

def NinthSeedChecks (high : Bool) (last : Nat) : Prop :=
  ∀ d, 1 ≤ d → d ≤ last → ∃ l r a b, ninthCutCheck high d l r a b

def NinthSeedReadout (high : Bool) (d : Nat) : Prop :=
  ∀ (row : Int → Bool) (origin z x : Int), row z = false → z ≤ x → x ≤ z+(8-d : Nat) →
    evolve (planarRule high) (ninthCutClock high d) (rowSeed origin row)
      (x,origin-ninthCutClock high d+d) = false

/-- A check of the nonnegative half of each patch is enough.
The reflected seed supplies the same certificate on the other half. -/
def NinthSeedReadouts (high : Bool) : Prop :=
  ∀ d, 1 ≤ d → d ≤ 8 → NinthSeedReadout high d

theorem ninthCut_of_readouts (high : Bool) (checks : NinthSeedReadouts high)
    (row : Int → Bool) (origin z : Int) (hole : row z = false) :
    FrontCutBase high row origin z 8 (ninthCutClock high) := by
  intro d fit x lo hi
  by_cases front : d = 0
  · subst d
    simp only [ninthCutClock,show ¬ 1 ≤ (0 : Nat) by decide,show ¬ 3 ≤ (0 : Nat) by decide,
      show ¬ 4 ≤ (0 : Nat) by decide,show ¬ 6 ≤ (0 : Nat) by decide,show ¬ 7 ≤ (0 : Nat) by decide,
      show ¬ 8 ≤ (0 : Nat) by decide,and_false,if_false,Nat.add_zero,Int.ofNat_zero,Int.add_zero]
    rw [← moving_front_seed _ (ruleChoice high)]
    exact moving_front_dead row 8 x z hole (by omega) (by omega)
  · have cert := checks d (by omega) fit
    by_cases right : z ≤ x
    · exact cert row origin z x hole right hi
    · rw [row_flip]
      change evolve (planarRule high) (ninthCutClock high d) (rowSeed origin (fun i => row (-i)))
        (-x,origin-ninthCutClock high d+d) = false
      exact cert (fun i => row (-i)) origin (-z) (-x)
        (by simpa only [Int.neg_neg] using hole) (by omega) (by omega)

theorem ninthCut_of_checks (high : Bool) (checks : NinthSeedChecks high 8)
    (row : Int → Bool) (origin z : Int) (hole : row z = false) :
    FrontCutBase high row origin z 8 (ninthCutClock high) := by
  apply ninthCut_of_readouts high _ row origin z hole
  intro d positive fit seed y center x dead lo hi
  obtain ⟨l,r,a,b,cert⟩ := checks d positive fit
  exact ninthCutCheck_read high d l r a b cert seed y center x dead lo hi

theorem ninthCut_blank_of_checks (high : Bool) (checks : NinthSeedChecks high 8)
    (row : Int → Bool) (origin z : Int) (hole : row z = false) (t : Nat)
    (late : ninthCutClock high 8 ≤ t) (d : Nat) (inside : d ≤ 8) :
    evolve (planarRule high) t (rowSeed origin row) (z,origin-t+d) = false :=
  frontCut_column high row origin z 8 (ninthCutClock high) (ninthCutClock_monotone high)
    (ninthCut_of_checks high checks row origin z hole) t late d inside

private theorem lifeNinth_checks : NinthSeedChecks false 8 := by
  intro d positive fit
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 by
    omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,_,_,ninth_life_d1_checked⟩
  · exact ⟨_,_,_,_,ninth_life_d2_checked⟩
  · exact ⟨_,_,_,_,ninth_life_d3_checked⟩
  · exact ⟨_,_,_,_,ninth_life_d4_checked⟩
  · exact ⟨_,_,_,_,ninth_life_d5_checked⟩
  · exact ⟨_,_,_,_,ninth_life_d6_checked⟩
  · exact ⟨_,_,_,_,ninth_life_d7_checked⟩
  · exact ⟨_,_,_,_,ninth_life_d8_checked⟩

theorem ninthLife_column_blank (row : Int → Bool) (origin z : Int) (hole : row z = false)
    (t : Nat) (late : 14 ≤ t) (d : Nat) (inside : d ≤ 8) :
    evolve life t (rowSeed origin row) (z,origin-t+d) = false :=
  ninthCut_blank_of_checks false lifeNinth_checks row origin z hole t late d inside

/-- The uniform ninth-line Life cutoff cannot be smaller than fourteen. -/
theorem ninth_life_uniform_cutoff_lower (clock : Nat)
    (cuts : ∀ (seed : Int → Bool) (age : Nat) (x : Int), clock ≤ age → seed x = false →
      evolve life age (rowSeed 0 seed) (x,8-(age : Int)) = false) :
    14 ≤ clock := by
  apply Nat.le_of_not_gt
  intro early
  have dark := cuts ninthLifeWitnessSeed 13 0 (by omega) ninth_life_hole_at_thirteen.1
  have coordinate : (8-((13 : Nat) : Int) : Int) = -5 := by decide
  rw [coordinate,ninth_life_hole_at_thirteen.2] at dark
  contradiction

end CVLab.PeriodicColumns
