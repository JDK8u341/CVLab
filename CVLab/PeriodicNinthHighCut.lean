import CVLab.PeriodicNinthSeam
import CVLab.Certificates.NinthOuterHighLife
import CVLab.Certificates.NinthInnerHighLife

namespace CVLab.PeriodicColumns

private theorem highNinth_earlier_checks : NinthSeedChecks true 6 := by
  intro d positive fit
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 by
    omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,_,_,ninth_high_d1_checked⟩
  · exact ⟨_,_,_,_,ninth_high_d2_checked⟩
  · exact ⟨_,_,_,_,ninth_high_d3_checked⟩
  · exact ⟨_,_,_,_,ninth_high_d4_checked⟩
  · exact ⟨_,_,_,_,ninth_high_d5_checked⟩
  · exact ⟨_,_,_,_,ninth_high_d6_checked⟩

private theorem highNinth_before_last_checks
    (lastBefore : ∃ l r a b, ninthCutCheck true 7 l r a b) : NinthSeedChecks true 7 := by
  intro d positive fit
  by_cases top : d ≤ 6
  · exact highNinth_earlier_checks d positive top
  · have atSeven : d = 7 := by omega
    simpa only [atSeven] using lastBefore

/-- The two deepest slab checks are sufficient for the HighLife bound. -/
theorem ninthHigh_column_of_last_checks
    (lastBefore : ∃ l r a b, ninthCutCheck true 7 l r a b)
    (last : ∃ l r a b, ninthCutCheck true 8 l r a b)
    (row : Int → Bool) (origin z : Int) (hole : row z = false)
    (t : Nat) (late : 17 ≤ t) (d : Nat) (inside : d ≤ 8) :
    evolve highLife t (rowSeed origin row) (z,origin-t+d) = false := by
  apply ninthCut_blank_of_checks true _ row origin z hole t late d inside
  intro k positive fit
  by_cases earlier : k < 8
  · exact highNinth_before_last_checks lastBefore k positive (by omega)
  · have atEight : k = 8 := by omega
    simpa only [atEight] using last

/-- The centered slab of the final layer only needs one triangle of rank blocks. -/
theorem ninthHigh_column_of_ordered_last_check
    (lastBefore : ∃ l r a b, ninthCutCheck true 7 l r a b) (bits blocks : Nat)
    (room : gapCount .clear 15 ≤ blocks*2^bits)
    (last : ∀ a < blocks, ∀ b < blocks, a ≤ b →
      gapSlabOrientedBlock true (ninthCutSlab true 8) true bits bits a b = 0)
    (row : Int → Bool) (origin z : Int) (hole : row z = false)
    (t : Nat) (late : 17 ≤ t) (d : Nat) (inside : d ≤ 8) :
    evolve highLife t (rowSeed origin row) (z,origin-t+d) = false := by
  apply frontCut_column true row origin z 8 (ninthCutClock true) (ninthCutClock_monotone true)
    _ t late d inside
  apply ninthCut_of_readouts true _ row origin z hole
  intro k positive fit seed y center x dead lo hi
  by_cases earlier : k < 8
  · obtain ⟨l,r,a,b,cert⟩ := highNinth_before_last_checks lastBefore k positive (by omega)
    exact ninthCutCheck_read true k l r a b cert seed y center x dead lo hi
  · have atEight : k = 8 := by omega
    subst k
    have atCenter : x = center := by simp only [Nat.sub_self,Int.ofNat_zero,Int.add_zero] at hi; omega
    subst x
    exact gapSlabOriented_center_sound true (ninthCutSlab true 8) rfl rfl bits blocks room last
      seed y center dead

end CVLab.PeriodicColumns
