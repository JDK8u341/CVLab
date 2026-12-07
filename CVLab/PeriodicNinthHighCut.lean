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

/-- The two deepest slab checks are sufficient for the HighLife bound. -/
theorem ninthHigh_column_of_last_checks
    (lastBefore : ∃ l r a b, ninthCutCheck true 7 l r a b)
    (last : ∃ l r a b, ninthCutCheck true 8 l r a b)
    (row : Int → Bool) (origin z : Int) (hole : row z = false)
    (t : Nat) (late : 17 ≤ t) (d : Nat) (inside : d ≤ 8) :
    evolve highLife t (rowSeed origin row) (z,origin-t+d) = false := by
  apply ninthCut_blank_of_checks true _ row origin z hole t late d inside
  intro k positive fit
  by_cases top : k ≤ 6
  · exact highNinth_earlier_checks k positive top
  · rcases (show k = 7 ∨ k = 8 by omega) with rfl | rfl
    · exact lastBefore
    · exact last

end CVLab.PeriodicColumns
