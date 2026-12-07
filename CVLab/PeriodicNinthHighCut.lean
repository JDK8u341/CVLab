import CVLab.PeriodicNinthSeam
import CVLab.PeriodicEighthSeam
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

private theorem ninthHigh_column_from_last_readout
    (lastBefore : NinthSeedReadout true 7) (bits blocks : Nat)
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
  by_cases earlier : k ≤ 6
  · obtain ⟨l,r,a,b,cert⟩ := highNinth_earlier_checks k positive earlier
    exact ninthCutCheck_read true k l r a b cert seed y center x dead lo hi
  · rcases (show k = 7 ∨ k = 8 by omega) with rfl | rfl
    · exact lastBefore seed y center x dead lo hi
    · have atCenter : x = center := by simp only [Nat.sub_self,Int.ofNat_zero,Int.add_zero] at hi; omega
      subst x
      exact gapSlabOriented_center_sound true (ninthCutSlab true 8) rfl rfl bits blocks room last
        seed y center dead

/-- The centered slab of the final layer only needs one triangle of rank blocks. -/
theorem ninthHigh_column_of_ordered_last_check
    (lastBefore : ∃ l r a b, ninthCutCheck true 7 l r a b) (bits blocks : Nat)
    (room : gapCount .clear 15 ≤ blocks*2^bits)
    (last : ∀ a < blocks, ∀ b < blocks, a ≤ b →
      gapSlabOrientedBlock true (ninthCutSlab true 8) true bits bits a b = 0)
    (row : Int → Bool) (origin z : Int) (hole : row z = false)
    (t : Nat) (late : 17 ≤ t) (d : Nat) (inside : d ≤ 8) :
    evolve highLife t (rowSeed origin row) (z,origin-t+d) = false := by
  obtain ⟨l,r,a,b,cert⟩ := lastBefore
  exact ninthHigh_column_from_last_readout (ninthCutCheck_read true 7 l r a b cert)
    bits blocks room last row origin z hole t late d inside

/-- The previous layer only needs a new check at `z+1`. Its center
already follows from the sharp eighth-line separator at age fifteen. -/
def ninthHighNeighborSlab : GapLayerSlab := ⟨15,13,15,1,7,by decide⟩

def ninthHighNeighborCheck (l r a b : Nat) : Prop :=
  gapCount .clear 13 ≤ a*2^l ∧ gapCount .clear 15 ≤ b*2^r ∧
  ∀ i < a, ∀ j < b, gapSlabBlock true ninthHighNeighborSlab l r i j = 0

private theorem ninthHighNeighbor_read (l r a b : Nat)
    (neighbor : ninthHighNeighborCheck l r a b) : NinthSeedReadout true 7 := by
  intro row origin z x hole lo hi
  change x ≤ z+1 at hi
  rcases (show x = z ∨ x = z+1 by omega) with here | beside
  · rw [here]
    change evolve highLife 16 (rowSeed origin row) (z,origin-16+7) = false
    exact (eighth_exact highLife (.inr rfl) row origin 16 z).symm.trans
      (eighth_hole_settled true row z hole 16 (by decide))
  · rw [beside]
    change evolve highLife 16 (rowSeed origin row) (z+1,origin-16+7) = false
    have place : z-(ninthHighNeighborSlab.left : Int)-1 = z+1-ninthHighNeighborSlab.time := by
      change z-(13 : Int)-1 = z+1-15
      omega
    have blank := gapSlabBlock_sound true ninthHighNeighborSlab l r a b
      neighbor.1 neighbor.2.1 neighbor.2.2 row origin z (z+1) hole place ⟨0,by decide⟩
    simpa only [Int.ofNat_zero,Int.add_zero] using blank

theorem ninthHigh_column_of_neighbor_and_ordered_last_check
    (lastBefore : ∃ l r a b, ninthHighNeighborCheck l r a b) (bits blocks : Nat)
    (room : gapCount .clear 15 ≤ blocks*2^bits)
    (last : ∀ a < blocks, ∀ b < blocks, a ≤ b →
      gapSlabOrientedBlock true (ninthCutSlab true 8) true bits bits a b = 0)
    (row : Int → Bool) (origin z : Int) (hole : row z = false)
    (t : Nat) (late : 17 ≤ t) (d : Nat) (inside : d ≤ 8) :
    evolve highLife t (rowSeed origin row) (z,origin-t+d) = false := by
  obtain ⟨l,r,a,b,cert⟩ := lastBefore
  exact ninthHigh_column_from_last_readout (ninthHighNeighbor_read l r a b cert)
    bits blocks room last row origin z hole t late d inside

end CVLab.PeriodicColumns
