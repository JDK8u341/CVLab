import CVLab.HighLifeEdgeDegree
import CVLab.HighLifeReflectedCoefficients

namespace CVLab.UniformRows.PackedParity

open BooleanInteraction

private def mixedSelector (i : Fin (2*18+1)) : Option (Fin 35) :=
  if nonblank : i.val = 0 || i.val == 35 then none
  else if i.val = 1 then some 0
  else if last : i.val = 36 then some 1
  else some ⟨i.val,by
    have fits := i.isLt
    have no35 : i.val ≠ 35 := fun at35 => nonblank (by simp [at35])
    omega⟩

private theorem mixedSelector_assignment (seed : Nat) :
    assignment mixedSelector seed = mixedInput 16 seed := by
  funext i
  simp only [assignment,mixedSelector,mixedInput]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

private theorem mixedSelector_batches :
    certificate 18 35 mixedSelector = crossBatches 7 9 := by
  rw [certificate_semantics,crossBatches_exact,crossCoreParity_window]
  apply seedParity_congr
  intro seed _
  rw [mixedSelector_assignment]

private theorem reflected_mixedSelector :
    certificate 18 35 (fun i => mixedSelector i.rev) = certificate 18 35 mixedSelector := by
  rw [certificate_semantics,certificate_semantics]
  apply seedParity_congr
  intro seed _
  unfold windowReadout
  change replay true 18 (fromWindow 18 (fun i => assignment mixedSelector seed i.rev)) 0 =
    replay true 18 (fromWindow 18 (assignment mixedSelector seed)) 0
  rw [fromWindow_reflect,replay_reflect]
  rfl

private def mixedSite (slot : Fin 35) : Fin (2*18+1) :=
  ⟨if slot.val = 0 then 1 else if slot.val = 1 then 36 else slot.val,by
    have fits := slot.isLt
    split <;> (try split) <;> omega⟩

private theorem mixed_reached (slot : Fin 35) : ∃ i, mixedSelector i = some slot :=
  ⟨mixedSite slot,(by decide +kernel : ∀ s : Fin 35, mixedSelector (mixedSite s) = some s) slot⟩

private theorem mixed_unique :
    ∀ i j slot, mixedSelector i = some slot → mixedSelector j = some slot → i = j := by
  have inverse : ∀ i : Fin (2*18+1),
      (mixedSelector i).elim true (fun slot => decide (mixedSite slot = i)) = true := by decide +kernel
  intro i j slot left right
  have a : mixedSite slot = i := by simpa [left] using inverse i
  have b : mixedSite slot = j := by simpa [right] using inverse j
  exact a.symm.trans b

private theorem mixed_counts :
    certificate 18 35 mixedSelector =
      decide ((acceptingInputs (acceptsWithZeros mixedSelector)).length % 2 = 1) :=
  independent_certificate mixedSelector mixed_reached mixed_unique

private theorem reflected_mixed_counts :
    certificate 18 35 (fun i => mixedSelector i.rev) =
      decide ((acceptingInputs (acceptsWithZeros (fun i => mixedSelector i.rev))).length % 2 = 1) := by
  apply independent_certificate
  · intro slot
    obtain ⟨i,selected⟩ := mixed_reached slot
    exact ⟨i.rev,by simpa only [Fin.rev_rev] using selected⟩
  · intro i j slot a b
    simpa only [Fin.rev_rev] using congrArg Fin.rev (mixed_unique i.rev j.rev slot a b)

private theorem twoBlank_reached {n : Nat} (lo hi : Fin n) (order : lo.val < hi.val)
    (slot : Fin (n-2)) : ∃ i, twoBlank lo hi order i = some slot := by
  let i := keptSlot lo hi order slot
  have apart : i ≠ lo ∧ i ≠ hi := by
    suffices i.val ≠ lo.val ∧ i.val ≠ hi.val from
      ⟨fun eq => this.1 (congrArg Fin.val eq),fun eq => this.2 (congrArg Fin.val eq)⟩
    simp only [i,keptSlot,Fin.val_mk]
    split <;> (try split) <;> omega
  refine ⟨i,?_⟩
  simp only [twoBlank,dif_pos apart,Option.some.injEq]
  apply Fin.ext
  simp only [i,keptSlot,Fin.val_mk]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem twoBlank_unique {n : Nat} (lo hi : Fin n) (order : lo.val < hi.val)
    (i j : Fin n) (slot : Fin (n-2))
    (a : twoBlank lo hi order i = some slot) (b : twoBlank lo hi order j = some slot) : i = j := by
  have inverse (k : Fin n) (selected : twoBlank lo hi order k = some slot) : keptSlot lo hi order slot = k := by
    have apart : k ≠ lo ∧ k ≠ hi := by
      by_cases valid : k ≠ lo ∧ k ≠ hi
      · exact valid
      · simp [twoBlank,valid] at selected
    have vLo : k.val ≠ lo.val := fun eq => apart.1 (Fin.ext eq)
    have vHi : k.val ≠ hi.val := fun eq => apart.2 (Fin.ext eq)
    simp only [twoBlank,dif_pos apart,Option.some.injEq] at selected
    rw [← selected]
    apply Fin.ext
    simp only [keptSlot,Fin.val_mk]
    split <;> (try split) <;> (try split) <;> (try split) <;> omega
  exact (inverse i a).symm.trans (inverse j b)

private theorem twoBlank_omits {n : Nat} (lo hi : Fin n) (order : lo.val < hi.val) (i : Fin n) :
    twoBlank lo hi order i = none ↔ i = lo ∨ i = hi := by
  by_cases low : i = lo <;> by_cases high : i = hi <;> simp [twoBlank,low,high]

private theorem candidate_matches {d : Nat} (lo hi : Fin (2*18+1)) (order : lo.val < hi.val)
    (p : Fin (2*18+1) → Option (Fin d))
    (same : ∀ i, (i = lo ∨ i = hi) ↔ p i = none)
    (odd : certificate 18 d p =
      decide ((acceptingInputs (acceptsWithZeros p)).length % 2 = 1)) :
    degreeCandidateParity lo hi order = certificate 18 d p := by
  unfold degreeCandidateParity
  rw [independent_certificate _ (twoBlank_reached lo hi order) (twoBlank_unique lo hi order),
    odd,accepts_same_zeros _ _ (fun i => (twoBlank_omits lo hi order i).trans (same i))]

/-- A single non-symmetric calculation, combined with the reflected
    coefficients, certifies the exact degree at generation 18. -/
theorem generation18_degree_of_batches (even : crossBatches 7 9 = false) :
    ExactDegree 34 (windowReadout true 18) := by
  refine ⟨degree_of_zero_candidates 18 (by decide) ?_,generation18_degree_at_least_34⟩
  intro i j west east order
  have groups (lo hi : Fin (2*18+1)) : lo.val = hi.val → lo = hi := Fin.ext
  have left : i = 0 ∨ i = 1 := west.imp (groups i 0) (groups i 1)
  have right : j = 36 ∨ j = 35 := east.imp (groups j 36) (groups j 35)
  rcases left with rfl | rfl <;> rcases right with rfl | rfl
  · have same := candidate_matches 0 36 order (distanceCodec 18 [18]).select
      (by decide +kernel) (symmetric_certificate (distanceCodec 18 [18]))
    exact same.trans generation18_coefficients.1
  · have same := candidate_matches 0 35 order mixedSelector (by decide +kernel) mixed_counts
    exact same.trans (mixedSelector_batches.trans even)
  · have same := candidate_matches 1 36 order (fun i => mixedSelector i.rev)
      (by decide +kernel) reflected_mixed_counts
    exact same.trans (reflected_mixedSelector.trans (mixedSelector_batches.trans even))
  · have same := candidate_matches 1 35 order (distanceCodec 18 [17]).select
      (by decide +kernel) (symmetric_certificate (distanceCodec 18 [17]))
    exact same.trans generation18_coefficients.2.1

end CVLab.UniformRows.PackedParity
