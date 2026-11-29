import CVLab.RowLiftSeams

namespace CVLab

/-- Intervals with their first endpoint in the first block and their last in the last block. -/
def endpointIntervals (first middle last : Nat) : List OddInterval :=
  (rowIntervals (first + middle + last)).filter
    fun window => decide (window.start < first ∧ first + middle ≤ window.last)

theorem endpointIntervals_mem (first middle last : Nat) (window : OddInterval) :
    window ∈ endpointIntervals first middle last ↔
      window.start < first ∧ first + middle ≤ window.last ∧ window.last < first + middle + last := by
  simp only [endpointIntervals, List.mem_filter, rowIntervals_mem, decide_eq_true_eq]
  omega

theorem endpointIntervals_length (first middle last : Nat) :
    (endpointIntervals first middle last).length =
      first * (middle + last) / 2 - first * middle / 2 := by
  let short := fun window : OddInterval => decide (window.last < first + middle)
  let all := seamIntervals first (middle + last)
  have partition := List.length_eq_countP_add_countP short (l := all)
  simp only [List.countP_eq_length_filter, decide_not, Bool.decide_coe] at partition
  have included (window : OddInterval) : window ∈ all ↔
      window.last < first + middle + last ∧ window.start < first ∧ first ≤ window.last := by
    simp only [all, seamIntervals, List.mem_filter, rowIntervals_mem, decide_eq_true_eq]
    omega
  have within (window : OddInterval) : window ∈ all.filter short ↔ window ∈ seamIntervals first middle := by
    simp only [List.mem_filter, included, short, seamIntervals, rowIntervals_mem, decide_eq_true_eq]
    omega
  have across (window : OddInterval) :
      window ∈ all.filter (fun w => !short w) ↔ window ∈ endpointIntervals first middle last := by
    simp only [List.mem_filter, included, short, Bool.not_eq_true', decide_eq_false_iff_not, endpointIntervals_mem]
    omega
  have distinct : all.Nodup := (rowIntervals_nodup _).filter _
  have firstCount : (all.filter short).length = (seamIntervals first middle).length :=
    Nat.le_antisymm
      (nodup_length_of_subset _ _ (distinct.filter _) (fun window member => (within window).mp member))
      (nodup_length_of_subset _ _ ((rowIntervals_nodup _).filter _) (fun window member => (within window).mpr member))
  have lastCount : (all.filter (fun w => !short w)).length = (endpointIntervals first middle last).length :=
    Nat.le_antisymm
      (nodup_length_of_subset _ _ (distinct.filter _) (fun window member => (across window).mp member))
      (nodup_length_of_subset _ _ ((rowIntervals_nodup _).filter _) (fun window member => (across window).mpr member))
  have count : all.length = first * (middle + last) / 2 := seamIntervals_length _ _
  have sumCount : first * (middle + last) / 2 =
      first * middle / 2 + (endpointIntervals first middle last).length := calc
    _ = all.length := count.symm
    _ = (all.filter short).length + (all.filter (fun w => !short w)).length := partition
    _ = _ := by rw [firstCount, lastCount, seamIntervals_length]
  exact (Nat.sub_eq_of_eq_add (by rw [sumCount, Nat.add_comm])).symm

theorem endpointIntervals_independent (first middle last : Nat) (flags : List Bool)
    (lengths : flags.length = (endpointIntervals first middle last).length) (nonzero : true ∈ flags) :
    ∃ state : RowState (first + middle + last),
      intervalCombination state (endpointIntervals first middle last) flags = true :=
  rowIntervalSubbasis_independent _ _ flags List.filter_sublist lengths nonzero

theorem single_column_endpoints_parity (middle : Nat) :
    (endpointIntervals 1 middle 1).length = middle % 2 := by
  rw [endpointIntervals_length, Nat.one_mul, Nat.one_mul]
  omega

/-- The same endpoint groups inside a larger row are translated by the prefix width. -/
theorem shifted_endpointIntervals_mem (offset first middle last suffix : Nat) (window : OddInterval) :
    window ∈ (endpointIntervals first middle last).map (shiftInterval offset) ↔
      offset ≤ window.start ∧ window.start < offset + first ∧
      offset + first + middle ≤ window.last ∧ window.last < offset + first + middle + last ∧
      window ∈ rowIntervals (offset + first + middle + last + suffix) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨localWindow, present, rfl⟩
    have bounds := (endpointIntervals_mem _ _ _ _).mp present
    simp only [shiftInterval, OddInterval.last, rowIntervals_mem] at bounds ⊢
    omega
  · rintro ⟨starts, firstBound, lastStart, lastBound, _⟩
    let localWindow : OddInterval := ⟨window.start - offset, window.radius⟩
    have same : shiftInterval offset localWindow = window := by
      have shift : window.start - offset + offset = window.start := by omega
      cases window
      simp [localWindow, shiftInterval, shift]
    refine ⟨localWindow, (endpointIntervals_mem _ _ _ _).mpr ?_, same⟩
    simp only [localWindow, OddInterval.last] at *
    omega

end CVLab
