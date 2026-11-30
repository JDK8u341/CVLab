import CVLab.RankDimension
import CVLab.ThinArmUnclamped

namespace CVLab

def freeRowTimeObservation (rule : Rule) (width time : Nat) : Observation (Fin (2^width)) :=
  fun mask => evolve rule time (finitePattern (freeRowCells width mask.val)) (0,0)

/-- Times one and four have redundant observations. -/
def freeRowIndependentTimes (horizon : Nat) : List Nat := [0,2,3] ++ List.range' 5 (horizon-4)

def freeRowReducedFeatures (rule : Rule) (width horizon : Nat) : List Nat :=
  (freeRowIndependentTimes horizon).map fun time => tabulate (freeRowTimeObservation rule width time)

theorem freeRowReducedFeatures_size (rule : Rule) (width horizon : Nat) (enough : 4 ≤ horizon) :
    (freeRowReducedFeatures rule width horizon).length = horizon - 1 := by
  simp only [freeRowReducedFeatures, freeRowIndependentTimes, List.length_map, List.length_append,
    List.length_cons, List.length_nil, List.length_range']
  omega

/-- Every time coordinate through the given horizon has an exact GF(2) linear readout from
    the retained times, for every width. -/
theorem freeRowReducedFeatures_read (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width horizon time : Nat) (covered : time ≤ horizon) :
    rowSpan (2^width) (freeRowReducedFeatures rule width horizon) (freeRowTimeObservation rule width time) := by
  have pick (i : Nat) (member : i ∈ freeRowIndependentTimes horizon) :
      rowSpan (2^width) (freeRowReducedFeatures rule width horizon) (freeRowTimeObservation rule width i) := by
    refine .generator ⟨tabulate (freeRowTimeObservation rule width i), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨i, member, rfl⟩
    · exact (tabulate_observation _).symm
  by_cases one : time = 1
  · subst time
    have always : freeRowTimeObservation rule width 1 = zeroObservation := by
      funext mask
      exact (freeRow_temporalRelations rule supported mask.isLt).1
    rw [always]
    exact .zero
  · by_cases four : time = 4
    · subst time
      have same : freeRowTimeObservation rule width 4 = freeRowTimeObservation rule width 2 := by
        funext mask
        exact (freeRow_temporalRelations rule supported mask.isLt).2.symm
      rw [same]
      exact pick 2 (by simp [freeRowIndependentTimes])
    · apply pick
      by_cases early : time < 5
      · have choices : time = 0 ∨ time = 2 ∨ time = 3 := by omega
        rcases choices with rfl | rfl | rfl <;> simp [freeRowIndependentTimes]
      · apply List.mem_append_right
        exact List.mem_range'_1.mpr ⟨by omega, by omega⟩

/-- Any independent readout of these observations has dimension at most \(T-1\) through time
    \(T\ge4\), uniformly in the arm length. -/
theorem freeRow_rank_upper (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width horizon : Nat) (enough : 4 ≤ horizon) (basis : List PivotRow)
    (triangles : triangular (2^width) basis = true)
    (fromTimes : ∀ row ∈ basis, BoolSpan
      (fun f => ∃ time ≤ horizon, f = freeRowTimeObservation rule width time)
      (rowObservation (2^width) row.row)) : basis.length ≤ horizon - 1 := by
  rw [← freeRowReducedFeatures_size rule width horizon enough]
  apply rank_le_linear_features _ basis _ triangles
  have reduce {f : Observation (Fin (2^width))}
      (span : BoolSpan (fun g => ∃ time ≤ horizon, g = freeRowTimeObservation rule width time) f) :
      rowSpan (2^width) (freeRowReducedFeatures rule width horizon) f := by
    induction span with
    | zero => exact .zero
    | generator gen =>
      obtain ⟨time, inside, rfl⟩ := gen
      exact freeRowReducedFeatures_read rule supported width horizon time inside
    | add _ _ left right => exact .add left right
  exact fun row listed => reduce (fromTimes row listed)

end CVLab
