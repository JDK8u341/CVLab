import CVLab.RankDimension
import CVLab.PackedEndpoint

namespace CVLab

open BoundaryMachine

/-- Sample a word language on concatenations of a finite family of prefixes and one suffix. -/
def cutObservation {Symbol : Type} {width : Nat} (language : List Symbol → Bool)
    (prefixes : Fin width → List Symbol) (suffix : List Symbol) : Observation (Fin width) :=
  fun i => language (prefixes i ++ suffix)

def cutObservationRow {Symbol : Type} {width : Nat} (language : List Symbol → Bool)
    (prefixes : Fin width → List Symbol) (suffix : List Symbol) : Nat :=
  packedEndpointBoundary width (cutObservation language prefixes suffix)

theorem cutObservationRow_exact {Symbol : Type} {width : Nat} (language : List Symbol → Bool)
    (prefixes : Fin width → List Symbol) (suffix : List Symbol) :
    rowObservation width (cutObservationRow language prefixes suffix) = cutObservation language prefixes suffix := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [cutObservationRow, rowObservation, packedEndpointBoundary_member]
  constructor
  · rintro ⟨j,value,holds⟩
    exact Fin.ext value ▸ holds
  · intro holds
    exact ⟨i,rfl,holds⟩

/-- A triangular certificate from cut queries supplies a lower bound on GF(2) readout width.
The feature encoder on prefixes is free to be nonlinear. -/
theorem cutRank_le_linearReadout {Symbol : Type} {width : Nat} (language : List Symbol → Bool)
    (prefixes : Fin width → List Symbol) (suffixes : List (List Symbol))
    (basis : List PivotRow) (features : List Nat)
    (rankChecked : verifyBasis width (suffixes.map (cutObservationRow language prefixes)) basis = true)
    (reads : ∀ suffix ∈ suffixes, rowSpan width features (cutObservation language prefixes suffix)) :
    basis.length ≤ features.length := by
  have triangularChecked := rankChecked
  simp only [verifyBasis, Bool.and_eq_true] at triangularChecked
  apply rank_le_linear_features width basis features triangularChecked.1.1
  intro row present
  refine rowSpan_trans (xs := suffixes.map (cutObservationRow language prefixes)) ?_ ?_
  · intro packed listed
    obtain ⟨suffix,found,rfl⟩ := List.mem_map.mp listed
    rw [cutObservationRow_exact]
    exact reads suffix found
  · apply (verifyBasis_span rankChecked _).mpr
    exact .generator ⟨row.row,List.mem_map.mpr ⟨row,present,rfl⟩,rfl⟩

end CVLab
