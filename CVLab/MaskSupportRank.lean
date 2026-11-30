import CVLab.MaskSupportTests
import CVLab.ObservationPivots

namespace CVLab

theorem MaskSubset.le {a b : Nat} (included : MaskSubset a b) : a ≤ b := by
  have bounded : a &&& b ≤ b := Nat.and_le_right
  rwa [(maskSubset_iff_and _ _).mp included] at bounded

/-- Illegal inputs are assigned zero so that the observation has an ordinary
    finite truth table. Any bound strictly above the legal mask is sufficient. -/
def maskPoolObservation {states : Nat} (allowed support : Nat) : Observation (Fin states) :=
  fun pool => (pool.val &&& allowed == pool.val) && (pool.val &&& support != 0)

theorem maskPoolObservation_read {states allowed support : Nat} (pool : Fin states)
    (legal : MaskSubset pool.val allowed) :
    maskPoolObservation allowed support pool = decide (MaskHits pool.val support) := by
  have guard := (maskSubset_iff_and _ _).mp legal
  apply Bool.eq_iff_iff.mpr
  simp [maskPoolObservation,MaskHits,guard]

def maskPoolRankSamples {states : Nat} (allowed : Nat) (fits : allowed < states) (support : Nat) :
    List (Fin states) :=
  [⟨maskDifference allowed support,Nat.lt_of_le_of_lt (maskDifference_subset _ _).le fits⟩,⟨allowed,fits⟩]

/-- Parity of two legal readings is an inclusion test. -/
theorem maskPoolRankSamples_read {states allowed earlier later : Nat}
    (fits : allowed < states) (inside : MaskSubset later allowed) (nonzero : later ≠ 0) :
    observationParity (maskPoolRankSamples allowed fits earlier) (maskPoolObservation allowed later) =
      decide (MaskSubset later earlier) := by
  have all : MaskHits allowed later := by
    have andEq := (maskSubset_iff_and _ _).mp inside
    simpa [MaskHits,Nat.and_comm allowed later,andEq] using nonzero
  let outside : Fin states :=
    ⟨maskDifference allowed earlier,Nat.lt_of_le_of_lt (maskDifference_subset _ _).le fits⟩
  let full : Fin states := ⟨allowed,fits⟩
  change Bool.xor (maskPoolObservation allowed later outside)
    (Bool.xor (maskPoolObservation allowed later full) false) = _
  rw [maskPoolObservation_read outside (maskDifference_subset _ _),
    maskPoolObservation_read full (fun _ h => h),decide_eq_true all]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.xor_false,Bool.xor_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  exact maskDifference_misses_iff inside

/-- Every distinct nonempty support gives an independent GF(2) reading on
    arbitrary legal input pools. A finite catalogue need not be complete to
    certify this lower bound. -/
theorem maskPoolRank_lower {states : Nat} (allowed : Nat) (fits : allowed < states) (catalogue : List Nat)
    (ordered : catalogue.Pairwise (· < ·))
    (legal : ∀ support ∈ catalogue, MaskSubset support allowed)
    (nonzero : ∀ support ∈ catalogue, support ≠ 0)
    (features : List Nat)
    (spans : ∀ support ∈ catalogue, rowSpan states features (maskPoolObservation allowed support)) :
    catalogue.length ≤ features.length := by
  apply rank_le_parity_sample_features catalogue (maskPoolRankSamples allowed fits)
    (maskPoolObservation allowed) ?_ ?_ features spans
  · intro support listed
    rw [maskPoolRankSamples_read fits (legal support listed) (nonzero support listed)]
    exact decide_eq_true (show MaskSubset support support from fun _ h => h)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj before
    have listed := List.getElem_mem hj
    rw [maskPoolRankSamples_read fits (legal _ listed) (nonzero _ listed)]
    apply decide_eq_false
    exact fun subset => (Nat.not_le_of_gt (List.pairwise_iff_getElem.mp ordered i j hi hj before)) subset.le

/-- A complete catalogue computes the exact minimum number of features for
    all continuation readings, even when nonlinear support tests have a
    smaller union basis. -/
theorem maskPoolRank_exact {Label : Type} {states : Nat} (allowed : Nat) (fits : allowed < states)
    (support : List Label → Nat) (catalogue : List Nat) (ordered : catalogue.Pairwise (· < ·))
    (legal : ∀ word, MaskSubset (support word) allowed)
    (exactCatalogue : ∀ mask, mask ∈ catalogue ↔ mask ≠ 0 ∧ ∃ word, support word = mask) :
    (∃ features : List Nat, features.length = catalogue.length ∧
      ∀ word, rowSpan states features (maskPoolObservation allowed (support word))) ∧
    ∀ features : List Nat, (∀ word, rowSpan states features (maskPoolObservation allowed (support word))) →
      catalogue.length ≤ features.length := by
  constructor
  · refine ⟨catalogue.map fun mask => tabulate (maskPoolObservation (states := states) allowed mask),
      List.length_map _,?_⟩
    intro word
    by_cases gone : support word = 0
    · have zero : maskPoolObservation (states := states) allowed (support word) = zeroObservation := by
        funext state
        simp [maskPoolObservation,zeroObservation,gone]
      rw [zero]
      exact .zero
    · exact .generator ⟨_,List.mem_map.mpr ⟨_,(exactCatalogue _).mpr ⟨gone,word,rfl⟩,rfl⟩,
        (tabulate_observation _).symm⟩
  · intro features reads
    refine maskPoolRank_lower allowed fits catalogue ordered ?_ ?_ features ?_
    · intro mask listed
      obtain ⟨_,word,rfl⟩ := (exactCatalogue mask).mp listed
      exact legal word
    · exact fun mask listed => ((exactCatalogue mask).mp listed).1
    · intro mask listed
      obtain ⟨_,word,rfl⟩ := (exactCatalogue mask).mp listed
      exact reads word

end CVLab
