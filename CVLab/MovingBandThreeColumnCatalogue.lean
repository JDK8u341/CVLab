import CVLab.Certificates.ThreeColumnSeams

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand
namespace ThreeColumnSeam

def catalogue (high : Bool) : List CatalogueEntry :=
  if high then highLifeCatalogue else lifeCatalogue

def rule (high : Bool) : Rule := if high then highLife else life

theorem supported (high : Bool) : rule high = life ∨ rule high = highLife := by
  cases high <;> simp [rule]

def profiles (high : Bool) : List (List Nat) := (catalogue high).map CatalogueEntry.profile

private def realizes (high below : Bool) (entry : CatalogueEntry) : Bool :=
  let pair : PairSeed := if below then ⟨entry.seed,entry.partner⟩ else ⟨entry.partner,entry.seed⟩
  halfProfile (rule high) below entry.seed == entry.profile && pair.isQuiet (rule high)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem catalogue_witnesses : ∀ high below : Bool, (catalogue high).all (realizes high below) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem catalogue_covers : ∀ high : Bool, ∀ bits : Fin 512,
    (profiles high).contains (halfProfile (rule high) false bits) = true := by
  decide +kernel

theorem catalogue_complete (high below : Bool) (bits : Fin 512) :
    halfProfile (rule high) below bits ∈ profiles high :=
  List.contains_iff_mem.mp (catalogue_covers high bits)

theorem profile_realizable (high below : Bool) (p : List Nat) (listed : p ∈ profiles high) :
    ∃ donor : MovingBand 2, donor.checkSeparator (rule high) 0 = true ∧
      halfProfile (rule high) below (sampleHalf donor below) = p := by
  obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp listed
  have check := List.all_eq_true.mp (catalogue_witnesses high below) entry mem
  let pair : PairSeed := if below then ⟨entry.seed,entry.partner⟩ else ⟨entry.partner,entry.seed⟩
  change (halfProfile (rule high) below entry.seed == entry.profile && pair.isQuiet (rule high)) = true at check
  have ⟨exactProfile,valid⟩ := Bool.and_eq_true_iff.mp check
  refine ⟨pair.donor,(PairSeed.quiet_exact (rule high) (supported high) pair).mp valid,?_⟩
  rw [PairSeed.sample_donor]
  have sample : (if below then pair.lower else pair.upper) = entry.seed := by cases below <;> rfl
  rw [sample]
  exact beq_iff_eq.mp exactProfile

end ThreeColumnSeam
end CVLab.CausalColumnSeam.ExteriorCut.MovingBand
