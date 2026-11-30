import CVLab.Certificates.FreeRowRank24
import CVLab.FreeRowLifting
import CVLab.PackedFreeRow

namespace CVLab

private def certificateArrays (rule : Rule) : Array (Fin 2048) × Array Nat × List PivotRow :=
  if rule false 6 then ⟨freeRowRankHighLifeSeeds, freeRowRankHighLifeTraces, freeRowRankHighLifeBasis⟩
  else ⟨freeRowRankLifeSeeds, freeRowRankLifeTraces, freeRowRankLifeBasis⟩

private def sampleSeed (rule : Rule) (index : Fin 23) : Fin 2048 :=
  (certificateArrays rule).1[index.val]?.getD 0

private def sampleTrace (rule : Rule) (index : Fin 23) : Nat :=
  (certificateArrays rule).2.1[index.val]?.getD 0

private def sampleTime (rule : Rule) (time : Nat) : Observation (Fin 23) :=
  fun index => (sampleTrace rule index).testBit time

private def timeRows (rule : Rule) : List Nat :=
  (List.range 25).map fun time => tabulate (sampleTime rule time)

set_option maxRecDepth 35000 in
private theorem rankCertificate_valid (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (certificateArrays rule).2.2.length = 23 ∧ verifyBasis 23 (timeRows rule) (certificateArrays rule).2.2 = true := by
  rcases supported with rfl | rfl <;> decide

private def sampleReplayPass (rule : Rule) (raw : Nat) : Bool :=
  if inside : raw < 23 then
    let index : Fin 23 := ⟨raw, inside⟩
    packedFreeRowTrace rule 24 (sampleSeed rule index).val == sampleTrace rule index
  else true

private abbrev sampleReplayBlock (rule : Rule) (start : Nat) : Prop :=
  (List.range' start 4).all (sampleReplayPass rule) = true

set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

private theorem lifeReplay0 : sampleReplayBlock life 0 := by
  decide +kernel

private theorem lifeReplay4 : sampleReplayBlock life 4 := by
  decide +kernel

private theorem lifeReplay8 : sampleReplayBlock life 8 := by
  decide +kernel

private theorem lifeReplay12 : sampleReplayBlock life 12 := by
  decide +kernel

private theorem lifeReplay16 : sampleReplayBlock life 16 := by
  decide +kernel

private theorem lifeReplay20 : sampleReplayBlock life 20 := by
  decide +kernel

private theorem highLifeReplay0 : sampleReplayBlock highLife 0 := by
  decide +kernel

private theorem highLifeReplay4 : sampleReplayBlock highLife 4 := by
  decide +kernel

private theorem highLifeReplay8 : sampleReplayBlock highLife 8 := by
  decide +kernel

private theorem highLifeReplay12 : sampleReplayBlock highLife 12 := by
  decide +kernel

private theorem highLifeReplay16 : sampleReplayBlock highLife 16 := by
  decide +kernel

private theorem highLifeReplay20 : sampleReplayBlock highLife 20 := by
  decide +kernel

private theorem sampleReplayBlocks (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (block : Fin 6) : sampleReplayBlock rule (4 * block.val) := by
  have choice : block = 0 ∨ block = 1 ∨ block = 2 ∨ block = 3 ∨ block = 4 ∨ block = 5 :=
    (by decide : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) block
  rcases supported with rfl | rfl
  · rcases choice with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lifeReplay0
    · exact lifeReplay4
    · exact lifeReplay8
    · exact lifeReplay12
    · exact lifeReplay16
    · exact lifeReplay20
  · rcases choice with rfl | rfl | rfl | rfl | rfl | rfl
    · exact highLifeReplay0
    · exact highLifeReplay4
    · exact highLifeReplay8
    · exact highLifeReplay12
    · exact highLifeReplay16
    · exact highLifeReplay20

private theorem traceCertificate_valid (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (index : Fin 23) :
    packedFreeRowTrace rule 24 (sampleSeed rule index).val = sampleTrace rule index := by
  let block : Fin 6 := ⟨index.val / 4, by have := index.isLt; omega⟩
  have contains : index.val ∈ List.range' (4 * block.val) 4 :=
    List.mem_range'_1.mpr (by dsimp [block]; omega)
  have passed := List.all_eq_true.mp (sampleReplayBlocks rule supported block) index.val contains
  exact beq_iff_eq.mp (by simpa only [sampleReplayPass, dif_pos index.isLt, Fin.eta] using passed)

private def relaxSeed {width : Nat} (enough : 11 ≤ width) (rule : Rule) (index : Fin 23) : Fin (2^width) :=
  ⟨(sampleSeed rule index).val, Nat.lt_of_lt_of_le (sampleSeed rule index).isLt
    (Nat.pow_le_pow_right (by decide : 0 < 2) enough)⟩

private theorem restrict_rowSpan {domain samples : Nat} (select : Fin samples → Fin domain)
    {features : List Nat} {f : Observation (Fin domain)} (member : rowSpan domain features f) :
    rowSpan samples (features.map fun column => tabulate (rowObservation domain column ∘ select)) (f ∘ select) := by
  induction member with
  | zero => exact .zero
  | generator seed =>
    obtain ⟨column, included, rfl⟩ := seed
    refine .generator ⟨tabulate (rowObservation domain column ∘ select), List.mem_map.mpr ⟨_,included,rfl⟩, ?_⟩
    exact (tabulate_observation _).symm
  | add _ _ left right => exact .add left right

/-- By time 24, 23 features are necessary for the root coordinates of rows at least 11 sites wide.
    The lower bound uses 23 concrete initial patterns and exact packed planar replay. -/
theorem freeRow_rank24_lower (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {width : Nat} (enough : 11 ≤ width) (features : List Nat)
    (reads : ∀ time ≤ 24, rowSpan (2^width) features (freeRowTimeObservation rule width time)) :
    23 ≤ features.length := by
  let select := relaxSeed enough rule
  let basis := (certificateArrays rule).2.2
  obtain ⟨size, certified⟩ := rankCertificate_valid rule supported
  have triangle : triangular 23 basis = true := by
    simp only [verifyBasis, Bool.and_eq_true_iff] at certified
    exact certified.1.1
  rw [← size, ← List.length_map (f := fun column => tabulate (rowObservation (2^width) column ∘ select))]
  apply rank_le_linear_features 23 basis _ triangle
  intro row seen
  have generated : rowSpan 23 (timeRows rule) (rowObservation 23 row.row) :=
    (verifyBasis_span certified _).mpr (.generator ⟨row.row, List.mem_map.mpr ⟨row, seen, rfl⟩, rfl⟩)
  apply rowSpan_trans ?_ generated
  intro sample listed
  obtain ⟨time, valid, rfl⟩ := List.mem_map.mp listed
  have covered : time ≤ 24 := by have hi := List.mem_range.mp valid; omega
  rw [tabulate_observation]
  have exactRead : sampleTime rule time = freeRowTimeObservation rule width time ∘ select := by
    funext i
    change (sampleTrace rule i).testBit time =
      evolve rule time (finitePattern (freeRowCells width (sampleSeed rule i).val)) (0,0)
    rw [← traceCertificate_valid rule supported i]
    exact packedFreeRowTrace_exact rule supported 24 time covered (select i).isLt
  rw [exactRead]
  exact restrict_rowSpan select (reads time covered)

/-- The minimum dimension is exactly T-1 for every horizon T between 4 and 24
    and all widths at least 11. -/
theorem freeRow_rank_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {width horizon : Nat} (enough : 11 ≤ width) (first : 4 ≤ horizon) (last : horizon ≤ 24) :
    (∃ features : List Nat, features.length = horizon-1 ∧
      ∀ time ≤ horizon, rowSpan (2^width) features (freeRowTimeObservation rule width time)) ∧
    ∀ features : List Nat,
      (∀ time ≤ horizon, rowSpan (2^width) features (freeRowTimeObservation rule width time)) →
        horizon-1 ≤ features.length := by
  refine ⟨⟨freeRowReducedFeatures rule width horizon, freeRowReducedFeatures_size rule width horizon first,
    fun time covered => freeRowReducedFeatures_read rule supported width horizon time covered⟩, ?_⟩
  intro features reads
  let extra := (List.range' (horizon+1) (24-horizon)).map fun time => tabulate (freeRowTimeObservation rule width time)
  have allTimes (time : Nat) (until24 : time ≤ 24) :
      rowSpan (2^width) (features ++ extra) (freeRowTimeObservation rule width time) := by
    by_cases earlier : time ≤ horizon
    · exact rowSpan_mono (fun row member => List.mem_append_left extra member) (reads time earlier)
    · refine .generator ⟨tabulate (freeRowTimeObservation rule width time), ?_, (tabulate_observation _).symm⟩
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨time, List.mem_range'_1.mpr (by omega), rfl⟩
  have minimum := freeRow_rank24_lower rule supported enough (features ++ extra) allTimes
  simp only [List.length_append, extra, List.length_map, List.length_range'] at minimum
  omega

end CVLab
