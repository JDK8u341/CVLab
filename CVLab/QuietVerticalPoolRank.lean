import CVLab.QuietVerticalCutMatrix
import CVLab.QuietVerticalFutureRank
import CVLab.Certificates.QuietWidthFivePoolRank

namespace CVLab

set_option Elab.async false
set_option maxHeartbeats 55000000
set_option maxRecDepth 48000

private abbrev Label := QuietVerticalLabel 5

def quietFivePrefixes (i : Fin quietFivePrefixPools.length) : List Label := quietFivePrefixPools[i.val].1

private def leftCheck (i : Nat) : Bool :=
  (quietFivePrefixPools[i]?).elim false fun row => row.1.foldl widthFiveAdvance widthFiveInitialPool == row.2

private def rightCheck (i : Nat) : Bool :=
  (quietFiveSuffixMatrix[i]?).elim false fun row =>
    row.1.reverse.foldl widthFiveAdvance widthFiveInitialPool == row.2.1 &&
      packedCutRow (quietFivePrefixPools.map Prod.snd) row.2.1 == row.2.2

private theorem left_0_16 : CheckRange leftCheck 0 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_16_16 : CheckRange leftCheck 16 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_0_32 : CheckRange leftCheck 0 32 :=
  checkRange_join left_0_16 left_16_16

private theorem left_32_16 : CheckRange leftCheck 32 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_48_16 : CheckRange leftCheck 48 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_32_32 : CheckRange leftCheck 32 32 :=
  checkRange_join left_32_16 left_48_16

private theorem left_0_64 : CheckRange leftCheck 0 64 :=
  checkRange_join left_0_32 left_32_32

private theorem left_64_16 : CheckRange leftCheck 64 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_80_16 : CheckRange leftCheck 80 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_64_32 : CheckRange leftCheck 64 32 :=
  checkRange_join left_64_16 left_80_16

private theorem left_96_16 : CheckRange leftCheck 96 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_112_16 : CheckRange leftCheck 112 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_96_32 : CheckRange leftCheck 96 32 :=
  checkRange_join left_96_16 left_112_16

private theorem left_64_64 : CheckRange leftCheck 64 64 :=
  checkRange_join left_64_32 left_96_32

private theorem left_0_128 : CheckRange leftCheck 0 128 :=
  checkRange_join left_0_64 left_64_64

private theorem left_128_16 : CheckRange leftCheck 128 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_144_16 : CheckRange leftCheck 144 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_128_32 : CheckRange leftCheck 128 32 :=
  checkRange_join left_128_16 left_144_16

private theorem left_160_16 : CheckRange leftCheck 160 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_176_16 : CheckRange leftCheck 176 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_160_32 : CheckRange leftCheck 160 32 :=
  checkRange_join left_160_16 left_176_16

private theorem left_128_64 : CheckRange leftCheck 128 64 :=
  checkRange_join left_128_32 left_160_32

private theorem left_192_16 : CheckRange leftCheck 192 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_208_16 : CheckRange leftCheck 208 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_192_32 : CheckRange leftCheck 192 32 :=
  checkRange_join left_192_16 left_208_16

private theorem left_224_16 : CheckRange leftCheck 224 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_240_16 : CheckRange leftCheck 240 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem left_224_32 : CheckRange leftCheck 224 32 :=
  checkRange_join left_224_16 left_240_16

private theorem left_192_64 : CheckRange leftCheck 192 64 :=
  checkRange_join left_192_32 left_224_32

private theorem left_128_128 : CheckRange leftCheck 128 128 :=
  checkRange_join left_128_64 left_192_64

private theorem left_0_256 : CheckRange leftCheck 0 256 :=
  checkRange_join left_0_128 left_128_128

private theorem leftChecked : CheckRange leftCheck 0 quietFivePrefixPools.length := left_0_256

private theorem right_0_16 : CheckRange rightCheck 0 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_16_16 : CheckRange rightCheck 16 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_0_32 : CheckRange rightCheck 0 32 :=
  checkRange_join right_0_16 right_16_16

private theorem right_32_16 : CheckRange rightCheck 32 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_48_16 : CheckRange rightCheck 48 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_32_32 : CheckRange rightCheck 32 32 :=
  checkRange_join right_32_16 right_48_16

private theorem right_0_64 : CheckRange rightCheck 0 64 :=
  checkRange_join right_0_32 right_32_32

private theorem right_64_16 : CheckRange rightCheck 64 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_80_16 : CheckRange rightCheck 80 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_64_32 : CheckRange rightCheck 64 32 :=
  checkRange_join right_64_16 right_80_16

private theorem right_96_16 : CheckRange rightCheck 96 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_112_16 : CheckRange rightCheck 112 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_96_32 : CheckRange rightCheck 96 32 :=
  checkRange_join right_96_16 right_112_16

private theorem right_64_64 : CheckRange rightCheck 64 64 :=
  checkRange_join right_64_32 right_96_32

private theorem right_0_128 : CheckRange rightCheck 0 128 :=
  checkRange_join right_0_64 right_64_64

private theorem right_128_16 : CheckRange rightCheck 128 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_144_16 : CheckRange rightCheck 144 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_128_32 : CheckRange rightCheck 128 32 :=
  checkRange_join right_128_16 right_144_16

private theorem right_160_16 : CheckRange rightCheck 160 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_176_16 : CheckRange rightCheck 176 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_160_32 : CheckRange rightCheck 160 32 :=
  checkRange_join right_160_16 right_176_16

private theorem right_128_64 : CheckRange rightCheck 128 64 :=
  checkRange_join right_128_32 right_160_32

private theorem right_192_16 : CheckRange rightCheck 192 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_208_16 : CheckRange rightCheck 208 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_192_32 : CheckRange rightCheck 192 32 :=
  checkRange_join right_192_16 right_208_16

private theorem right_224_16 : CheckRange rightCheck 224 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_240_16 : CheckRange rightCheck 240 16 :=
  checkRange_of_bool (by decide +kernel)

private theorem right_224_32 : CheckRange rightCheck 224 32 :=
  checkRange_join right_224_16 right_240_16

private theorem right_192_64 : CheckRange rightCheck 192 64 :=
  checkRange_join right_192_32 right_224_32

private theorem right_128_128 : CheckRange rightCheck 128 128 :=
  checkRange_join right_128_64 right_192_64

private theorem right_0_256 : CheckRange rightCheck 0 256 :=
  checkRange_join right_0_128 right_128_128

private theorem rightChecked : CheckRange rightCheck 0 quietFiveSuffixMatrix.length := right_0_256

private theorem prefixPool_verified (i : Fin quietFivePrefixPools.length) :
    quietVerticalPackedRun (width := 5) (quietVerticalPackedInitial 5) (quietFivePrefixes i) = quietFivePrefixPools[i.val].2 := by
  have yes := leftChecked i.val i.isLt
  simp only [leftCheck,Nat.zero_add,List.getElem?_eq_getElem i.isLt,Option.elim_some,beq_iff_eq,
    widthFiveAdvance_eq,← widthFiveInitial_verified] at yes
  exact yes

private theorem quietFivePrefixPools_nonempty :
    quietFivePrefixPools.all (fun row => row.2 != 0) = true := by decide +kernel

theorem quietFivePrefixes_realizable (i : Fin quietFivePrefixPools.length) :
    QuietVerticalAccepts (quietFivePrefixes i) := by
  apply (quietVerticalAccepts_iff_packed _).mpr
  rw [prefixPool_verified i]
  have checked := List.all_eq_true.mp quietFivePrefixPools_nonempty _ (List.getElem_mem i.isLt)
  simpa using checked

private theorem suffixMatrix_verified (row : List (Fin 32) × Nat × Nat) (listed : row ∈ quietFiveSuffixMatrix) :
    (quietVerticalPackedRun (width := 5) (quietVerticalPackedInitial 5) row.1.reverse = row.2.1) ∧
      packedCutRow (quietFivePrefixPools.map Prod.snd) row.2.1 = row.2.2 := by
  obtain ⟨i,inside,rfl⟩ := List.mem_iff_getElem.mp listed
  have yes := rightChecked i inside
  simp only [rightCheck,Nat.zero_add,List.getElem?_eq_getElem inside,Option.elim_some,Bool.and_eq_true_iff,
    beq_iff_eq,widthFiveAdvance_eq,← widthFiveInitial_verified] at yes
  exact yes

private theorem suffixMatrix_reads (row : List (Fin 32) × Nat × Nat) (listed : row ∈ quietFiveSuffixMatrix)
    (i : Fin quietFivePrefixPools.length) :
    row.2.2.testBit i.val = true ↔ QuietVerticalAccepts (quietFivePrefixes i ++ row.1) := by
  obtain ⟨back,intersection⟩ := suffixMatrix_verified row listed
  rw [← intersection,packedCutRow_bit _ _ _ (by simpa only [List.length_map] using i.isLt),
    decide_eq_true_eq,quietVertical_cut_iff,prefixPool_verified i,back]
  exact by simp only [List.getElem_map]

private theorem quietFivePoolBasis_checked :
    verifyBasis quietFivePrefixPools.length (quietFiveSuffixMatrix.map fun row => row.2.2) quietFivePoolBasis = true := by
  decide +kernel

/-- Every continuation can request a Boolean readout of an interface reached
    after one of the fixed prefixes. Features themselves may be arbitrary. -/
def QuietVerticalPrefixCover {width size : Nat} (prefixes : Fin size → List (QuietVerticalLabel width))
    (features : List Nat) : Prop :=
  ∀ suffix, ∃ answer : Observation (Fin size), rowSpan size features answer ∧
    ∀ i, answer i = true ↔ QuietVerticalAccepts (prefixes i ++ suffix)

/-- There are 256 reachable histories at width five whose continuation
    queries already have GF(2) rank 256. -/
theorem quietFivePoolRank_lower (features : List Nat) (cover : QuietVerticalPrefixCover (width := 5) quietFivePrefixes features) :
    256 ≤ features.length := by
  have checked := quietFivePoolBasis_checked
  have indep := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have reads (value : Nat) (listed : value ∈ quietFiveSuffixMatrix.map (fun row => row.2.2)) :
      rowSpan quietFivePrefixPools.length features (rowObservation _ value) := by
    obtain ⟨row,found,rfl⟩ := List.mem_map.mp listed
    obtain ⟨answer,spans,exactAnswer⟩ := cover row.1
    have same : answer = rowObservation quietFivePrefixPools.length row.2.2 := by
      funext i
      apply Bool.eq_iff_iff.mpr
      exact (exactAnswer i).trans (suffixMatrix_reads row found i).symm
    rwa [same] at spans
  have rank := rank_le_linear_features _ quietFivePoolBasis features indep (by
    intro row present
    apply rowSpan_trans reads
    apply (verifyBasis_span checked _).mpr
    exact .generator ⟨row.row,List.mem_map.mpr ⟨row,present,rfl⟩,rfl⟩)
  have length : quietFivePoolBasis.length = 256 := by decide +kernel
  rwa [length] at rank

theorem quietFiveRecognizer_states_lower {states : Nat}
    (recognizer : BoundaryMachine (Fin states) (QuietVerticalLabel 5) Bool) (initial : Fin states)
    (agrees : ∀ word, recognizer.emit (recognizer.run initial word) = true ↔ QuietVerticalAccepts word) :
    256 ≤ states := by
  let active : Fin quietFivePrefixPools.length → Bool := fun _ => true
  let reached (i : Fin quietFivePrefixPools.length) := recognizer.run initial (quietFivePrefixes i)
  let features := (List.finRange states).map fun name => tabulate (codeFeature active reached name)
  have keeps : QuietVerticalPrefixCover (width := 5) quietFivePrefixes features := by
    intro suffix
    let answer (state : Fin states) := recognizer.emit (recognizer.run state suffix)
    refine ⟨_,rowSpan_code_functions active reached answer (List.finRange states) (finRange_distinct _),?_⟩
    intro i
    simp only [mem_finRange,if_true,active,Bool.true_and,answer,reached,← recognizer.run_append]
    exact agrees _
  simpa only [features,List.length_map,List.length_finRange] using quietFivePoolRank_lower features keeps

end CVLab
