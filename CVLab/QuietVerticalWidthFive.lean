import CVLab.QuietVerticalWidthFiveTable
import CVLab.TypedMaskTrace
import CVLab.QuietVerticalSignatureCount
import CVLab.Certificates.QuietWidthFiveProfiles

namespace CVLab

set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 90000000

private abbrev Parent := QuietVerticalParent 5
private abbrev Label := QuietVerticalLabel 5

private theorem widthFiveProbePools_verified :
    widthFiveProbePools.all (fun row => row.1.length ≤ 4 &&
      row.1.reverse.foldl widthFiveAdvance widthFiveInitialPool == row.2) = true := by
  decide +kernel

private def widthFiveProbeAnswers (parent : Parent) : List Bool :=
  widthFiveProbePools.map fun probe => probe.2.testBit parent.val

private def widthFiveProbeCode (parent : Parent) : Nat :=
  (widthFiveProbeAnswers parent).foldr (fun active tail => (tail <<< 1) ||| bit active) 0

private theorem widthFiveDecoder_verified :
    ∀ parent : Parent, quietVerticalQuiet parent = true →
      widthFiveProbeDecoder (widthFiveProbeCode parent) = quietVerticalProfile parent := by
  decide +kernel

private theorem widthFiveProbe_separates (a b : Parent)
    (lo : quietVerticalQuiet a = true) (hi : quietVerticalQuiet b = true)
    (same : widthFiveProbeAnswers a = widthFiveProbeAnswers b) :
    ∀ site : Fin 5, quietVerticalSignature a site.val = quietVerticalSignature b site.val := by
  apply (quietVerticalProfile_iff a b).mp
  rw [← widthFiveDecoder_verified a lo,← widthFiveDecoder_verified b hi,widthFiveProbeCode,widthFiveProbeCode,same]

/-- A fixed finite list of continuations of length at most four identifies
    the complete ternary signature of a five-column quiet parent. -/
theorem quietVerticalWidthFive_signature_of_four (a b : QuietVerticalParent 5)
    (aQuiet : quietVerticalQuiet a = true) (bQuiet : quietVerticalQuiet b = true)
    (same : ∀ word : List (QuietVerticalLabel 5), word.length ≤ 4 →
      (QuietVerticalFrom a word ↔ QuietVerticalFrom b word)) :
    ∀ site : Fin 5, quietVerticalSignature a site.val = quietVerticalSignature b site.val := by
  apply widthFiveProbe_separates a b aQuiet bQuiet
  unfold widthFiveProbeAnswers
  apply List.map_congr_left
  intro probe present
  have checks := List.all_eq_true.mp widthFiveProbePools_verified _ present
  obtain ⟨short,verified⟩ := Bool.and_eq_true_iff.mp checks
  have data : quietVerticalPackedRun (width := 5) (quietVerticalPackedInitial 5) probe.1.reverse = probe.2 := by
    simpa only [widthFiveAdvance_eq,quietVerticalPackedRun,← widthFiveInitial_verified] using beq_iff_eq.mp verified
  have observed := same probe.1 (of_decide_eq_true short)
  rw [quietVerticalFrom_iff_bit,quietVerticalFrom_iff_bit,data] at observed
  exact Bool.eq_iff_iff.mpr observed

private theorem widthFive_agreement_of_check (a b : Parent) (depth : Nat)
    (aQuiet : quietVerticalQuiet a = true) (bQuiet : quietVerticalQuiet b = true)
    (check : boundedMaskAgreement (List.finRange 32) widthFiveAdvance depth (2^a.val) (2^b.val) = true) :
    ∀ word : List Label, word.length ≤ depth → (QuietVerticalFrom a word ↔ QuietVerticalFrom b word) := by
  have same := (boundedMaskAgreement_iff _ _ mem_finRange _ _ _).mp check
  intro word short
  rw [quietVerticalFrom_iff_singleton a aQuiet,quietVerticalFrom_iff_singleton b bQuiet]
  simpa only [widthFiveAdvance_eq,quietVerticalPackedRun] using same word short

private theorem quietVerticalWidthFive_2_3_checked :
    boundedMaskAgreement (List.finRange 32) widthFiveAdvance 3 (2^2) (2^3) = true := by
  decide +kernel

private theorem quietVerticalWidthFive_9_10_checked :
    boundedMaskAgreement (List.finRange 32) widthFiveAdvance 1 (2^9) (2^10) = true := by
  decide +kernel

private theorem widthFive_from_iff (a : Parent) (quiet : quietVerticalQuiet a = true) (word : List Label) :
    QuietVerticalFrom a word ↔ word.foldl widthFiveAdvance (2^a.val) ≠ 0 := by
  rw [quietVerticalFrom_iff_singleton a quiet,widthFiveAdvance_eq,quietVerticalPackedRun]

theorem quietVerticalWidthFive_sharp_four :
    (∀ word : List (QuietVerticalLabel 5), word.length ≤ 3 →
      (QuietVerticalFrom (2 : QuietVerticalParent 5) word ↔ QuietVerticalFrom (3 : QuietVerticalParent 5) word)) ∧
    (¬ QuietVerticalFrom (2 : QuietVerticalParent 5) [2,23,24,19]) ∧
    QuietVerticalFrom (3 : QuietVerticalParent 5) [2,23,24,19] := by
  refine ⟨widthFive_agreement_of_check 2 3 3 (by decide) (by decide) quietVerticalWidthFive_2_3_checked,?_⟩
  rw [widthFive_from_iff 2 (by decide),widthFive_from_iff 3 (by decide)]
  decide +kernel

theorem quietVerticalWidthFive_one_label_insufficient :
    (∀ word : List (QuietVerticalLabel 5), word.length ≤ 1 →
      (QuietVerticalFrom (9 : QuietVerticalParent 5) word ↔ QuietVerticalFrom (10 : QuietVerticalParent 5) word)) ∧
    (¬ QuietVerticalFrom (9 : QuietVerticalParent 5) [2,20]) ∧
    QuietVerticalFrom (10 : QuietVerticalParent 5) [2,20] := by
  refine ⟨widthFive_agreement_of_check 9 10 1 (by decide) (by decide) quietVerticalWidthFive_9_10_checked,?_⟩
  rw [widthFive_from_iff 9 (by decide),widthFive_from_iff 10 (by decide)]
  decide +kernel

end CVLab
