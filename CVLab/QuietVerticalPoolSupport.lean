import CVLab.Certificates.QuietWidthFiveSupportChecks
import CVLab.QuietVerticalPoolLanguage

namespace CVLab

private abbrev Label := QuietVerticalLabel 5

def quietFiveSupportBank : List Nat := supportCertificateBank quietFiveSupportMask

def quietFiveFixedTests : List (List Label) :=
  (List.finRange quietFiveSupportSize).map quietFiveSupportWord

theorem quietFiveWitness_backward (i : Fin quietFiveSupportSize) :
    quietVerticalBackward (width := 5) (quietFiveSupportWord i) = quietFiveSupportMask i := by
  simpa only [quietVerticalBackward,quietVerticalPackedRun,widthFiveAdvance_eq,← widthFiveInitial_verified]
    using quietFiveSupportWitness_verified i

theorem quietFiveSupportBank_realized :
    ∀ support ∈ quietFiveSupportBank, ∃ word ∈ quietFiveFixedTests, quietVerticalBackward word = support := by
  intro support listed
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
  exact ⟨quietFiveSupportWord i,List.mem_map.mpr ⟨i,mem_finRange i,rfl⟩,quietFiveWitness_backward i⟩

theorem quietFiveSupportBank_covers (word : List Label) :
    MaskUnionOf quietFiveSupportBank (quietVerticalBackward word) := by
  change MaskUnionOf _ (word.reverse.foldl quietVerticalPackedAdvance (quietVerticalPackedInitial 5))
  rw [← widthFiveAdvance_eq,widthFiveInitial_verified]
  apply maskRun_unionOf widthFiveAdvance quietFiveSupportBank
  · intro label
    exact selectMaskUnion_zero _ _
  · intro a b label
    exact selectMaskUnion_or _ _ a b
  · intro support listed label
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
    exact quietFiveSupportStep_verified i label
  · rw [← quietFiveSupportInitial_verified]
    exact supportCertificateUnion_cover _ _

theorem quietFiveSupportBank_legal (support : Nat) (listed : support ∈ quietFiveSupportBank) :
    MaskSubset support (quietVerticalPackedInitial 5) := by
  obtain ⟨word,_,rfl⟩ := quietFiveSupportBank_realized support listed
  exact quietVerticalBackward_subset word

theorem quietFiveEquivalent_iff_bank (a b : Nat) :
    QuietVerticalPoolEquivalent 5 a b ↔ MaskTestsAgree quietFiveSupportBank a b := by
  constructor
  · intro same support listed
    obtain ⟨word,_,rfl⟩ := quietFiveSupportBank_realized support listed
    simpa only [quietVerticalPoolFrom_iff_hit] using same word
  · intro same word
    simpa only [quietVerticalPoolFrom_iff_hit] using maskTestsAgree_unionOf same (quietFiveSupportBank_covers word)

theorem quietFiveFixedTests_complete (a b : Nat) :
    QuietVerticalPoolEquivalent 5 a b ↔
      ∀ word ∈ quietFiveFixedTests, QuietVerticalPoolFrom a word ↔ QuietVerticalPoolFrom b word := by
  constructor
  · exact fun same word _ => same word
  · intro tests
    apply (quietFiveEquivalent_iff_bank _ _).mpr
    intro support listed
    obtain ⟨word,present,rfl⟩ := quietFiveSupportBank_realized support listed
    simpa only [quietVerticalPoolFrom_iff_hit] using tests word present

theorem quietFiveFixedTests_length : quietFiveFixedTests.length = 188 := by
  simp [quietFiveFixedTests]

/-- Fixed suffix tests are permitted to inspect any word length. On the
    full space of legal parent pools exactly 188 tests are necessary. -/
theorem quietFiveFixedTests_minimal (tests : List (List Label))
    (complete : ∀ a b, MaskSubset a (quietVerticalPackedInitial 5) → MaskSubset b (quietVerticalPackedInitial 5) →
      (∀ word ∈ tests, QuietVerticalPoolFrom a word ↔ QuietVerticalPoolFrom b word) →
      QuietVerticalPoolEquivalent 5 a b) :
    188 ≤ tests.length := by
  have bound := maskTestCount_lower quietVerticalBackward (quietVerticalPackedInitial 5) quietFiveSupportBank
    quietFiveSupportBank_nodup
    (fun support listed => let ⟨word,_,eq⟩ := quietFiveSupportBank_realized support listed; ⟨word,eq⟩)
    (fun support listed => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
      exact ⟨_,quietFiveSupportPivot_verified i⟩)
    quietFiveSupportBank_covers quietVerticalBackward_subset tests (by
      intro a b fitsA fitsB observed word
      have same := complete a b fitsA fitsB (fun probe listed => by
        simpa only [quietVerticalPoolFrom_iff_hit] using observed probe listed) word
      simpa only [quietVerticalPoolFrom_iff_hit] using same)
  simpa [quietFiveSupportBank,supportCertificateBank] using bound

/-- The union of the supports missed by a pool is a canonical class
    descriptor. Its complement is the greatest equivalent legal pool. -/
def quietFiveMissed (pool : Nat) : Nat := maskMissedUnion quietFiveSupportBank pool

theorem quietFiveEquivalent_iff_missed (a b : Nat) :
    QuietVerticalPoolEquivalent 5 a b ↔ quietFiveMissed a = quietFiveMissed b :=
  (quietFiveEquivalent_iff_bank a b).trans (maskTestsAgree_iff_missedUnion quietFiveSupportBank a b)

theorem quietFiveMissed_range (code : Nat) :
    MaskUnionOf quietFiveSupportBank code ↔
      ∃ pool, MaskSubset pool (quietVerticalPackedInitial 5) ∧ quietFiveMissed pool = code :=
  maskMissedUnion_range quietFiveSupportBank_legal

def quietFiveSaturate (pool : Nat) : Nat :=
  maskSaturate quietFiveSupportBank (quietVerticalPackedInitial 5) pool

theorem quietFiveSaturate_equivalent {pool : Nat} (legal : MaskSubset pool (quietVerticalPackedInitial 5)) :
    QuietVerticalPoolEquivalent 5 pool (quietFiveSaturate pool) :=
  (quietFiveEquivalent_iff_bank _ _).mpr (maskSaturate_agrees legal)

theorem quietFiveSaturate_greatest {pool alternative : Nat}
    (legal : MaskSubset alternative (quietVerticalPackedInitial 5))
    (same : QuietVerticalPoolEquivalent 5 pool alternative) :
    MaskSubset alternative (quietFiveSaturate pool) :=
  maskSaturate_greatest legal ((quietFiveEquivalent_iff_bank _ _).mp same)

theorem quietFiveSaturate_update {pool : Nat} (legal : MaskSubset pool (quietVerticalPackedInitial 5)) (label : Label) :
    quietFiveSaturate (quietVerticalPackedAdvance pool label) =
      quietFiveSaturate (quietVerticalPackedAdvance (quietFiveSaturate pool) label) := by
  have same := quietVerticalPoolEquivalent_advance (quietFiveSaturate_equivalent legal) label
  have eq := (quietFiveEquivalent_iff_missed _ _).mp same
  exact congrArg (maskDifference (quietVerticalPackedInitial 5)) eq

end CVLab
