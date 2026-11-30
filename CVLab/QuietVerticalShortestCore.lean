import CVLab.FiniteMaskLayer
import CVLab.QuietVerticalWidthFiveTable

namespace CVLab

theorem widthFiveAdvance_monotone (a b : Nat) (label : QuietVerticalLabel 5)
    (subset : MaskIncluded 128 a b) : MaskIncluded 128 (widthFiveAdvance a label) (widthFiveAdvance b label) := by
  intro q
  rw [widthFiveAdvance_eq,quietVerticalPackedAdvance,quietVerticalPackedAdvance,selectMaskUnion_bit,selectMaskUnion_bit]
  rintro ⟨p,present,active,seen⟩
  exact ⟨p,present,subset p active,seen⟩

theorem quietVertical_cut_accepts {width : Nat} (left right : List (QuietVerticalLabel width))
    (parent : QuietVerticalParent width)
    (forward : (quietVerticalPackedRun (quietVerticalPackedInitial width) left).testBit parent.val = true)
    (backward : (quietVerticalPackedRun (quietVerticalPackedInitial width) right.reverse).testBit parent.val = true) :
    QuietVerticalAccepts (left ++ right) := by
  have starts := (quietVerticalFrom_iff_bit _ _).mpr (by simpa only [List.reverse_reverse] using forward :
    (quietVerticalPackedRun (quietVerticalPackedInitial width) left.reverse.reverse).testBit parent.val = true)
  have finishes := (quietVerticalFrom_iff_bit parent right).mpr backward
  obtain ⟨pQuiet,start,returnPath⟩ := starts
  obtain ⟨_,finish,path⟩ := finishes
  have startQuiet := quietVerticalTrace_end left.reverse parent start pQuiet returnPath
  have finishQuiet := quietVerticalTrace_end right parent finish pQuiet path
  have flipped := relationTrace_reverse _ (fun l a b h => by
    change quietVerticalEdge l b a = true
    rwa [← quietVerticalEdge_symmetric l a b]) returnPath
  rw [List.reverse_reverse] at flipped
  exact ⟨start,finish,startQuiet,finishQuiet,(relationTrace_append _ left right start finish).mpr ⟨parent,flipped,path⟩⟩

theorem quietVertical_accepts_widthFive_seven (layers : Nat → MaskLayer)
    (initial : (layers 0).Covers 128 widthFiveInitialPool)
    (closed : ∀ d < 4, (layers d).Follows (layers (d+1)) 128 widthFiveAdvance)
    (intersect : ∀ a b, (layers 3).Covers 128 a → (layers 4).Covers 128 b →
      ∃ i : Fin 128, a.testBit i.val = true ∧ b.testBit i.val = true)
    (word : List (QuietVerticalLabel 5)) (short : word.length ≤ 7) : QuietVerticalAccepts word := by
  let padding := List.replicate (7-word.length) (0 : QuietVerticalLabel 5)
  let complete := word ++ padding
  have size : complete.length = 7 := by simp [complete,padding]; omega
  let front := complete.take 3
  let back := complete.drop 3
  have leftSize : front.length = 3 := by simp [front,size,Nat.min_def]
  have rightSize : back.reverse.length = 4 := by simp [back,size]
  have leftCovered := maskLayerCoversAt widthFiveAdvance widthFiveAdvance_monotone layers
    widthFiveInitialPool 3 initial (fun d h => closed d (by omega)) front leftSize
  have rightCovered := maskLayerCoversAt widthFiveAdvance widthFiveAdvance_monotone layers
    widthFiveInitialPool 4 initial closed back.reverse rightSize
  obtain ⟨parent,first,second⟩ := intersect _ _ leftCovered rightCovered
  rw [widthFiveAdvance_eq,← widthFiveInitial_verified,← quietVerticalPackedRun] at first second
  have whole := quietVertical_cut_accepts front back parent first second
  have joined : front ++ back = complete := List.take_append_drop _ _
  rw [joined] at whole
  exact quietVerticalAccepts_prefix word padding whole

end CVLab
