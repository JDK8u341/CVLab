import CVLab.Certificates.QuietWidthFiveShortest
import CVLab.QuietVerticalObstructions

namespace CVLab

theorem quietVertical_widthFive_complete_through_seven (word : List (QuietVerticalLabel 5))
    (length : word.length ≤ 7) : QuietVerticalAccepts word :=
  quietVertical_accepts_widthFive_seven QuietWidthFiveShortestData.layers
    QuietWidthFiveShortestData.initial QuietWidthFiveShortestData.closed
    QuietWidthFiveShortestData.meets word length

/-- Eight is the first obstruction height for a five-column crop with
    both ends open, on the free planar Life and HighLife layouts. -/
theorem quietVertical_widthFive_minimum_obstruction (rule : Rule)
    (supported : rule = life ∨ rule = highLife) :
    (¬ ∃ rows : QuietBandParents (quietFiveObstruction 0).length, QuietVerticalCrop rule (quietFiveObstruction 0) rows) ∧
    ∀ word : List (QuietVerticalLabel 5), word.length ≤ 7 →
      ∃ rows : QuietBandParents word.length, QuietVerticalCrop rule word rows := by
  refine ⟨(quietFiveObstruction_planar rule supported 0).1,?_⟩
  intro word length
  exact (quietVerticalCrop_iff_accepts rule supported word rfl).mpr
    (quietVertical_widthFive_complete_through_seven word length)

end CVLab
