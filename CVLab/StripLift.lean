import CVLab.ControlledRank
import CVLab.ControlledStrips

namespace CVLab

/-- Two bits for each row's three-neighbor seam count, least significant bit first. -/
def stripCountBit (h : Nat) (index : Fin (2 * h)) (signal : List Nat) : Bool :=
  signal[index.val / 2]!.testBit (index.val % 2)

private theorem count_bits_injective (a b : Nat) (leA : a ≤ 3) (leB : b ≤ 3)
    (low : a.testBit 0 = b.testBit 0) (high : a.testBit 1 = b.testBit 1) : a = b := by
  have casesA : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have casesB : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases casesA with rfl | rfl | rfl | rfl <;> rcases casesB with rfl | rfl | rfl | rfl <;>
    simp_all (config := { decide := true })

private theorem count_le_three (a b c : Bool) : tripleCount a b c ≤ 3 := by
  cases a <;> cases b <;> cases c <;> decide

theorem stripCountBit_separates (w h : Nat) (a b : InteriorBits w h)
    (same : ∀ index, stripCountBit h index (stripSignal w h a) = stripCountBit h index (stripSignal w h b)) :
    stripSignal w h a = stripSignal w h b := by
  have sizeA : (stripSignal w h a).length = h := by simp [stripSignal]
  have sizeB : (stripSignal w h b).length = h := by simp [stripSignal]
  apply List.ext_getElem (sizeA.trans sizeB.symm)
  intro row rowA rowB
  have rowBound : row < h := sizeA ▸ rowA
  let zero : Fin (2 * h) := ⟨2 * row, by omega⟩
  let one : Fin (2 * h) := ⟨2 * row + 1, by omega⟩
  have low := same zero
  have high := same one
  have zeroRow : (2 * row) / 2 = row := by omega
  have oneRow : (2 * row + 1) / 2 = row := by omega
  have zeroBit : (2 * row) % 2 = 0 := by omega
  have oneBit : (2 * row + 1) % 2 = 1 := by omega
  simp only [stripCountBit, zero, zeroRow, zeroBit] at low
  simp only [stripCountBit, one, oneRow, oneBit] at high
  rw [getElem!_pos (stripSignal w h a) row rowA, getElem!_pos (stripSignal w h b) row rowB] at low high
  apply count_bits_injective _ _ ?_ ?_ low high
  all_goals
    simp only [stripSignal, List.getElem_map, List.getElem_range, stripSignalAt]
    exact count_le_three _ _ _

theorem strip_equivalent_iff_controlled_span (rule : Rule) (w h : Nat) (a b : InteriorBits w h) :
    (controlledStrip rule w h).Equivalent a b ↔
      ∀ observation, (controlledStrip rule w h).WordSpan (stripCountBit h) observation →
        observation a = observation b :=
  (controlledStrip rule w h).equivalent_iff_wordSpan (stripCountBit h) (stripCountBit_separates w h) a b

end CVLab
