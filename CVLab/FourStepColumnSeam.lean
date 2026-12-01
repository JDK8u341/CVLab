import CVLab.Certificates.ColumnSeam4Life
import CVLab.Certificates.ColumnSeam4HighLife

namespace CVLab.CausalColumnSeam

/-- At the fourth step, the complete triple-count signature is necessary
    and sufficient for exact joins at the earliest possible distance. -/
theorem four_step_code_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {height : Nat} (positive : 0 < height) {Code : Type} (encode : Port height 3 → Code) :
    ExactCutCode (bankAccepts rule 3) (bankAccepts rule 3) encode ↔
      ∀ a b, encode a = encode b → ∀ i, ContiguousSeam.signature a i = ContiguousSeam.signature b i := by
  rcases supported with rfl | rfl
  · exact code_iff_of_probes 3 false _ Certificate4Life.checked positive encode
  · exact code_iff_of_probes 3 true _ Certificate4HighLife.checked positive encode

theorem four_step_bits_lower (rule : Rule) (supported : rule = life ∨ rule = highLife) (height bits : Nat)
    (positive : 0 < height) (encode : Port height 3 → Fin (2^bits))
    (exact : ExactCutCode (bankAccepts rule 3) (bankAccepts rule 3) encode) : height+8 ≤ bits := by
  rcases supported with rfl | rfl
  · exact bits_lower_of_probes 3 false _ Certificate4Life.checked height bits positive (by omega) encode exact
  · exact bits_lower_of_probes 3 true _ Certificate4HighLife.checked height bits positive (by omega) encode exact

end CVLab.CausalColumnSeam
