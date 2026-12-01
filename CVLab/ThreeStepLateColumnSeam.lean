import CVLab.LateColumnSeam

namespace CVLab.CausalColumnSeam

private def lifeProbes : List Nat :=
  [3786673627199,678917892671,2340462947713,869432763705,2942655403142,2541681890,
   1556414691434,2569312428673,3359903390080,803991407875,2379338705732,828804461591,
   932000505907,4349605620975,344112152695,720525931477,2496278834705,1906217414936,
   4045766947241,1067515211880,3426863547029,3722084265696,446013704827,3379386486431,
   1263934947372,2755392656721]

private def highLifeProbes : List Nat :=
  [3786673627199,678917892671,2340462947713,869432763705,2942655403142,3844979256664,
   2541681890,1556414691434,2569312428673,3359903390080,803991407875,2379338705732,
   828804461591,932000505907,4349605620975,344112152695,720525931477]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem life_verified : checkColumnBits 2 1 false lifeProbes = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem highLife_verified : checkColumnBits 2 1 true highLifeProbes = true := by
  decide +kernel

/-- One step after the earliest arrival at distance two, every bit of
    the shared column is observable in some common exterior. -/
theorem three_step_late_code_iff {height : Nat} (positive : 0 < height) (high : Bool) {Code : Type}
    (encode : Port height 2 → Code) :
    (∀ a b, encode a = encode b → ∀ outside (row : Fin height),
      columnPortReadout (probeRule high) 2 1 a outside row.val =
        columnPortReadout (probeRule high) 2 1 b outside row.val) ↔
    (∀ a b, encode a = encode b → a = b) := by
  cases high
  · exact column_code_of_probes positive 2 1 false lifeProbes life_verified encode
  · exact column_code_of_probes positive 2 1 true highLifeProbes highLife_verified encode

theorem three_step_late_bits_lower (height bits : Nat) (positive : 0 < height) (high : Bool)
    (encode : Port height 2 → Fin (2^bits))
    (keeps : ∀ a b, encode a = encode b → ∀ outside (row : Fin height),
      columnPortReadout (probeRule high) 2 1 a outside row.val =
        columnPortReadout (probeRule high) 2 1 b outside row.val) :
    height+6 ≤ bits :=
  column_bits_lower_of_injective height 2 bits encode ((three_step_late_code_iff positive high encode).mp keeps)

end CVLab.CausalColumnSeam
