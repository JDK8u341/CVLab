import CVLab.CausalSeparator

namespace CVLab.CausalSeparator

private def sixNeighborInputs : List (SpacetimeSite × Bool) :=
  ((0,(0,0)),false) ::
  (moore.map fun d => ((0,d), decide (d ≠ (1,0) ∧ d ≠ (1,1))))

private def birthPins : List (SpacetimeSite × Bool) :=
  ((1,(0,0)),true) :: sixNeighborInputs

/-- A compiled space-time query distinguishes B3/S23 from B36/S23. -/
theorem sixNeighbor_query :
    (fromPins birthPins).solve life = false ∧ (fromPins birthPins).solve highLife = true := by
  decide +kernel

private def secondStepPins : List (SpacetimeSite × Bool) :=
  [((1,(0,0)),true),((2,(0,0)),true),((2,(1,0)),true)]

/-- Two nontrivial layers of pins have a common real initial-value witness.
    The horizontal blinker occupies y=0 at t=0 and again at t=2. -/
theorem twoLayer_blinker (high : Bool) :
    (fromPins secondStepPins).solve (if high then highLife else life) = true := by
  apply (solve_fromPins _ _).mpr
  refine ⟨fun p => p.2 == 0 && decide (-1 ≤ p.1 ∧ p.1 ≤ 1),?_⟩
  cases high <;> decide +kernel

end CVLab.CausalSeparator
