import CVLab.CausalSeparator

open CVLab CausalSeparator

-- Distinct depth-two Moore cones with their centers twenty cells apart.
private def observations (count : Nat) : List (SpacetimeSite × Bool) :=
  (List.range count).map fun i => ((2,((20*i : Nat),0)),true)

private def grouped (pins : List (SpacetimeSite × Bool)) : CausalSeparator :=
  pins.foldr (fun pin rest => .join (fromPins [pin]) rest) .empty

private def widths (rule : Rule) (count : Nat) : Nat × Nat × Nat :=
  let pins := observations count
  (count, ((fromPins pins).compile rule).width [], ((grouped pins).compile rule).width [])

#eval [1,2,4,8,16].map (widths life)
#eval [1,2,4,8,16].map (widths highLife)
