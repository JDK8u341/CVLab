import CVLab.CausalStripExamples

open CVLab

private def widths (rule : Rule) (time span : Nat) : Nat × Nat × Nat :=
  let observations := CausalStrip.consecutivePins time span
  (span, ((CausalSeparator.fromPins observations).compile rule).width [],
    ((CausalStrip.fromPins observations).compile rule).width [])

-- Compare the default ordering with the column ordering for intersecting cones.
#eval [1,4,16,64].map (widths life 1)
#eval [1,4,16,64].map (widths highLife 1)
#eval [1,4,16,64].map (widths life 2)
#eval [1,4,16,64].map (widths highLife 2)

private def line : List CausalStrip.Observation := CausalStrip.consecutivePins 1 16
private def inconsistent : List CausalStrip.Observation := ((1,(4,0)),false)::line

#eval CausalStrip.solve life 0 1 1 line
#eval CausalStrip.solve highLife 0 1 1 line
#eval CausalStrip.solve life 0 1 1 inconsistent
#eval CausalStrip.solve highLife 0 1 1 inconsistent
