import CVLab.DiagonalGliderLanes

open CVLab

private def alignment (lane : Int) : Int := lane*lane-2*lane
private def early : Nat × Point := (0,(-17,-4))
private def delayed : Nat × Point := (4000000000001,(999999999982,999999999997))
private def dead : Nat × Point := (4000000000001,(999999999982,999999999996))

example : DiagonalGliderGrid.observationKey alignment early = some (-2,-3) := by decide +kernel
example : DiagonalGliderGrid.observationKey alignment delayed = some (-2,-3) := by decide +kernel
example : DiagonalGliderGrid.observationKey alignment dead = none := by decide +kernel

private def different : BooleanPolynomial (Nat × Point) := .add (.var early) (.var delayed)

example (read : Int × Int → Bool) :
    (DiagonalGliderGrid.compileCondition alignment different).eval read = false := by
  change Bool.xor (read (-2,-3)) (read (-2,-3)) = false
  exact Bool.xor_self _

example (rule : Rule) (supported : rule = life ∨ rule = highLife) (bits : Int → Int → Bool) :
    different.eval (fun probe => evolve rule probe.1 ((DiagonalGliderGrid.mk alignment bits).decode 0) probe.2) = false := by
  rw [← DiagonalGliderGrid.compileCondition_exact rule supported ⟨alignment,bits⟩ different]
  change Bool.xor (bits (-2) (-3)) (bits (-2) (-3)) = false
  exact Bool.xor_self _
