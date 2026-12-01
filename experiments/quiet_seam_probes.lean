import CVLab.QuietSeamBuilder
import CVLab.FrontierControlObstruction

open CVLab CVLab.CausalColumnSeam CVLab.CausalColumnSeam.QuietProbe
open CVLab.ContiguousSeam.CountTransfer

private def blank : Int → Bool := fun _ => false
private def full : Int → Bool := fun _ => true
private def pin (b : Bool) : Bool → Bool := (· == b)

example : feasible (firstChecks (-2) blank [fun n => n == 0,fun n => n == 1,fun n => n == 0])
    (fun _ => true) (fun _ => true) = false := by decide +kernel

example : feasible (secondChecks life 0 blank blank [pin true,pin false,pin true])
    (fun _ => true) (fun _ => true) = false := by decide +kernel

example : feasible (secondChecks highLife 0 blank blank [pin true,pin false,pin true])
    (fun _ => true) (fun _ => true) = false := by decide +kernel

example : feasible (secondChecks highLife 0 blank blank [pin true,pin false])
    (fun _ => true) (fun _ => true) = true := by decide +kernel

example (high : Bool) : ∃ rows, findExterior high blank full (-19) 8 19 = some rows ∧
    readout (probeRule high) 19 blank (exterior rows) 0 = true ∧
    readout (probeRule high) 19 full (exterior rows) 0 = false := by
  exact findExterior_planar high 19 0 8 blank full (by decide) (by decide) (by decide +kernel)

#eval (findExterior false blank full (-19) 8 19).isSome
#eval (findExterior true full blank (-19) (-8) 19).isSome

#print axioms first_control_exact
#print axioms second_center_exact
#print axioms next_centers_after_zero_iff
#print axioms three_pins_after_zero_conflict
#print axioms minimum_bits_exact
#print axioms findExterior_planar
#print axioms findExterior_supported
#print axioms two_columns_fail
#print axioms one_column_collision
#print axioms one_column_collision_counts
#print axioms two_columns_suffice_at_two
