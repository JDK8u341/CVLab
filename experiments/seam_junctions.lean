import CVLab.SeamJunctionProbes
import CVLab.PeriodicSeamWitness

open CVLab CVLab.ContiguousSeam.CountTransfer

private def countOne : List CountSpec := [fun n => n == 1]
private def countOneOrTwo : List CountSpec := [fun n => n == 1 || n == 2]

example : (synthesizePeriod countOne).map (·.copies) = some 3 := by decide +kernel
example : (synthesizePeriod countOneOrTwo).map (·.copies) = some 2 := by decide +kernel
example : (synthesizePeriod [fun _ => false]).isSome = false := by decide +kernel

private def branch : JunctionForm Bool :=
  .node (fun _ => true) (.add countOne (.hole false) (.add countOneOrTwo (.hole true) .empty))

private def placed (name : Bool) : Junction :=
  .node (fun p => decide (p = (false,name))) .empty

private theorem evaluates : (branch.plug placed).feasible = true := by decide +kernel

example : ∃ root, (branch.plug placed).ProbeRealizes life root := by
  obtain ⟨root,placedAt⟩ := (Junction.feasible_exact _).mp evaluates
  exact ⟨root,(Junction.probes_exact life (.inl rfl) _ root).mpr placedAt⟩

example : ∃ root, (branch.plug placed).ProbeRealizes highLife root := by
  obtain ⟨root,placedAt⟩ := (Junction.feasible_exact _).mp evaluates
  exact ⟨root,(Junction.probes_exact highLife (.inr rfl) _ root).mpr placedAt⟩

#print axioms periodFeasible_exact
#print axioms synthesis_iff
#print axioms exact_count_period_threefold
#print axioms JunctionForm.substitute_assoc
#print axioms JunctionForm.probe_sound_complete
#print axioms all_four_exclusions_conflict
