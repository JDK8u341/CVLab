import CVLab.OneColumnTimedCompact
import CVLab.OneColumnTemporalConflict

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns
open CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse
open CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.TimeSchedule

private def first (pair : Observation) : Bool := pair.2
private def second (pair : Observation) : Bool := pair.1
private def third (pair : Observation) : Bool := !pair.1

private def clash (time : Nat) : Schedule :=
  [[(time+3,first),(time+4,second),(time+5,third)]]

private def pairsOnly (time : Nat) : List Schedule :=
  [[[ (time+4,second),(time+5,third)]],
   [[ (time+3,first),(time+5,third)]],
   [[ (time+4,second),(time+3,first)]]]

#guard (bounds (clash 4000000)) == (4000003,4000005)
#guard !(TimeSchedule.solve 0 (clash 0)).isSome
#guard (pairsOnly 0).all (fun schedule => (TimeSchedule.solve 0 schedule).isSome)
#guard !(TimeSchedule.solve 0 (clash 4000000)).isSome
#guard (pairsOnly 4000000).all (fun schedule => (TimeSchedule.solve (-27) schedule).isSome)
#guard (TimeSchedule.solve 0 ([] : Schedule)).isSome
#guard (TimeSchedule.solve 0 [[]]).isSome
#guard !(TimeSchedule.solve 0 [[(7,fun _ => false)]]).isSome

private def latePair : Schedule :=
  [[(4000017,fun pair => pair.1 && pair.2)],[],
    [(4000016,fun pair => !pair.1 && pair.2)]]

private def intervalFound : Bool :=
  match TimeSchedule.solve 0 latePair with
  | some (.interval _ _) => true
  | _ => false

#guard intervalFound
#guard (TimeSchedule.solve 0 (postpone 4 latePair)).isSome

example (high : Bool) (column origin : Int) (schedule : Schedule) :
    (TimeSchedule.solve origin schedule).isSome = true ↔ TimeSchedule.PhysicalFits high column origin schedule :=
  TimeSchedule.solve_physical high column origin schedule

#print axioms TimeSchedule.solve_physical
#print axioms TimeSchedule.solve_replays_planar
#print axioms TimeSchedule.physical_period_four

example (cycles : Nat) (positive : 0 < cycles) :
    Visible (run (1+4*cycles) empty (interval 0 (8*(cycles : Int)-2))) := by
  apply (initial_visible cycles (0 : Fin 4) 0 _).mpr
  exact .inr ⟨rfl,positive,by omega⟩

example (cycles : Nat) (extra : Fin 3) :
    ¬ Visible (run (1+4*cycles) empty (interval 0 (8*(cycles : Int)-1+(extra.val : Int)))) := by
  intro live
  have conditions := (initial_visible cycles (0 : Fin 4) 0 _).mp live
  change 8*(cycles : Int)+3 ≤ _ ∨ _ at conditions
  rcases conditions with bound|⟨_,_,exception⟩ <;> have := extra.isLt <;> omega

#print axioms initial_visible
#print axioms short_run_empty_sharp
