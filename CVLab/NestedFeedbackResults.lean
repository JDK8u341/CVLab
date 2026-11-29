import CVLab.SlotContext
import CVLab.TwoStripFeedback

namespace CVLab

def boardSeamSignal (w h cut : Nat) (state : InteriorBits w h) : List Nat :=
  let column := fun x => (List.range h).map fun (y : Nat) =>
    let atRow := fun z => stripCell w h state (x, z)
    tripleCount (atRow ((y : Int) - 1)) (atRow y) (atRow ((y : Int) + 1))
  column ((cut : Int) - 1) ++ column cut

def closedSeamBoard (rule : Rule) (w h cut : Nat) : BoundaryMachine (InteriorBits w h) Unit (List Nat) where
  advance _ := stripAdvance rule w h 0
  emit := boardSeamSignal w h cut

theorem closedSeamBoard_matches_clipped_step (rule : Rule) (w h cut : Nat) (state : InteriorBits w h) :
    stripCell w h ((closedSeamBoard rule w h cut).advance () state) =
      clippedStep rule w h (stripCell w h state) := by
  have noExterior : stripWithInput w h 0 state = stripCell w h state := by
    funext p
    by_cases atRight : p.1 = (w : Int)
    · simp [stripWithInput, selectSites, atRight, readExterior, stripCell, inRect]
    · simp [stripWithInput, selectSites, atRight]
  funext p
  by_cases inside : inRect (0,0) w h p
  · rw [clippedStep, if_pos inside, closedSeamBoard, stripAdvance_cell _ _ _ _ _ _ inside, noExterior]
  · exact (if_neg inside).trans (if_neg inside).symm

private theorem equivalent_of_two_steps {S : Type} (machine : BoundaryMachine S Unit (List Nat)) (a b : S)
    (now : machine.emit a = machine.emit b)
    (later : machine.emit (machine.advance () a) = machine.emit (machine.advance () b))
    (merge : machine.run a [(),()] = machine.run b [(),()]) : machine.Equivalent a b := by
  intro commands
  cases commands with
  | nil => exact now
  | cons command tail =>
    cases command
    cases tail with
    | nil => exact later
    | cons command rest =>
      cases command
      exact congrArg (fun state => machine.emit (machine.run state rest)) merge

/-- The initial left-region masks are 4 and 13 in a width-three region of height two.
    Both copies use the same adjacent mask 1 and, when extended, the same far-right mask 3. -/
theorem nested_feedback_counterexample (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (closedSeamBoard rule 4 2 3).Equivalent 12 29 ∧
      (closedSeamBoard rule 5 2 3).SameUpTo 1 540 573 ∧
      (closedSeamBoard rule 5 2 3).emit ((closedSeamBoard rule 5 2 3).run 540 [(),()]) = [0,0,2,2] ∧
      (closedSeamBoard rule 5 2 3).emit ((closedSeamBoard rule 5 2 3).run 573 [(),()]) = [2,2,2,2] := by
  have closed : (closedSeamBoard rule 4 2 3).emit 12 = (closedSeamBoard rule 4 2 3).emit 29 ∧
      (closedSeamBoard rule 4 2 3).emit ((closedSeamBoard rule 4 2 3).advance () 12) =
        (closedSeamBoard rule 4 2 3).emit ((closedSeamBoard rule 4 2 3).advance () 29) ∧
      (closedSeamBoard rule 4 2 3).run 12 [(),()] = (closedSeamBoard rule 4 2 3).run 29 [(),()] := by
    rcases supported with rfl | rfl <;> decide +kernel
  refine ⟨equivalent_of_two_steps _ _ _ closed.1 closed.2.1 closed.2.2, ?_, ?_⟩
  · constructor
    · rcases supported with rfl | rfl <;> decide +kernel
    · intro command
      cases command
      change (closedSeamBoard rule 5 2 3).emit ((closedSeamBoard rule 5 2 3).advance () 540) =
        (closedSeamBoard rule 5 2 3).emit ((closedSeamBoard rule 5 2 3).advance () 573)
      rcases supported with rfl | rfl <;> decide +kernel
  · rcases supported with rfl | rfl <;> decide +kernel

end CVLab
