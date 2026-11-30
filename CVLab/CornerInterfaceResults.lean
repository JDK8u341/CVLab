import CVLab.Certificates.CornerOpen
import CVLab.Certificates.CornerClosed

namespace CVLab

set_option maxRecDepth 30000

theorem corner_same_open_classes (a b : Fin 64) :
    (openCorner life).Equivalent a b ↔ (openCorner highLife).Equivalent a b := by
  have same : ∀ s : Fin 64, LifeCornerOpen.code2 s = HighLifeCornerOpen.code1 s := by decide +kernel
  rw [← LifeCornerOpen.exact_code, ← HighLifeCornerOpen.exact_code, same a, same b]

theorem corner_same_closed_classes (a b : Fin 256) :
    (closedCorner life).Equivalent a b ↔ (closedCorner highLife).Equivalent a b := by
  have same : ∀ s : Fin 256, LifeCornerClosed.code3 s = HighLifeCornerClosed.code3 s := by decide +kernel
  rw [← LifeCornerClosed.exact_code, ← HighLifeCornerClosed.exact_code, same a, same b]

theorem corner_open_shortest_distinction :
    (openCorner life).SameUpTo 1 39 47 ∧
    ¬ (openCorner life).SameUpTo 2 39 47 ∧
    ¬ (openCorner highLife).SameUpTo 1 39 47 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by decide +kernel, ?_⟩
    exact (by decide +kernel : ∀ command : Fin 4,
      (openCorner life).emit ((openCorner life).advance command 39) =
        (openCorner life).emit ((openCorner life).advance command 47))
  · intro same
    have test := ((openCorner life).sameUpTo_iff_words 2 39 47).mp same [0,0] (by decide)
    exact (by decide +kernel : (openCorner life).emit ((openCorner life).run 39 [0,0]) ≠
      (openCorner life).emit ((openCorner life).run 47 [0,0])) test
  · intro same
    have test := ((openCorner highLife).sameUpTo_iff_words 1 39 47).mp same [1] (by decide)
    exact (by decide +kernel : (openCorner highLife).emit ((openCorner highLife).run 39 [1]) ≠
      (openCorner highLife).emit ((openCorner highLife).run 47 [1])) test

theorem corner_closed_merges_open_classes :
    (closedCornerFeedback life).Equivalent (splitCorner 0) (splitCorner 2) ∧
    ¬ (openCorner life).Equivalent 0 2 := by
  refine ⟨(closedCorner_wiring_equivalent life _ _).mpr ((LifeCornerClosed.exact_code _ _).mp (by decide +kernel)), ?_⟩
  intro same
  exact (by decide +kernel : (openCorner life).emit ((openCorner life).run 0 [3]) ≠
    (openCorner life).emit ((openCorner life).run 2 [3])) (same [3])

def lifeCornerMinimumFeedback := encodeClosedCorner life LifeCornerClosed.behavior
def highLifeCornerMinimumFeedback := encodeClosedCorner highLife HighLifeCornerClosed.behavior

theorem lifeCorner_minimum_feedback {other : BoundaryMachine (Fin n) (Fin 1) (Fin 32)}
    (encoding : (closedCornerFeedback life).Encoding other) : 148 ≤ n :=
  closedCornerFeedback_lower_bound life LifeCornerClosed.behavior encoding

theorem highLifeCorner_minimum_feedback {other : BoundaryMachine (Fin n) (Fin 1) (Fin 32)}
    (encoding : (closedCornerFeedback highLife).Encoding other) : 148 ≤ n :=
  closedCornerFeedback_lower_bound highLife HighLifeCornerClosed.behavior encoding

private theorem equivalent_after_merge {State Output : Type} (machine : BoundaryMachine State (Fin 1) Output)
    (a b : State) (time : Nat)
    (early : ∀ t < time,
      machine.emit (machine.run a (List.replicate t 0)) = machine.emit (machine.run b (List.replicate t 0)))
    (merge : machine.run a (List.replicate time 0) = machine.run b (List.replicate time 0)) :
    machine.Equivalent a b := by
  intro commands
  have commands_zero : ∀ xs : List (Fin 1), xs = List.replicate xs.length 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons command rest ih =>
      have zero : command = 0 := Fin.ext (by have := command.isLt; omega)
      simp only [List.length_cons, List.replicate_succ, zero]
      exact congrArg (0 :: ·) ih
  by_cases before : commands.length < time
  · rw [commands_zero commands]
    exact early _ before
  · have longer : time + (commands.length - time) = commands.length := by omega
    have append : commands = List.replicate time 0 ++ List.replicate (commands.length - time) 0 := by
      rw [List.replicate_append_replicate, longer]
      exact commands_zero commands
    rw [append, machine.run_append, machine.run_append, merge]

def tallCornerBoard : PatchPorts where
  cells := [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (1,3), (2,3), (1,4)]
  inlet := []
  outlet := [(0,3), (1,2), (1,3), (2,3), (1,4)]

def tallClosedCorner (rule : Rule) : BoundaryMachine (Fin 1024) (Fin 1) (Fin 32) :=
  patchMachine rule tallCornerBoard

theorem taller_corner_splits_rule_equivalence : (tallClosedCorner life).Equivalent 430 447 ∧
    ¬ (tallClosedCorner highLife).Equivalent 430 447 := by
  constructor
  · apply equivalent_after_merge (tallClosedCorner life) 430 447 2 ?_ (by decide +kernel)
    intro t within
    let index : Fin 2 := ⟨t, within⟩
    exact (by decide +kernel : ∀ i : Fin 2,
      (tallClosedCorner life).emit ((tallClosedCorner life).run 430 (List.replicate i.val 0)) =
        (tallClosedCorner life).emit ((tallClosedCorner life).run 447 (List.replicate i.val 0))) index
  · intro same
    exact (by decide +kernel : (tallClosedCorner highLife).emit ((tallClosedCorner highLife).run 430 [0,0]) ≠
      (tallClosedCorner highLife).emit ((tallClosedCorner highLife).run 447 [0,0])) (same [0,0])

end CVLab
