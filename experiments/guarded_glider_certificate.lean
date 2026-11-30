import CVLab.DelayedGliderReceiver
import CVLab.GuardedGliderSlots

open CVLab CVLab.GuardedGliderOutput

example (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 4000000000011 (withReceiver 1000000000000 true true true true)
      (1000000000002,1000000000003) = true :=
  distantReceiver_and rule supported 1000000000000 true true true true (by decide)

example (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 4000000000011 (withReceiver 1000000000000 true true false true)
      (1000000000002,1000000000003) = false :=
  distantReceiver_and rule supported 1000000000000 true true false true (by decide)

private def placed (slot : Fin 3) : ParallelSlot := ⟨205*(slot.val : Int),true,true,slot != 1⟩

private theorem spaced : PlacedApart placed := by
  have all : ∀ a b : Fin 3, a ≠ b →
      (placed a).anchor+204 < (placed b).anchor ∨ (placed b).anchor+204 < (placed a).anchor := by decide +kernel
  exact all

example (rule : Rule) (supported : rule = life ∨ rule = highLife) (cycle : Nat) (late : 2 ≤ cycle) :
    ∀ i, evolve rule (9+4*cycle) (parallelInitial placed) ((placed i).markAt cycle) = (i != 1) := by
  intro i
  simpa only [ParallelSlot.payload,placed,Bool.true_and] using parallelRead rule supported placed spaced cycle late i
