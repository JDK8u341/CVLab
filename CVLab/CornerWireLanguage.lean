import CVLab.DrivenCornerResults
import CVLab.WireLanguage

namespace CVLab

open CornerReachable

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private theorem far_wire_cycle (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let machine := drivenCorner rule (3,3)
    machine.wireEnds cornerSideBits rawStates [0,1,0,0] = [0] ∧
    machine.wireEnds cornerSideBits rawStates [1,0,0] = [0,54] ∧
    machine.wireFollow cornerSideBits [0] 0 = [0] ∧
    machine.wireFollow cornerSideBits [0,54] 0 = [0,54] ∧
    machine.wireFollow cornerSideBits [0] 1 = [] ∧
    machine.wireFollow cornerSideBits [0,54] 1 = [118] := by
  rcases supported with rfl | rfl <;> decide +kernel

private theorem rawStates_closed_for_rules (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ s ∈ rawStates, ∀ u, (drivenCorner rule (3,3)).advance u s ∈ rawStates := by
  have closed := rawModel.reachable_list_closed drivenSeeds rawStates raw_search
  intro state present u
  rcases supported with rfl | rfl
  · exact closed state present u
  · rw [← farDriver_reached_step_eq state present u]
    exact closed state present u

/-- The two satellite bits, grouped into one symbol, admit arbitrarily long minimally forbidden words. -/
theorem farDriver_long_forbidden_words (rule : Rule) (supported : rule = life ∨ rule = highLife) (extra : Nat) :
    let machine := drivenCorner rule (3,3)
    let word : List (Fin 4) := [0,1,0,0] ++ List.replicate extra 0 ++ [1]
    ¬ machine.WireAllowed cornerSideBits rawStates word ∧
      ∀ factor, factor <:+: word → factor.length < word.length → machine.WireAllowed cornerSideBits rawStates factor := by
  let machine := drivenCorner rule (3,3)
  let middle : List (Fin 4) := [1,0,0] ++ List.replicate extra 0
  obtain ⟨start, tail, loop, tailLoop, rejected, finish⟩ := far_wire_cycle rule supported
  have repeatZero (states : List (Fin 256)) (fixed : machine.wireFollow cornerSideBits states 0 = states)
      (num : Nat) : (List.replicate num (0 : Fin 4)).foldl (machine.wireFollow cornerSideBits) states = states := by
    induction num with
    | zero => rfl
    | succ num ih => simpa only [List.replicate_succ, List.foldl_cons, fixed] using ih
  have firstPart : machine.wireEnds cornerSideBits rawStates (0 :: middle) = [0] := by
    change machine.wireEnds cornerSideBits rawStates ([0,1,0,0] ++ List.replicate extra 0) = [0]
    rw [machine.wireEnds_append _ _ _ _ (by simp)]
    change _ = [0]
    rw [show machine.wireEnds cornerSideBits rawStates [0,1,0,0] = [0] from start]
    exact repeatZero [0] loop extra
  have secondPart : machine.wireEnds cornerSideBits rawStates middle = [0,54] := by
    change machine.wireEnds cornerSideBits rawStates ([1,0,0] ++ List.replicate extra 0) = [0,54]
    rw [machine.wireEnds_append _ _ _ _ (by simp)]
    rw [show machine.wireEnds cornerSideBits rawStates [1,0,0] = [0,54] from tail]
    exact repeatZero [0,54] tailLoop extra
  change ¬ machine.WireAllowed cornerSideBits rawStates ((0 :: middle) ++ [1]) ∧ _
  constructor
  · unfold BoundaryMachine.WireAllowed
    rw [machine.wireEnds_append _ _ _ _ (by simp), firstPart, List.foldl_cons, List.foldl_nil]
    exact fun illegal => illegal rejected
  · intro factor contained shorter
    apply machine.wireAllowed_proper_factor cornerSideBits (rawStates_closed_for_rules rule supported)
      (first := 0) (last := 1) (middle := middle) ?_ ?_ contained shorter
    · unfold BoundaryMachine.WireAllowed
      rw [firstPart]
      simp
    · unfold BoundaryMachine.WireAllowed
      have nonempty : middle ≠ [] := by simp [middle]
      rw [machine.wireEnds_append _ _ _ _ nonempty, secondPart, List.foldl_cons, List.foldl_nil]
      rw [show machine.wireFollow cornerSideBits [0,54] 1 = [118] from finish]
      simp

theorem farDriver_no_fixed_window (rule : Rule) (supported : rule = life ∨ rule = highLife) (bound : Nat) :
    ¬ (∀ word : List (Fin 4), (drivenCorner rule (3,3)).WireAllowed cornerSideBits rawStates word ↔
      ∀ factor, factor <:+: word → factor.length ≤ bound →
        (drivenCorner rule (3,3)).WireAllowed cornerSideBits rawStates factor) := by
  intro localChecks
  let word : List (Fin 4) := [0,1,0,0] ++ List.replicate bound 0 ++ [1]
  have long : bound < word.length := by simp [word]; omega
  obtain ⟨rejected, proper⟩ := farDriver_long_forbidden_words rule supported bound
  exact rejected ((localChecks word).mpr (fun factor inside small => proper factor inside (Nat.lt_of_le_of_lt small long)))

end CVLab
