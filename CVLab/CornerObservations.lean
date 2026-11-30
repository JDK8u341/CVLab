import CVLab.CornerWireLanguage
import CVLab.PackedWireLanguage

namespace CVLab

open CornerReachable

def cornerSideRead (out : Fin 32) : Fin 4 := ⟨out.val / 8, by have := out.isLt; omega⟩

theorem sideRead_matches_geometry (rule : Rule) (driver : Point) :
    cornerSideRead ∘ (drivenCorner rule driver).emit = cornerSideBits := by
  funext state
  exact (by decide +kernel : ∀ s : Fin 256, cornerSideRead ((drivenCorner life (3,3)).emit s) = cornerSideBits s) state

theorem indexedCorner_wire_language (rule : Rule) (driver : Point) (states : List (Fin 256))
    (closed : ∀ s ∈ states, ∀ u, (drivenCorner rule driver).advance u s ∈ states)
    (word : List (Fin 4)) :
    let indexed := (drivenCorner rule driver).restrictClosed states closed
    indexed.WireAllowed (cornerSideRead ∘ indexed.emit) (List.finRange states.length) word ↔
      (drivenCorner rule driver).WireAllowed cornerSideBits states word := by
  have correct := (drivenCorner rule driver).restrictClosed_wire_language states closed cornerSideRead word
  dsimp only at correct
  rw [sideRead_matches_geometry] at correct
  exact correct

private theorem far_wire_trace_same {Symbol : Type} (read : Fin 256 → Symbol)
    (state : Fin 256) (known : state ∈ rawStates) (commands : List (Fin 2)) :
    rawModel.wireTrace read state commands = (drivenCorner highLife (3,3)).wireTrace read state commands := by
  induction commands generalizing state with
  | nil => rfl
  | cons u rest ih =>
    have next := rawModel.reachable_list_closed drivenSeeds rawStates raw_search state known u
    simp only [BoundaryMachine.wireTrace, ← farDriver_reached_step_eq state known u, ih _ next]

theorem farDriver_same_observed_language {Symbol : Type} [DecidableEq Symbol]
    (read : Fin 256 → Symbol) (word : List Symbol) :
    rawModel.WireAllowed read rawStates word ↔ (drivenCorner highLife (3,3)).WireAllowed read rawStates word := by
  cases word with
  | nil => rfl
  | cons first rest =>
    rw [rawModel.wireAllowed_iff_trace _ _ _ (by simp),
      (drivenCorner highLife (3,3)).wireAllowed_iff_trace _ _ _ (by simp)]
    constructor <;> rintro ⟨state, known, commands, word⟩
    · exact ⟨state, known, commands, (far_wire_trace_same read state known commands).symm.trans word⟩
    · exact ⟨state, known, commands, (far_wire_trace_same read state known commands).trans word⟩

theorem farDriver_same_wire_language (word : List (Fin 4)) :
    rawModel.WireAllowed cornerSideBits rawStates word ↔ (drivenCorner highLife (3,3)).WireAllowed cornerSideBits rawStates word :=
  farDriver_same_observed_language cornerSideBits word

/-- Pack the retained outputs of two of the three ports. The core port consists of three bits. -/
def retainPorts (erase : Fin 3) (out : Fin 32) : Nat :=
  if erase = 0 then out.val / 8
  else if erase = 1 then out.val % 8 + 8 * (out.val / 16)
  else out.val % 16

private theorem pair_obstruction_checked (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let machine := drivenCorner rule (3,3)
    machine.WireAllowed machine.emit rawStates [3] ∧
    ¬ machine.WireAllowed machine.emit rawStates [3,3] ∧
    ∀ erase : Fin 3, machine.WireAllowed (retainPorts erase ∘ machine.emit) rawStates ([3,3].map (retainPorts erase)) := by
  rcases supported with rfl | rfl <;> unfold BoundaryMachine.WireAllowed <;> decide +kernel

/-- The shortest spurious joint word whose complete snapshots are each individually attainable. -/
theorem farDriver_pairwise_false_positive (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let machine := drivenCorner rule (3,3)
    let word : List (Fin 32) := [3,3]
    ¬ machine.WireAllowed machine.emit rawStates word ∧
    (∀ erase : Fin 3, machine.WireAllowed (retainPorts erase ∘ machine.emit) rawStates (word.map (retainPorts erase))) ∧
    (∀ factor, factor <:+: word → factor.length < word.length → machine.WireAllowed machine.emit rawStates factor) := by
  obtain ⟨one, rejected, pairs⟩ := pair_obstruction_checked rule supported
  refine ⟨rejected, pairs, ?_⟩
  intro factor inside short
  have closed : ∀ s ∈ rawStates, ∀ u, (drivenCorner rule (3,3)).advance u s ∈ rawStates := by
    have lifeClosed := rawModel.reachable_list_closed drivenSeeds rawStates raw_search
    intro s present u
    rcases supported with rfl | rfl
    · exact lifeClosed s present u
    · rw [← farDriver_reached_step_eq s present u]
      exact lifeClosed s present u
  exact (drivenCorner rule (3,3)).wireAllowed_proper_factor _ closed
    (first := 3) (middle := []) (last := 3) one one inside short

private theorem near_one_view_checked (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let machine := drivenCorner rule (2,3)
    let states := machine.reachableStates drivenSeeds
    machine.WireAllowed machine.emit states [1,6] ∧ machine.WireAllowed machine.emit states [6,0] ∧
      machine.WireAllowed (retainPorts 1 ∘ machine.emit) states ([1,6,0].map (retainPorts 1)) ∧
      ¬ machine.WireAllowed machine.emit states [1,6,0] := by
  rcases supported with rfl | rfl
  · have states := LifeAdjacentDriver.search
    change (drivenCorner life (2,3)).reachableStates drivenSeeds = LifeAdjacentDriver.states at states
    dsimp only
    rw [states]
    unfold BoundaryMachine.WireAllowed
    decide +kernel
  · have states := HighLifeAdjacentDriver.search
    change (drivenCorner highLife (2,3)).reachableStates drivenSeeds = HighLifeAdjacentDriver.states at states
    dsimp only
    rw [states]
    unfold BoundaryMachine.WireAllowed
    decide +kernel

theorem adjacentDriver_one_view_false_positive (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let machine := drivenCorner rule (2,3)
    let states := machine.reachableStates drivenSeeds
    let word : List (Fin 32) := [1,6,0]
    ¬ machine.WireAllowed machine.emit states word ∧
    machine.WireAllowed (retainPorts 1 ∘ machine.emit) states (word.map (retainPorts 1)) ∧
    (∀ factor, factor <:+: word → factor.length ≤ 2 → machine.WireAllowed machine.emit states factor) := by
  obtain ⟨first, tail, projection, bad⟩ := near_one_view_checked rule supported
  refine ⟨bad, projection, ?_⟩
  intro factor inside short
  exact (drivenCorner rule (2,3)).wireAllowed_proper_factor _
    ((drivenCorner rule (2,3)).reachable_list_closed drivenSeeds _ rfl)
    (first := 1) (middle := [6]) (last := 0) first tail inside (by simpa using (Nat.lt_succ_of_le short))

theorem adjacentDriver_wire_language_differs :
    ¬ LifeAdjacentDriver.source.WireAllowed cornerSideBits LifeAdjacentDriver.states [0,0,3,3,0] ∧
    HighLifeAdjacentDriver.source.WireAllowed cornerSideBits HighLifeAdjacentDriver.states [0,0,3,3,0] := by
  unfold BoundaryMachine.WireAllowed
  decide +kernel

end CVLab
