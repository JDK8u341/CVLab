import CVLab.ControlledStrips
import CVLab.CountFeedback
import CVLab.TwoStripFeedback
import CVLab.Certificates.ControlledStripData

namespace CVLab

private theorem injective_on_list {α β : Type} (f : α → β) (states : List α)
    (unique : (states.map f).Nodup) {a b : α} (first : a ∈ states) (second : b ∈ states)
    (equal : f a = f b) : a = b := by
  induction states with
  | nil => simp at first
  | cons state tail ih =>
    have ⟨missing, rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp first with rfl | inFirst <;> rcases List.mem_cons.mp second with rfl | inSecond
    · rfl
    · exact False.elim (missing (List.mem_map.mpr ⟨b, inSecond, equal.symm⟩))
    · exact False.elim (missing (List.mem_map.mpr ⟨a, inFirst, equal⟩))
    · exact ih rest inFirst inSecond

private def probeNumber {State Input : Type} (machine : BoundaryMachine State Input (List Nat))
    (probes : List Input) (state : State) : Nat :=
  ((machine.probe probes state).flatten).foldl (fun word count => 4 * word + count) 0

private theorem probeNumber_eq {State Input : Type} {machine : BoundaryMachine State Input (List Nat)}
    {a b : State} (equivalent : machine.Equivalent a b) (probes : List Input) :
    probeNumber machine probes a = probeNumber machine probes b := by
  simp only [probeNumber, equivalent.probe_eq probes]

def twoSquareEncode (state : Fin 16) : Fin 9 :=
  twoSquareClassTable[state.val]'(by simp [twoSquareClassTable])

def twoSquareDecode (code : Fin 9) : Fin 16 :=
  twoSquareRepresentatives[code.val]'(by simp [twoSquareRepresentatives])

theorem twoSquare_decode_encode_class (code : Fin 9) : twoSquareEncode (twoSquareDecode code) = code :=
  (by decide : ∀ code : Fin 9, twoSquareEncode (twoSquareDecode code) = code) code

def twoSquareMachine := controlledStrip life 2 2

def twoSquareQuotient : BoundaryMachine (Fin 9) (Fin 4) (List Nat) where
  emit code := twoSquareMachine.emit (twoSquareDecode code)
  advance input code := twoSquareEncode (twoSquareMachine.advance input (twoSquareDecode code))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem twoSquareEncodingChecked : ∀ s : Fin 16,
    twoSquareQuotient.emit (twoSquareEncode s) = twoSquareMachine.emit s ∧
      ∀ input : Fin 4, twoSquareQuotient.advance input (twoSquareEncode s) =
        twoSquareEncode (twoSquareMachine.advance input s) := by decide +kernel

def twoSquareEncoding : twoSquareMachine.Encoding twoSquareQuotient where
  encode := twoSquareEncode
  emit_preserved s := (twoSquareEncodingChecked s).1
  advance_preserved input s := (twoSquareEncodingChecked s).2 input

private theorem twoSquareRepresentativesSeparate : ((List.finRange 9).map fun label =>
    probeNumber twoSquareMachine [1, 3] (twoSquareDecode label)).Nodup := by decide +kernel

theorem twoSquare_behavior_class (a b : Fin 16) :
    twoSquareMachine.Equivalent a b ↔ twoSquareEncode a = twoSquareEncode b := by
  constructor
  · intro same
    have aDecode : twoSquareMachine.Equivalent (twoSquareDecode (twoSquareEncode a)) a :=
      twoSquareEncoding.equal_implies (twoSquare_decode_encode_class (twoSquareEncode a))
    have bDecode : twoSquareMachine.Equivalent (twoSquareDecode (twoSquareEncode b)) b :=
      twoSquareEncoding.equal_implies (twoSquare_decode_encode_class (twoSquareEncode b))
    have sameNumber := ((probeNumber_eq aDecode [1, 3]).trans (probeNumber_eq same [1, 3])).trans
      (probeNumber_eq bDecode [1, 3]).symm
    exact injective_on_list _ _ twoSquareRepresentativesSeparate (mem_finRange _) (mem_finRange _) sameNumber
  · exact twoSquareEncoding.equal_implies

def twoSquareNoInput : BoundaryMachine (Fin 16) Unit (List Nat) where
  emit := twoSquareMachine.emit
  advance _ := twoSquareMachine.advance 0

theorem twoSquare_hidden_without_input : twoSquareNoInput.Equivalent 0 1 := by
  intro commands
  cases commands with
  | nil => decide +kernel
  | cons input tail =>
    have same : twoSquareNoInput.advance input 0 = twoSquareNoInput.advance input 1 := by
      cases input
      decide +kernel
    exact congrArg (fun state => twoSquareNoInput.emit (twoSquareNoInput.run state tail)) same

theorem twoSquare_pulse_reveals_hidden : twoSquareMachine.emit 0 = twoSquareMachine.emit 1 ∧
    twoSquareMachine.emit (twoSquareMachine.advance 3 0) = [0,0] ∧
    twoSquareMachine.emit (twoSquareMachine.advance 3 1) = [2,2] := by decide +kernel

theorem twoSquare_adjacent_time_obstruction :
    (∃ a : Fin 16, twoSquareMachine.emit a = [0,0]) ∧
    (∃ b : Fin 16, twoSquareMachine.emit b = [2,2]) ∧
    ¬ (∃ a : Fin 16, twoSquareMachine.emit a = [0,0] ∧
      twoSquareMachine.emit (twoSquareMachine.advance 0 a) = [2,2]) := by
  refine ⟨⟨0, by decide⟩, ⟨10, by decide⟩, ?_⟩
  have excludes : ∀ a : Fin 16, twoSquareMachine.emit a = [0,0] →
      twoSquareMachine.emit (twoSquareMachine.advance 0 a) ≠ [2,2] := by decide +kernel
  rintro ⟨a, present, next⟩
  exact excludes a present next

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem lifeTwoByThreeProbeTable_checked :
    ((List.finRange 64).map (probeNumber (controlledStrip life 2 3) [0,2,7])) = lifeTwoByThreeProbeTable := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem highLifeTwoByThreeProbeTable_checked :
    ((List.finRange 64).map (probeNumber (controlledStrip highLife 2 3) [0,2,7])) = highLifeTwoByThreeProbeTable := by
  decide +kernel

private theorem twoByThreeProbeNodup (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ((List.finRange 64).map (probeNumber (controlledStrip rule 2 3) [0,2,7])).Nodup := by
  rcases supported with rfl | rfl
  · rw [lifeTwoByThreeProbeTable_checked]
    decide
  · rw [highLifeTwoByThreeProbeTable_checked]
    decide

theorem twoByThree_probes_distinguish (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Fin 64) (same : (controlledStrip rule 2 3).probe [0,2,7] a = (controlledStrip rule 2 3).probe [0,2,7] b) :
    a = b := by
  have sameKey := congrArg (fun snapshots : List (List Nat) => snapshots.flatten.foldl (fun code count => 4 * code + count) 0) same
  exact injective_on_list _ _ (twoByThreeProbeNodup rule supported) (mem_finRange a) (mem_finRange b) sameKey

/-- Under arbitrary physical exterior columns, an exact deterministic interface must distinguish all 64 states. -/
theorem twoByThree_exact_encoding_is_injective {Summary : Type} {target : BoundaryMachine Summary (Fin 8) (List Nat)}
    (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (encoding : (controlledStrip rule 2 3).Encoding target) {a b : Fin 64}
    (same : encoding.encode a = encoding.encode b) : a = b :=
  twoByThree_probes_distinguish rule supported a b ((encoding.equal_implies same).probe_eq [0,2,7])

theorem twoByThree_exact_count_encoding_is_injective {Summary : Type}
    {target : BoundaryMachine Summary (List Nat) (List Nat)}
    (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (encoding : (stripByCounts rule 2 3).Encoding target) {a b : Fin 64}
    (same : encoding.encode a = encoding.encode b) : a = b :=
  twoByThree_probes_distinguish rule supported a b
    (((stripBehavior_raw_or_counts rule 2 3 a b).mp (encoding.equal_implies same)).probe_eq [0,2,7])

theorem thin_closed_equivalent :
    (twoStripFeedback life 2 1 1).Equivalent (pairSplitStrip (2, 0)) (pairSplitStrip (3, 0)) := by
  intro inputs
  cases inputs with
  | nil =>
    funext side
    cases side <;> decide +kernel
  | cons input rest =>
    have same : (twoStripFeedback life 2 1 1).advance input (pairSplitStrip (2, 0)) =
        (twoStripFeedback life 2 1 1).advance input (pairSplitStrip (3, 0)) := by
      cases input
      funext side
      cases side <;> decide +kernel
    exact congrArg (fun state => (twoStripFeedback life 2 1 1).emit
      ((twoStripFeedback life 2 1 1).run state rest)) same

theorem thin_passes_fixed_neighbor_replay :
    (BoundaryContext.ofPartner (stripByCounts life 1 1)).PassesReplay
      (stripByCounts life 2 1) (stripByCounts life 2 1) 2 3 0 :=
  (twoStrip_fixed_neighbor_iff_replay life 2 1 1 2 3 0).mp thin_closed_equivalent

theorem thin_open_distinct : ¬ (stripByCounts life 2 1).Equivalent 2 3 := by
  intro same
  have differs : (stripByCounts life 2 1).emit ((stripByCounts life 2 1).advance [1] 2) ≠
      (stripByCounts life 2 1).emit ((stripByCounts life 2 1).advance [1] 3) := by decide +kernel
  exact differs (same.after [1]).now

theorem two_single_cells_closed_exact (rule : Rule) (a b : SplitStripState 1 1 1)
    (same : (twoStripFeedback rule 1 1 1).Equivalent a b) : a = b := by
  funext side
  have signalSeparates : ∀ x y : Fin 2, stripSignal 1 1 x = stripSignal 1 1 y → x = y := by decide +kernel
  cases side
  · exact signalSeparates (a false) (b false) (congrFun same.now false)
  · exact signalSeparates (a true) (b true) (congrFun same.now true)

end CVLab
