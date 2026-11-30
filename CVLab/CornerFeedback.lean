import CVLab.PatchFeedback
import CVLab.FiniteBehavior
import CVLab.ContextualBehavior

namespace CVLab

def cornerCore : PatchPorts where
  cells := [(0,0), (0,1), (0,2), (1,0), (1,1), (1,2)]
  inlet := [(2,2), (1,3)]
  outlet := [(0,2), (1,1), (1,2)]

def cornerPorts (i : Fin 3) : PatchPorts :=
  if i = 0 then cornerCore
  else if i = 1 then ⟨[(2,2)], [(1,1), (1,2), (1,3)], [(2,2)]⟩
  else ⟨[(1,3)], [(0,2), (1,2), (2,2)], [(1,3)]⟩

def cornerOwner (p : Point) : Option (Fin 3) :=
  if p ∈ cornerCore.cells then some 0 else
  if p = (2,2) then some 1 else if p = (1,3) then some 2 else none

private theorem corner_owns (i : Fin 3) (p : Point) :
    cornerOwner p = some i ↔ p ∈ (cornerPorts i).cells := by
  have cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have right : ((2,2) : Point) ∉ cornerCore.cells := by decide
  have top : ((1,3) : Point) ∉ cornerCore.cells := by decide
  rcases cases i with rfl | rfl | rfl <;> by_cases core : p ∈ cornerCore.cells <;>
    by_cases ea : p = (2,2) <;> by_cases eb : p = (1,3) <;>
    simp_all [cornerOwner, cornerPorts, right, top]

private theorem inlets_external : ∀ i : Fin 3,
    ((cornerPorts i).inlet.all fun p => decide (cornerOwner p ≠ some i)) = true := by decide +kernel

private theorem outlets_owned : ∀ i : Fin 3,
    ((cornerPorts i).outlet.all fun p => decide (cornerOwner p = some i)) = true := by decide +kernel

private theorem inlets_cover : ∀ i : Fin 3, ((cornerPorts i).cells.all fun p => moore.all fun d =>
    decide (cornerOwner (add p d) ≠ some i → cornerOwner (add p d) ≠ none →
      add p d ∈ (cornerPorts i).inlet)) = true := by decide +kernel

private theorem outlets_cover : ∀ i j : Fin 3, ((cornerPorts i).cells.all fun p => moore.all fun d =>
    decide (i ≠ j → cornerOwner (add p d) = some j → add p d ∈ (cornerPorts j).outlet)) = true := by decide +kernel

def cornerCover : PatchCover cornerOwner cornerPorts [] where
  owns_cells := corner_owns
  inlet_external i p present := of_decide_eq_true (List.all_eq_true.mp (inlets_external i) p present)
  inlet_covers i _p d present member other active :=
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (inlets_cover i) _ present) d member))
      other (active.resolve_right List.not_mem_nil)
  outlet_owned i p present := of_decide_eq_true (List.all_eq_true.mp (outlets_owned i) p present)
  outlet_covers i j _p d present member different owns :=
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (outlets_cover i j) _ present) d member))
      different owns

def openCorner (rule : Rule) : BoundaryMachine (Fin 64) (Fin 4) (Fin 8) := patchMachine rule cornerCore

def cornerBoard : PatchPorts := ⟨cornerCore.cells ++ cornerCore.inlet, [], cornerCore.outlet ++ cornerCore.inlet⟩

def closedCorner (rule : Rule) : BoundaryMachine (Fin 256) (Fin 1) (Fin 32) := patchMachine rule cornerBoard

abbrev CornerStates := ∀ i : Fin 3, SiteBits (cornerPorts i).cells

def splitCorner (state : Fin 256) : CornerStates :=
  fun i => encodeSites (cornerPorts i).cells (decodeSites cornerBoard.cells state)

private theorem board_owned (p : Point) : p ∈ cornerBoard.cells ↔ cornerOwner p ≠ none := by
  change p ∈ cornerCore.cells ++ [(2,2), (1,3)] ↔ _
  by_cases h : p ∈ cornerCore.cells
  · simp [cornerOwner, h]
  · simp only [cornerOwner, if_neg h, List.mem_append, h, false_or, List.mem_cons, List.not_mem_nil, or_false]
    by_cases right : p = (2,2) <;> by_cases top : p = (1,3) <;> simp [right, top]

private theorem board_contains_slot (i : Fin 3) (p : Point) (present : p ∈ (cornerPorts i).cells) :
    p ∈ cornerBoard.cells :=
  (board_owned p).mpr (by rw [(corner_owns i p).mpr present]; exact Option.some_ne_none _)

private theorem split_assembled (state : Fin 256) (command : Fin 1) :
    assemblePatches cornerOwner cornerPorts [] command (splitCorner state) = decodeSites cornerBoard.cells state := by
  funext p
  unfold assemblePatches ConstraintSystem.fill
  cases found : cornerOwner p with
  | none =>
    have absent : p ∉ cornerBoard.cells := fun present => (board_owned p).mp present found
    simp [decodeSites_outside _ _ absent, decodeSites_outside [] command List.not_mem_nil]
  | some i => exact decodeSites_encode_at _ _ ((corner_owns i p).mp found)

private def cornerSignals (signals : ∀ i : Fin 3, SiteBits (cornerPorts i).outlet) : Fin 32 :=
  encodeSites cornerBoard.outlet (ConstraintSystem.fill cornerOwner (fun _ => false)
    (fun i => decodeSites (cornerPorts i).outlet (signals i)))

def closedCornerFeedback (rule : Rule) : BoundaryMachine CornerStates (Fin 1) (Fin 32) where
  advance := (patchNetwork rule cornerOwner cornerPorts []).advance
  emit state := cornerSignals ((patchNetwork rule cornerOwner cornerPorts []).emit state)

private theorem outlet_reported : ∀ p ∈ cornerBoard.outlet,
    ∃ i, cornerOwner p = some i ∧ p ∈ (cornerPorts i).outlet := by
  have check : (cornerBoard.outlet.all fun q => (List.finRange 3).any fun i =>
      decide (cornerOwner q = some i ∧ q ∈ (cornerPorts i).outlet)) = true := by decide +kernel
  intro p present
  obtain ⟨i, _, checked⟩ := List.any_eq_true.mp (List.all_eq_true.mp check p present)
  exact ⟨i, of_decide_eq_true checked⟩

def closedCornerWiring (rule : Rule) : (closedCorner rule).Encoding (closedCornerFeedback rule) where
  encode := splitCorner
  emit_preserved state := by
    apply encodeSites_congr
    intro p present
    obtain ⟨i, owns, reports⟩ := outlet_reported p present
    have owned := (corner_owns i p).mp owns
    simp [ConstraintSystem.fill, owns, splitCorner, decodeSites_encode_at _ _ reports, decodeSites_encode_at _ _ owned,
      closedCornerFeedback, cornerSignals, closedCorner, patchNetwork, feedbackMachine, patchMachine]
  advance_preserved command state := by
    funext i
    change (patchNetwork rule cornerOwner cornerPorts []).advance command (splitCorner state) i = _
    rw [patchNetwork_advance rule cornerOwner cornerPorts [] cornerCover, split_assembled]
    apply encodeSites_congr
    intro p present
    have clear : decodeSites [] command = fun _ => false := funext fun _ => decodeSites_outside _ _ List.not_mem_nil
    change _ = decodeSites cornerBoard.cells (encodeSites cornerBoard.cells
      (step rule (fun q => decodeSites cornerBoard.cells state q || decodeSites [] command q))) p
    rw [decodeSites_encode_at _ _ (board_contains_slot i p present), clear]
    simp only [Bool.or_false]

def joinCorner (states : CornerStates) : Fin 256 :=
  encodeSites cornerBoard.cells (assemblePatches cornerOwner cornerPorts [] (0 : Fin 1) states)

theorem splitCorner_join (states : CornerStates) : splitCorner (joinCorner states) = states := by
  have roundTrip : ∀ (i : Fin 3) (raw : SiteBits (cornerPorts i).cells),
      encodeSites (cornerPorts i).cells (decodeSites (cornerPorts i).cells raw) = raw := by decide +kernel
  funext i
  rw [← roundTrip i (states i)]
  apply encodeSites_congr
  intro p present
  have owns := (corner_owns i p).mpr present
  simp [splitCorner, joinCorner, decodeSites_encode_at _ _ (board_contains_slot i p present), assemblePatches,
    ConstraintSystem.fill, owns]

theorem closedCorner_wiring_equivalent (rule : Rule) (a b : Fin 256) :
    (closedCornerFeedback rule).Equivalent (splitCorner a) (splitCorner b) ↔ (closedCorner rule).Equivalent a b := by
  let coding := closedCornerWiring rule
  have observe (state : Fin 256) (commands : List (Fin 1)) :
      (closedCornerFeedback rule).emit ((closedCornerFeedback rule).run (splitCorner state) commands) =
        (closedCorner rule).emit ((closedCorner rule).run state commands) := by
    change _ = _
    rw [show splitCorner state = coding.encode state by rfl, coding.run_preserved, coding.emit_preserved]
  constructor <;> intro same commands
  · rw [← observe a commands, ← observe b commands]
    exact same commands
  · rw [observe a commands, observe b commands]
    exact same commands

theorem closedCornerFeedback_exact_code (rule : Rule) (quotient : (closedCorner rule).FiniteBehavior classes)
    (a b : CornerStates) : quotient.code (joinCorner a) = quotient.code (joinCorner b) ↔
      (closedCornerFeedback rule).Equivalent a b := by
  rw [quotient.exactClass, ← closedCorner_wiring_equivalent, splitCorner_join, splitCorner_join]

/-- Convert the checked minimum of the monolithic board to an executable encoding of the three slots. -/
def encodeClosedCorner (rule : Rule) (quotient : (closedCorner rule).FiniteBehavior classes) :
    (closedCornerFeedback rule).Encoding quotient.machine where
  encode states := quotient.code (joinCorner states)
  emit_preserved states := by
    have applyOriginal := quotient.encoding.emit_preserved (joinCorner states)
    change quotient.machine.emit (quotient.code (joinCorner states)) = _ at applyOriginal
    rw [applyOriginal, ← (closedCornerWiring rule).emit_preserved (joinCorner states)]
    change (closedCornerFeedback rule).emit (splitCorner (joinCorner states)) = _
    rw [splitCorner_join]
  advance_preserved command states := by
    have source := quotient.encoding.advance_preserved command (joinCorner states)
    change quotient.machine.advance command (quotient.code (joinCorner states)) = _ at source
    rw [source]
    apply (quotient.exactClass _ _).mpr
    apply (closedCorner_wiring_equivalent rule _ _).mp
    change (closedCornerFeedback rule).Equivalent
      (splitCorner ((closedCorner rule).advance command (joinCorner states)))
      (splitCorner (joinCorner ((closedCornerFeedback rule).advance command states)))
    rw [splitCorner_join]
    have corresponding := (closedCornerWiring rule).advance_preserved command (joinCorner states)
    change (closedCornerFeedback rule).advance command (splitCorner (joinCorner states)) =
      splitCorner ((closedCorner rule).advance command (joinCorner states)) at corresponding
    rw [splitCorner_join] at corresponding
    rw [← corresponding]
    exact fun _ => rfl

theorem closedCornerFeedback_lower_bound (rule : Rule) (quotient : (closedCorner rule).FiniteBehavior classes)
    {target : BoundaryMachine (Fin m) (Fin 1) (Fin 32)}
    (encoding : (closedCornerFeedback rule).Encoding target) : classes ≤ m := by
  let packed := closedCornerWiring rule
  apply quotient.lower_bound (target := target)
  refine ⟨encoding.encode ∘ packed.encode, ?_, ?_⟩
  · intro state
    exact (encoding.emit_preserved (packed.encode state)).trans (packed.emit_preserved state)
  · intro command state
    exact (encoding.advance_preserved command (packed.encode state)).trans
      (congrArg encoding.encode (packed.advance_preserved command state))

def recodeCornerSlot (rule : Rule) (quotient : (openCorner rule).FiniteBehavior classes) (i : Fin 3) :
    Σ Summary : Type, Σ machine : BoundaryMachine Summary (SiteBits (cornerPorts i).inlet)
      (SiteBits (cornerPorts i).outlet), (patchMachine rule (cornerPorts i)).Encoding machine :=
  if core : i = 0 then by
    subst i
    exact ⟨Fin classes, quotient.machine, quotient.encoding⟩
  else ⟨SiteBits (cornerPorts i).cells, patchMachine rule (cornerPorts i), ⟨id, fun _ => rfl, fun _ _ => rfl⟩⟩

def cornerProductEncoding (rule : Rule) (quotient : (openCorner rule).FiniteBehavior classes) :
    (patchNetwork rule cornerOwner cornerPorts []).Encoding
      (feedbackMachine (fun i => (recodeCornerSlot rule quotient i).2.1)
        (patchWiring cornerOwner cornerPorts [])) :=
  feedbackEncodings (fun i => (recodeCornerSlot rule quotient i).2.2) (patchWiring cornerOwner cornerPorts [])

end CVLab
