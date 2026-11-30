import CVLab.DrivenCorner
import CVLab.ForbiddenBounds

namespace CVLab

/-- A central rectangle, three independently observed single-cell slots, and one ambient driver. -/
def fourSlotBoard : PatchPorts where
  cells := cornerBoard.cells ++ [(2,1)]
  inlet := [(2,4)]
  outlet := [(0,2), (1,0), (1,1), (1,2), (2,2), (1,3), (2,1)]

def fourSlotSource (rule : Rule) : BoundaryMachine (Fin 512) (Fin 2) (Fin 128) :=
  patchMachine rule fourSlotBoard

def fourSlotSeeds : List (Fin 512) :=
  drivenSeeds.map fun seed => ⟨seed.val, by have := seed.isLt; omega⟩

private def fourSlotPort (symbol : Fin 128) (port : Nat) : Nat :=
  if port = 0 then symbol.val % 16 else (symbol.val / 2 ^ (port + 3)) % 2

def fourSlotSingleView (port : Fin 4) (symbol : Fin 128) : Nat := fourSlotPort symbol port.val

/-- Indices enumerate pairs lexicographically, with zero denoting the core. -/
def fourSlotView (index : Fin 6) (symbol : Fin 128) : Nat :=
  let (a, b) := (#[(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)] : Array (Nat × Nat))[index.val]!
  fourSlotPort symbol a + 16 * fourSlotPort symbol b

theorem fourSlot_transfer (rule : Rule) (states : List (Fin 512))
    (reached : (fourSlotSource rule).reachableStates fourSlotSeeds = states) (views : List (Fin 128 → Nat)) (bound : Nat)
    (complete :
      let indexed := (fourSlotSource rule).restrictClosed states ((fourSlotSource rule).reachable_list_closed _ _ reached)
      indexed.CompleteWindows indexed.emit (List.finRange states.length) views bound) :
    let source := fourSlotSource rule
    source.CompleteWindows source.emit states views bound := by
  let source := fourSlotSource rule
  have closed := source.reachable_list_closed _ _ reached
  let indexed := source.restrictClosed states closed
  have transfer {Visible : Type} [DecidableEq Visible] (read : Fin 128 → Visible) (word : List Visible) :
      indexed.WireAllowed (read ∘ indexed.emit) (List.finRange states.length) word ↔
        source.WireAllowed (read ∘ source.emit) states word :=
    source.restrictClosed_wire_language states closed read word
  have full (word : List (Fin 128)) : indexed.WireAllowed indexed.emit (List.finRange states.length) word ↔
      source.WireAllowed source.emit states word := transfer id word
  change indexed.CompleteWindows indexed.emit (List.finRange states.length) views bound at complete
  change source.CompleteWindows source.emit states views bound
  simpa only [BoundaryMachine.CompleteWindows, transfer, full] using complete

end CVLab
