import CVLab.EndpointColors
import CVLab.IndexedEndpointGraph

namespace CVLab

open BoundaryMachine

/-- Cache one packed column per port while keeping the sparse table as the specification. -/
@[nospecialize] def cachedPortStep (ports : Nat) (columns : Array Nat) (pool : Nat) : Nat :=
  (List.finRange ports).foldr (fun p current =>
    if pool.testBit p.val then columns[p.val]! ||| current else current) 0

theorem cachedPortStep_exact (ports : Nat) (columns : Array Nat) (table : PortTable) (pool : Nat)
    (valid : ∀ p : Fin ports, columns[p.val]! = packPortColumn ports (portColumn table p)) :
    cachedPortStep ports columns pool = packedPortStep ports table pool := by
  simp only [cachedPortStep, packedPortStep, valid]

/-- Each reachable row stores a colored candidate set and its state in an already verified recognizer. -/
structure ColoredEndpointGraph (nodes classes : Nat) where
  masks : Array Nat
  states : Array (Fin classes)
  width : Nat
  targets : Array Nat

namespace ColoredEndpointGraph

variable {nodes classes : Nat} [NeZero nodes] [NeZero classes]

def mask (graph : ColoredEndpointGraph nodes classes) (state : Fin nodes) : Nat := graph.masks[state.val]!
def exactState (graph : ColoredEndpointGraph nodes classes) (state : Fin nodes) : Fin classes :=
  graph.states[state.val]!

def next (graph : ColoredEndpointGraph nodes classes) (label : Fin 128) (state : Fin nodes) : Fin nodes :=
  let raw := (graph.targets[state.val]! >>> (graph.width * label.val)) % 2 ^ graph.width
  ⟨raw % nodes, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne nodes))⟩

def observer (graph : ColoredEndpointGraph nodes classes) (left : Nat) : BoundaryMachine (Fin nodes) (Fin 128) Bool where
  emit := packedBoundaryAccepts left ∘ graph.mask
  advance := graph.next

@[nospecialize] def matchesCached (graph : ColoredEndpointGraph nodes classes)
    (ports : Nat) (cache : Array Nat) (state : Fin nodes) : Bool :=
  decide (cachedPortStep ports cache (graph.mask state) =
    packPortColumn ports ((List.finRange 128).map fun label => (label, graph.mask (graph.next label state))))

@[nospecialize] def matchesReference (graph : ColoredEndpointGraph nodes classes)
    (reference : BoundaryMachine (Fin classes) (Fin 128) Bool) (left : Nat) (state : Fin nodes) : Bool :=
  ((graph.observer left).emit state == reference.emit (graph.exactState state)) &&
    (List.finRange 128).all fun label =>
      graph.exactState (graph.next label state) == reference.advance label (graph.exactState state)

def coloredEncoding (graph : ColoredEndpointGraph nodes classes) (ports : Nat) (columns : Array Nat)
    (table : PortTable) (left : Nat)
    (tableBound : ∀ p : Fin ports, ∀ l m, (l,m) ∈ portColumn table p → m < 2 ^ ports)
    (cacheCorrect : ∀ p : Fin ports, columns[p.val]! = packPortColumn ports (portColumn table p))
    (stateBound : ∀ s, graph.mask s < 2 ^ ports)
    (checked : ∀ s, graph.matchesCached ports columns s = true) :
    (graph.observer left).Encoding (packedEndpointMachine ports table left) where
  encode := graph.mask
  emit_preserved _ := rfl
  advance_preserved label state := by
    apply packedPortStep_matches ports table _ _ tableBound (fun j => stateBound (graph.next j state)) _ label
    rw [← cachedPortStep_exact ports columns table (graph.mask state) cacheCorrect]
    exact of_decide_eq_true (checked state)

def referenceEncoding (graph : ColoredEndpointGraph nodes classes) (left : Nat)
    (reference : BoundaryMachine (Fin classes) (Fin 128) Bool)
    (checked : ∀ s, graph.matchesReference reference left s = true) :
    (graph.observer left).Encoding reference where
  encode := graph.exactState
  emit_preserved state := by
    have yes := checked state
    simp only [matchesReference, Bool.and_eq_true] at yes
    exact (beq_iff_eq.mp yes.1).symm
  advance_preserved label state := by
    have yes := checked state
    simp only [matchesReference, Bool.and_eq_true] at yes
    exact (beq_iff_eq.mp (List.all_eq_true.mp yes.2 label (mem_finRange label))).symm

theorem sameLanguage (graph : ColoredEndpointGraph nodes classes) (ports : Nat) (columns : Array Nat)
    (table : PortTable) (left right : Nat) (reference : BoundaryMachine (Fin classes) (Fin 128) Bool)
    (tableBound : ∀ p : Fin ports, ∀ l m, (l,m) ∈ portColumn table p → m < 2 ^ ports)
    (cacheCorrect : ∀ p : Fin ports, columns[p.val]! = packPortColumn ports (portColumn table p))
    (stateBound : ∀ s, graph.mask s < 2 ^ ports)
    (moves : ∀ s, graph.matchesCached ports columns s = true)
    (agreement : ∀ s, graph.matchesReference reference left s = true)
    (refStart : Fin classes) (start : Fin nodes)
    (colorStart : graph.mask start = right) (exactStart : graph.exactState start = refStart)
    (word : List (Fin 128)) :
    (packedEndpointMachine ports table left).emit ((packedEndpointMachine ports table left).run right word) =
      reference.emit (reference.run refStart word) := by
  let color := graph.coloredEncoding ports columns table left tableBound cacheCorrect stateBound moves
  let exact := graph.referenceEncoding left reference agreement
  have colorRun := color.run_preserved start word
  have exactRun := exact.run_preserved start word
  change (packedEndpointMachine ports table left).run (graph.mask start) word = _ at colorRun
  change reference.run (graph.exactState start) word = _ at exactRun
  rw [colorStart] at colorRun
  rw [exactStart] at exactRun
  rw [colorRun, exactRun, color.emit_preserved, exact.emit_preserved]

end ColoredEndpointGraph

end CVLab
