import CVLab.NamedRingCounts
import CVLab.DelayedBlockGraphPrograms

namespace CVLab.DelayedBlocks.Dense.Named.RingEncoding

open IndependentEncoding.Path (bitOf)
open TreeEncoding (weight image_capacity)
open NamedBoundaryChain (Table)
open NamedBoundaryChain.Ring (next)
open NamedTreeCounts (Counted)

/-- Each ring edge has an independent identity, including the closing edge. -/
def edges (n : Nat) : LifeIndependent.Edges (n+1) :=
  Array.ofFn fun i : Fin (n+1) => (i,next i)

theorem edges_size (n : Nat) : (edges n).size = n+1 := Array.size_ofFn

def edgeIndex (n : Nat) (i : Fin (n+1)) : Fin (edges n).size :=
  Fin.cast (edges_size n).symm i

theorem edge_read (n : Nat) (i : Fin (n+1)) :
    (edges n)[(edgeIndex n i).val] = (i,next i) :=
  Array.getElem_ofFn _

abbrev State (full : Bool) (n : Nat) :=
  NamedBoundaryChain.Ring.Assignment (fun _ : Fin (n+1) => weight full)

def State.bits (a : State full n) : Fin (n+1) → Bool := fun i => bitOf (a.states i)

private def toGraph (a : State full n) : GraphEncoding.State full (edges n) where
  states := a.states
  marks := fun j => a.marks (Fin.cast (edges_size n) j)
  allowed := fun j => by
    let i := Fin.cast (edges_size n) j
    have edge : (edges n)[j.val] = (i,next i) := edge_read n i
    rw [edge]
    exact a.allowed i

private def fromGraph (a : GraphEncoding.State full (edges n)) : State full n where
  states := a.states
  marks := fun i => a.marks (edgeIndex n i)
  allowed := fun i => by
    have okay := a.allowed (edgeIndex n i)
    rw [edge_read] at okay
    exact okay

private theorem fromGraph_toGraph (a : State full n) : fromGraph (toGraph a) = a :=
  NamedBoundaryChain.Ring.Assignment.extensional _ _ rfl rfl

private theorem toGraph_fromGraph (a : GraphEncoding.State full (edges n)) : toGraph (fromGraph a) = a :=
  GraphEncoding.State.extensional _ _ rfl rfl

theorem State.independent (a : State full n) :
    IndependentEncoding.Independent (edges n).toList a.bits :=
  (toGraph a).independent

abbrev HighProgram (n : Nat) := GraphEncoding.HighProgram (edges n)
abbrev LifeProgram (n : Nat) := LifeIndependent.LifeProgram (edges n)

def highProgram (a : State false n) : HighProgram n := GraphEncoding.highProgram (toGraph a)

def highState (p : HighProgram n) : State false n := fromGraph (GraphEncoding.highState p)

theorem highState_program (a : State false n) : highState (highProgram a) = a := by
  rw [highState,highProgram,GraphEncoding.highState_program,fromGraph_toGraph]

theorem highProgram_state (p : HighProgram n) : highProgram (highState p) = p := by
  rw [highProgram,highState,toGraph_fromGraph,GraphEncoding.highProgram_state]

def lifeBits (p : LifeProgram n) : Fin (n+1) → Bool := GraphEncoding.lifeBits p

def lifeProgram (a : State true n) : LifeProgram n := GraphEncoding.lifeProgram (toGraph a)

def lifeState (p : LifeProgram n) : State true n := fromGraph (GraphEncoding.lifeState p)

theorem lifeState_program (a : State true n) : lifeState (lifeProgram a) = a := by
  rw [lifeState,lifeProgram,GraphEncoding.lifeState_program,fromGraph_toGraph]

theorem lifeProgram_state (p : LifeProgram n) : lifeProgram (lifeState p) = p := by
  rw [lifeProgram,lifeState,toGraph_fromGraph,GraphEncoding.lifeProgram_state]

private def stateCatalog (full : Bool) (n : Nat) : Counted (State full n) :=
  NamedBoundaryChain.Ring.catalog (fun _ : Fin (n+1) => weight full)

def highCatalog (n : Nat) : Counted (HighProgram n) :=
  (stateCatalog false n).transport highProgram highState highState_program highProgram_state

def lifeCatalog (n : Nat) : Counted (LifeProgram n) :=
  (stateCatalog true n).transport lifeProgram lifeState lifeState_program lifeProgram_state

/-- The physical ring count does not need to construct any layout, filter table or witness. -/
def count (full : Bool) (n : Nat) : Nat :=
  ((Table.tabulate (weight full)).fastPow (n+1)).trace

theorem highCatalog_count (n : Nat) : (highCatalog n).count = count false n :=
  NamedBoundaryChain.Ring.catalog_homogeneous_count (weight false) n

theorem lifeCatalog_count (n : Nat) : (lifeCatalog n).count = count true n :=
  NamedBoundaryChain.Ring.catalog_homogeneous_count (weight true) n

theorem high_capacity (n labels : Nat) :
    (∃ (encode : HighProgram n → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.decode) ↔ count false n ≤ labels := by
  rw [← highCatalog_count]
  exact image_capacity (highCatalog n).code Program.decode emptyConfig
    (fun a b => IndependentEncoding.program_decode_injective a b) labels

theorem life_capacity (n labels : Nat) :
    (∃ (encode : LifeProgram n → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.decode) ↔ count true n ≤ labels := by
  rw [← lifeCatalog_count]
  exact image_capacity (lifeCatalog n).code Program.decode emptyConfig
    (fun a b => LifeIndependent.decode_injective (edges n) a b) labels

end CVLab.DelayedBlocks.Dense.Named.RingEncoding
