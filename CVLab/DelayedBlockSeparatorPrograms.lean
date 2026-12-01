import CVLab.NamedSeparatorGlue
import CVLab.DelayedBlockGraphPrograms

namespace CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding

open NamedSeparatorGlue (Expression Piece edgeWeight)
open NamedTreeCounts (Counted)
open TreeEncoding (weight image_capacity)

abbrev Closed (P : Piece 2 k r m) := (boundary : Fin k → Fin 2) × NamedSeparatorGlue.Witness P boundary

private def flatName : Fin k ⊕ Fin r → Fin (k+r) := Sum.elim (Fin.castAdd r) (Fin.natAdd k)

private theorem read_flat (boundary : Fin k → α) (states : Fin r → α) (i : Fin k ⊕ Fin r) :
    Fin.addCases boundary states (flatName i) = Sum.elim boundary states i := by
  cases i <;> simp [flatName]

/-- Boundary and private names occupy disjoint positions. Edge number, rather than
    the pair of endpoint positions, identifies a physical auxiliary on Life. -/
def edges (e : Expression k r m) : LifeIndependent.Edges (k+r) :=
  Array.ofFn fun i => let port := e.piece (fun (_ _ : Fin 2) => 0) i
    (flatName port.source,flatName port.target)

theorem edges_size (e : Expression k r m) : (edges e).size = m := Array.size_ofFn

def edgeIndex (e : Expression k r m) (i : Fin m) : Fin (edges e).size :=
  Fin.cast (edges_size e).symm i

theorem edge_read (e : Expression k r m) (full : Bool) (i : Fin m) :
    (edges e)[(edgeIndex e i).val] =
      let port := e.piece (weight full) i
      (flatName port.source,flatName port.target) := by
  have atIndex : (edges e)[(edgeIndex e i).val] =
      let port := e.piece (fun (_ _ : Fin 2) => 0) i
      (flatName port.source,flatName port.target) := Array.getElem_ofFn _
  exact atIndex.trans (congrArg (fun pair => (flatName pair.1,flatName pair.2))
    (e.piece_ports (fun (_ _ : Fin 2) => 0) (weight full) i))

private def toGraph (e : Expression k r m) (a : Closed (e.piece (weight full))) :
    GraphEncoding.State full (edges e) where
  states := Fin.addCases a.1 a.2.states
  marks := fun j => a.2.tickets (Fin.cast (edges_size e) j)
  allowed := fun j => by
    let i := Fin.cast (edges_size e) j
    let port := e.piece (weight full) i
    have same : (edges e)[j.val] = (flatName port.source,flatName port.target) := edge_read e full i
    rw [same]
    simp only [read_flat]
    have ok := a.2.valid i
    simpa only [edgeWeight,e.piece_weight] using ok

private def fromGraph (e : Expression k r m) (a : GraphEncoding.State full (edges e)) :
    Closed (e.piece (weight full)) :=
  ⟨fun j => a.states (j.castAdd r),
    ⟨fun j => a.states (j.natAdd k),fun i => a.marks (edgeIndex e i),
      fun i => by
        let port := e.piece (weight full) i
        have reads (v : Fin k ⊕ Fin r) :
            Sum.elim (fun j => a.states (j.castAdd r)) (fun j => a.states (j.natAdd k)) v =
              a.states (flatName v) := by cases v <;> rfl
        have ok := a.allowed (edgeIndex e i)
        rw [edge_read] at ok
        simpa only [edgeWeight,e.piece_weight,reads] using ok⟩⟩

private theorem fromGraph_toGraph (e : Expression k r m) (a : Closed (e.piece (weight full))) :
    fromGraph e (toGraph e a) = a := by
  have boundary : (fromGraph e (toGraph e a)).1 = a.1 := by
    funext j
    change Fin.addCases a.1 a.2.states (j.castAdd r) = a.1 j
    rw [Fin.addCases_left]
  apply Sigma.ext boundary
  have witnessEq {b c : Fin k → Fin 2} (eq : b = c) (x : NamedSeparatorGlue.Witness (e.piece (weight full)) b)
      (y : NamedSeparatorGlue.Witness (e.piece (weight full)) c) (states : x.states = y.states)
      (tickets : x.tickets = y.tickets) : HEq x y := by
    cases eq
    exact heq_of_eq (NamedSeparatorGlue.Witness.extensional _ _ states tickets)
  apply witnessEq boundary
  · funext j
    change Fin.addCases a.1 a.2.states (j.natAdd k) = a.2.states j
    rw [Fin.addCases_right]
  · rfl

private theorem toGraph_fromGraph (e : Expression k r m) (a : GraphEncoding.State full (edges e)) :
    toGraph e (fromGraph e a) = a := by
  apply GraphEncoding.State.extensional
  · funext j
    cases j using Fin.addCases <;> simp [toGraph,fromGraph]
  · rfl

def graphCatalog (full : Bool) (e : Expression k r m) : Counted (GraphEncoding.State full (edges e)) :=
  ((e.compile (weight full)).close).transport (toGraph e) (fromGraph e)
    (fromGraph_toGraph e) (toGraph_fromGraph e)

abbrev HighProgram (e : Expression k r m) := GraphEncoding.HighProgram (edges e)
abbrev LifeProgram (e : Expression k r m) := LifeIndependent.LifeProgram (edges e)

def highCatalog (e : Expression k r m) : Counted (HighProgram e) :=
  (graphCatalog false e).transport GraphEncoding.highProgram GraphEncoding.highState
    GraphEncoding.highState_program GraphEncoding.highProgram_state

def lifeCatalog (e : Expression k r m) : Counted (LifeProgram e) :=
  (graphCatalog true e).transport GraphEncoding.lifeProgram GraphEncoding.lifeState
    GraphEncoding.lifeState_program GraphEncoding.lifeProgram_state

theorem high_capacity (e : Expression k r m) (labels : Nat) :
    (∃ (encode : HighProgram e → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.decode) ↔ (highCatalog e).count ≤ labels :=
  image_capacity (highCatalog e).code Program.decode emptyConfig
    (fun a b => IndependentEncoding.program_decode_injective a b) labels

theorem life_capacity (e : Expression k r m) (labels : Nat) :
    (∃ (encode : LifeProgram e → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.decode) ↔ (lifeCatalog e).count ≤ labels :=
  image_capacity (lifeCatalog e).code Program.decode emptyConfig
    (fun a b => LifeIndependent.decode_injective (edges e) a b) labels

end CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding
