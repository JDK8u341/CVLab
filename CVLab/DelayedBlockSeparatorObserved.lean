import CVLab.DelayedBlockSeparatorPrograms
import CVLab.NamedSeparatorRestrictions
import CVLab.DelayedBlockNamedObservations

namespace CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding

open IndependentEncoding (glyphOf)
open IndependentEncoding.Path (bitOf)
open NamedSeparatorGlue (Expression TicketTest NamesAllowed ConditionsHold restricted)
open NamedTreeCounts (Counted)
open TreeEncoding (weight image_capacity)

private def boundaryPins (test : Fin (k+r) → Fin 2 → Bool) : Fin k → Fin 2 → Bool :=
  fun i => test (i.castAdd r)

private def privatePins (test : Fin (k+r) → Fin 2 → Bool) : Fin r → Fin 2 → Bool :=
  fun i => test (i.natAdd k)

private theorem names_exact (e : Expression k r m) (a : Closed (e.piece (weight full)))
    (test : Fin (k+r) → Fin 2 → Bool) :
    NamesAllowed (boundaryPins test) (privatePins test) a ↔
      ∀ i, test i ((toGraph e a).states i) = true := by
  constructor
  · intro ⟨boundary,interior⟩ i
    cases i using Fin.addCases with
    | left j => simpa only [toGraph,Fin.addCases_left] using boundary j
    | right j => simpa only [toGraph,Fin.addCases_right] using interior j
  · intro accepted
    exact ⟨fun i => by simpa only [toGraph,Fin.addCases_left] using accepted (i.castAdd r),
      fun i => by simpa only [toGraph,Fin.addCases_right] using accepted (i.natAdd k)⟩

private def highPin (masks : Vector Mask (k+r)) (i : Fin (k+r)) (s : Fin 2) : Bool :=
  (masks.get i).allows (glyphOf (bitOf s))

private def allTickets (e : Expression k r m) : TicketTest (e.piece (weight false)) := fun _ _ _ _ => true

private theorem high_exact (e : Expression k r m) (masks : Vector Mask (k+r))
    (a : Closed (e.piece (weight false))) :
    ConditionsHold (boundaryPins (highPin masks)) (privatePins (highPin masks)) (allTickets e) a ↔
      AllAllowed masks (GraphEncoding.highProgram (toGraph e a)).values.get := by
  have value (i : Fin (k+r)) :
      (GraphEncoding.highProgram (toGraph e a)).values.get i = glyphOf (bitOf ((toGraph e a).states i)) :=
    Vector.getElem_ofFn i.isLt
  unfold ConditionsHold
  rw [names_exact e a]
  constructor
  · intro pass i
    rw [value]
    exact pass.1 i
  · intro pass
    exact ⟨fun i => by unfold highPin; rw [← value i]; exact pass i,fun _ => rfl⟩

private def lifePin (e : Expression k r m) (masks : Vector Mask (k+r+(edges e).size))
    (i : Fin (k+r)) (s : Fin 2) : Bool :=
  (masks.get (LifeIndependent.vertex (edges e).size i)).allows (glyphOf (bitOf s))

private def lifeTicket (e : Expression k r m) (masks : Vector Mask (k+r+(edges e).size)) :
    TicketTest (e.piece (weight true)) :=
  fun i s t ticket =>
    (masks.get (LifeIndependent.auxiliary (k+r) (edgeIndex e i))).allows
      (LifeIndependent.auxiliaryGlyph (bitOf s) (bitOf t) (ticket.val == 1))

private theorem life_exact (e : Expression k r m) (masks : Vector Mask (k+r+(edges e).size))
    (a : Closed (e.piece (weight true))) :
    ConditionsHold (boundaryPins (lifePin e masks)) (privatePins (lifePin e masks)) (lifeTicket e masks) a ↔
      AllAllowed masks (GraphEncoding.lifeProgram (toGraph e a)).values.get := by
  let g := toGraph e a
  let read := (GraphEncoding.lifeProgram g).values.get
  have vertex (i : Fin (k+r)) :
      read (LifeIndependent.vertex (edges e).size i) = glyphOf (bitOf (g.states i)) := by
    unfold read GraphEncoding.lifeProgram
    rw [LifeIndependent.program_values,LifeIndependent.extend_vertex]
    rfl
  have ports (v : Fin k ⊕ Fin r) : g.states (flatName v) = a.2.ports v := by
    cases v <;> simp [g,flatName,toGraph,NamedSeparatorGlue.Witness.ports]
  have aux (i : Fin m) :
      read (LifeIndependent.auxiliary (k+r) (edgeIndex e i)) =
        let p := e.piece (weight true) i
        LifeIndependent.auxiliaryGlyph (bitOf (a.2.ports p.source)) (bitOf (a.2.ports p.target))
          (a.2.tickets i == 1) := by
    unfold read GraphEncoding.lifeProgram
    rw [LifeIndependent.program_values,
      LifeIndependent.extend_auxiliaryGlyph (edges e) g.bits (fun j => g.marks j == 1) (edgeIndex e i),
      edge_read e true]
    simp only [GraphEncoding.State.bits,ports]
    rfl
  change ConditionsHold (boundaryPins (lifePin e masks)) (privatePins (lifePin e masks)) (lifeTicket e masks) a ↔
    AllAllowed masks read
  unfold ConditionsHold
  rw [names_exact e a]
  constructor
  · intro ⟨vertices,tickets⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change (masks.get (LifeIndependent.vertex (edges e).size j)).allows
        (read (LifeIndependent.vertex (edges e).size j)) = true
      rw [vertex]
      exact vertices j
    · let pos := Fin.cast (edges_size e) j
      have same : edgeIndex e pos = j := Fin.ext rfl
      change (masks.get (LifeIndependent.auxiliary (k+r) j)).allows
        (read (LifeIndependent.auxiliary (k+r) j)) = true
      rw [← same,aux]
      exact tickets pos
  · intro accepted
    refine ⟨fun i => ?_,fun i => ?_⟩
    · change (masks.get (LifeIndependent.vertex (edges e).size i)).allows (glyphOf (bitOf (g.states i))) = true
      rw [← vertex]
      exact accepted _
    · have h := accepted (LifeIndependent.auxiliary (k+r) (edgeIndex e i))
      rw [aux] at h
      exact h

def highObserved (e : Expression k r m) (atlas : Atlas true) (requests : List Observation) :
    Counted {p : HighProgram e // p.Matches requests} :=
  withObservations (fun p : HighProgram e => p) atlas requests fun masks =>
    (restricted e (weight false) (boundaryPins (highPin masks)) (privatePins (highPin masks)) (allTickets e)).transportWhere
      (GraphEncoding.highProgram ∘ toGraph e) (fromGraph e ∘ GraphEncoding.highState)
      (fun a => by simp only [Function.comp_apply,GraphEncoding.highState_program,fromGraph_toGraph])
      (fun p => by simp only [Function.comp_apply,toGraph_fromGraph,GraphEncoding.highProgram_state])
      (high_exact e masks)

def lifeObserved (e : Expression k r m) (atlas : Atlas false) (requests : List Observation) :
    Counted {p : LifeProgram e // p.Matches requests} :=
  withObservations (fun p : LifeProgram e => p) atlas requests fun masks =>
    (restricted e (weight true) (boundaryPins (lifePin e masks)) (privatePins (lifePin e masks)) (lifeTicket e masks)).transportWhere
      (GraphEncoding.lifeProgram ∘ toGraph e) (fromGraph e ∘ GraphEncoding.lifeState)
      (fun a => by simp only [Function.comp_apply,GraphEncoding.lifeState_program,fromGraph_toGraph])
      (fun p => by simp only [Function.comp_apply,toGraph_fromGraph,GraphEncoding.lifeProgram_state])
      (life_exact e masks)

theorem highObserved_capacity (e : Expression k r m) (atlas : Atlas true) (requests : List Observation)
    (labels : Nat) :
    (∃ (encode : {p : HighProgram e // p.Matches requests} → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.val.decode) ↔ (highObserved e atlas requests).count ≤ labels :=
  image_capacity (highObserved e atlas requests).code (fun p => p.val.decode) emptyConfig
    (fun _ _ same => Subtype.ext (IndependentEncoding.program_decode_injective _ _ same)) labels

theorem lifeObserved_capacity (e : Expression k r m) (atlas : Atlas false) (requests : List Observation)
    (labels : Nat) :
    (∃ (encode : {p : LifeProgram e // p.Matches requests} → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.val.decode) ↔ (lifeObserved e atlas requests).count ≤ labels :=
  image_capacity (lifeObserved e atlas requests).code (fun p => p.val.decode) emptyConfig
    (fun _ _ same => Subtype.ext (LifeIndependent.decode_injective _ _ _ same)) labels

end CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding
