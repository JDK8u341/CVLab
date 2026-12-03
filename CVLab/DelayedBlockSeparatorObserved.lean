import CVLab.DelayedBlockSeparatorPrograms
import CVLab.NamedSeparatorRestrictions
import CVLab.DelayedBlockNamedObservations

namespace CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding

open IndependentEncoding (glyphOf)
open IndependentEncoding.Path (bitOf)
open NamedSeparatorGlue (Expression TicketTest NamesAllowed ConditionsHold ClosedAccess restricted restrictedAccess restrictedAccess_catalog)
open NamedTreeCounts (Counted)
open TreeEncoding (weight image_capacity)

def boundaryPins (test : Fin (k+r) → Fin 2 → Bool) : Fin k → Fin 2 → Bool :=
  fun i => test (i.castAdd r)

def privatePins (test : Fin (k+r) → Fin 2 → Bool) : Fin r → Fin 2 → Bool :=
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

def highPin (masks : Vector Mask n) (i : Fin n) (s : Fin 2) : Bool :=
  (masks.get i).allows (glyphOf (bitOf s))

def allTickets (e : Expression k r m) : TicketTest (e.piece (weight false)) := fun _ _ _ _ => true

theorem high_exact (e : Expression k r m) (masks : Vector Mask (k+r))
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

def lifePin (e : Expression k r m) (masks : Vector Mask (k+r+(edges e).size))
    (i : Fin (k+r)) (s : Fin 2) : Bool :=
  (masks.get (LifeIndependent.vertex (edges e).size i)).allows (glyphOf (bitOf s))

def lifeTicket (e : Expression k r m) (masks : Vector Mask (k+r+(edges e).size)) :
    TicketTest (e.piece (weight true)) :=
  fun i s t ticket =>
    (masks.get (LifeIndependent.auxiliary (k+r) (edgeIndex e i))).allows
      (LifeIndependent.auxiliaryGlyph (bitOf s) (bitOf t) (ticket.val == 1))

theorem life_exact (e : Expression k r m) (masks : Vector Mask (k+r+(edges e).size))
    (a : Closed (e.piece (weight true))) :
    ConditionsHold (boundaryPins (lifePin e masks)) (privatePins (lifePin e masks)) (lifeTicket e masks) a ↔
      AllAllowed masks (GraphEncoding.lifeProgram (toGraph e a)).values.get := by
  let g := toGraph e a
  let read := (GraphEncoding.lifeProgram g).values.get
  have vertex (i : Fin (k+r)) :
      read (LifeIndependent.vertex (edges e).size i) = glyphOf (bitOf (g.states i)) := by
    exact GraphEncoding.lifeProgram_vertex g i
  have ports (v : Fin k ⊕ Fin r) : g.states (flatName v) = a.2.ports v := by
    cases v <;> simp [g,flatName,toGraph,NamedSeparatorGlue.Witness.ports]
  have aux (i : Fin m) :
      read (LifeIndependent.auxiliary (k+r) (edgeIndex e i)) =
        let p := e.piece (weight true) i
        LifeIndependent.auxiliaryGlyph (bitOf (a.2.ports p.source)) (bitOf (a.2.ports p.target))
          (a.2.tickets i == 1) := by
    change (GraphEncoding.lifeProgram g).values.get (LifeIndependent.auxiliary (k+r) (edgeIndex e i)) = _
    rw [GraphEncoding.lifeProgram_auxiliary,edge_read e true]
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

private abbrev HighCondition (e : Expression k r m) (masks : Vector Mask (k+r))
    (a : GraphEncoding.State false (edges e)) :=
  AllAllowed masks (GraphEncoding.highProgram a).values.get

private abbrev LifeCondition (e : Expression k r m) (masks : Vector Mask (k+r+(edges e).size))
    (a : GraphEncoding.State true (edges e)) :=
  AllAllowed masks (GraphEncoding.lifeProgram a).values.get

private def highMaskCatalogFrom (e : Expression k r m) (masks : Vector Mask (k+r))
    (source : Counted {a : Closed (e.piece (weight false)) //
      ConditionsHold (boundaryPins (highPin masks)) (privatePins (highPin masks)) (allTickets e) a}) :
    Counted {a // HighCondition e masks a} :=
  source.transportWhere (toGraph e) (fromGraph e) (fromGraph_toGraph e) (toGraph_fromGraph e) (high_exact e masks)

private def lifeMaskCatalogFrom (e : Expression k r m) (masks : Vector Mask (k+r+(edges e).size))
    (source : Counted {a : Closed (e.piece (weight true)) //
      ConditionsHold (boundaryPins (lifePin e masks)) (privatePins (lifePin e masks)) (lifeTicket e masks) a}) :
    Counted {a // LifeCondition e masks a} :=
  source.transportWhere (toGraph e) (fromGraph e) (fromGraph_toGraph e) (toGraph_fromGraph e) (life_exact e masks)

def highMaskCatalog (e : Expression k r m) (masks : Vector Mask (k+r)) :
    Counted {a // HighCondition e masks a} :=
  highMaskCatalogFrom e masks
    (restricted e (weight false) (boundaryPins (highPin masks)) (privatePins (highPin masks)) (allTickets e))

def lifeMaskCatalog (e : Expression k r m) (masks : Vector Mask (k+r+(edges e).size)) :
    Counted {a // LifeCondition e masks a} :=
  lifeMaskCatalogFrom e masks
    (restricted e (weight true) (boundaryPins (lifePin e masks)) (privatePins (lifePin e masks)) (lifeTicket e masks))

structure MaskAccess (es : LifeIndependent.Edges n) (condition : GraphEncoding.State full es → Prop) where
  catalog : Counted {a // condition a}
  bits : Fin catalog.count → Fin n → Bool
  marks : Fin catalog.count → Fin es.size → Nat
  bits_exact : ∀ key i, bits key i = (catalog.code.unrank key).val.bits i
  marks_exact : ∀ key i, marks key i = (catalog.code.unrank key).val.marks i

def highMaskAccess (e : Expression k r m) (masks : Vector Mask (k+r)) : MaskAccess (edges e) (HighCondition e masks) :=
  let prepared := restrictedAccess e (weight false) (boundaryPins (highPin masks)) (privatePins (highPin masks))
    (allTickets e)
  ⟨highMaskCatalogFrom e masks prepared.catalog,fun key i => bitOf (prepared.state key i),
    fun key i => prepared.mark key (Fin.cast (edges_size e) i),
    fun key i => congrArg bitOf (prepared.state_exact key i),fun key i => prepared.mark_exact key (Fin.cast (edges_size e) i)⟩

private def castMarks {capacity m l : Nat} (same : m = l) (read : Fin capacity → Fin m → Nat) :
    Fin capacity → Fin l → Nat := same ▸ read

private theorem castMarks_read {capacity m l : Nat} (same : m = l) (read : Fin capacity → Fin m → Nat)
    (key : Fin capacity) (i : Fin l) : castMarks same read key i = read key (Fin.cast same.symm i) := by
  cases same
  rfl

def lifeMaskAccessFrom (e : Expression k r m) (masks : Vector Mask (k+r+(edges e).size))
    (prepared : ClosedAccess (e.piece (weight true)) (ConditionsHold (boundaryPins (lifePin e masks))
      (privatePins (lifePin e masks)) (lifeTicket e masks))) :
    MaskAccess (edges e) (LifeCondition e masks) :=
  ⟨lifeMaskCatalogFrom e masks prepared.catalog,fun key i => bitOf (prepared.state key i),
    castMarks (edges_size e).symm prepared.mark,
    fun key i => congrArg bitOf (prepared.state_exact key i),fun key i => (castMarks_read _ _ key i).trans (prepared.mark_exact key (Fin.cast (edges_size e) i))⟩

def lifeMaskAccess (e : Expression k r m) (masks : Vector Mask (k+r+(edges e).size)) :
    MaskAccess (edges e) (LifeCondition e masks) :=
  lifeMaskAccessFrom e masks (restrictedAccess e (weight true) (boundaryPins (lifePin e masks))
    (privatePins (lifePin e masks)) (lifeTicket e masks))

theorem highMaskAccess_catalog (e : Expression k r m) (masks : Vector Mask (k+r)) :
    (highMaskAccess e masks).catalog = highMaskCatalog e masks := by
  simp [highMaskAccess,highMaskCatalog,restrictedAccess_catalog]

theorem lifeMaskAccess_catalog (e : Expression k r m) (masks : Vector Mask (k+r+(edges e).size)) :
    (lifeMaskAccess e masks).catalog = lifeMaskCatalog e masks := by
  simp [lifeMaskAccess,lifeMaskAccessFrom,lifeMaskCatalog,restrictedAccess_catalog]

def highObserved (e : Expression k r m) (atlas : Atlas true) (requests : List Observation) :
    Counted {p : HighProgram e // p.Matches requests} :=
  withObservations (fun p : HighProgram e => p) atlas requests fun masks =>
    (highMaskCatalog e masks).transportWhere GraphEncoding.highProgram GraphEncoding.highState
      GraphEncoding.highState_program GraphEncoding.highProgram_state (fun _ => Iff.rfl)

def lifeObserved (e : Expression k r m) (atlas : Atlas false) (requests : List Observation) :
    Counted {p : LifeProgram e // p.Matches requests} :=
  withObservations (fun p : LifeProgram e => p) atlas requests fun masks =>
    (lifeMaskCatalog e masks).transportWhere GraphEncoding.lifeProgram GraphEncoding.lifeState
      GraphEncoding.lifeState_program GraphEncoding.lifeProgram_state (fun _ => Iff.rfl)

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
