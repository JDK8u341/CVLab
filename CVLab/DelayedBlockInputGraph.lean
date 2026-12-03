import CVLab.DelayedBlockSeparatorObserved
import CVLab.DelayedBlockRelabeledMasks
import CVLab.DelayedBlockOrdinalView

namespace CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding

open NamedSeparatorGlue (Expression)
open NamedTreeCounts (Counted)
open GraphEncoding (IndexMap Relabeling PreservesEndpoints)
open TreeEncoding (image_capacity)
variable {n : Nat} {target : LifeIndependent.Edges n}

private def castEdges (e : Expression k r m) (labels : IndexMap m count) : IndexMap (edges e).size count :=
  (edges_size e).symm ▸ labels

/-- Check a supplied expression against a directed multigraph in its original numbering. -/
def verifyInput (e : Expression k r m) (target : LifeIndependent.Edges n)
    (vertices : IndexMap (k+r) n) (arcs : IndexMap m target.size) :
    Option (Relabeling (edges e) target) :=
  GraphEncoding.verifyRelabeling (edges e) target vertices (castEdges e arcs)

theorem verifyInput_has (e : Expression k r m) (target : LifeIndependent.Edges n)
    (vertices : IndexMap (k+r) n) (arcs : IndexMap m target.size) :
    (verifyInput e target vertices arcs).isSome = true ↔
      vertices.Inverse ∧ (castEdges e arcs).Inverse ∧ PreservesEndpoints (edges e) target vertices (castEdges e arcs) :=
  GraphEncoding.verifyRelabeling_has (edges e) target vertices (castEdges e arcs)

private theorem castEdges_read (e : Expression k r m) (arcs : IndexMap m count)
    (i : Fin m) : (castEdges e arcs).toTarget.get (edgeIndex e i) = arcs.toTarget.get i := by
  have compare {a b : Nat} (same : a = b) (map : IndexMap a count) (i : Fin a) :
      (same ▸ map : IndexMap b count).toTarget.get (Fin.cast same i) = map.toTarget.get i := by
    cases same
    rfl
  exact compare (edges_size e).symm arcs i

theorem verifyInput_of_labels (e : Expression k r m) (target : LifeIndependent.Edges n)
    (vertices : IndexMap (k+r) n) (arcs : IndexMap m target.size) (v : vertices.Inverse) (a : arcs.Inverse)
    (correct : ∀ i, let edge := e.piece (fun (_ _ : Fin 2) => 0) i
      target[(arcs.toTarget.get i).val] =
        (vertices.toTarget.get (flatName edge.source),vertices.toTarget.get (flatName edge.target))) :
    (verifyInput e target vertices arcs).isSome = true := by
  apply (verifyInput_has e target vertices arcs).mpr
  have maps : (castEdges e arcs).Inverse := by
    have move {i j : Nat} (same : i = j) (map : IndexMap i target.size) (ok : map.Inverse) :
        (same ▸ map : IndexMap j target.size).Inverse := by
      cases same
      exact ok
    exact move _ arcs a
  refine ⟨v,maps,fun j => ?_⟩
  let i := Fin.cast (edges_size e) j
  have same : edgeIndex e i = j := Fin.ext rfl
  rw [← same]
  change (fun j : Fin target.size => target[j.val]) ((castEdges e arcs).toTarget.get (edgeIndex e i)) = _
  rw [castEdges_read]
  have ports : (edges e)[(edgeIndex e i).val] =
      let edge := e.piece (fun (_ _ : Fin 2) => 0) i
      (flatName edge.source,flatName edge.target) := Array.getElem_ofFn _
  rw [ports]
  exact correct i

theorem verifyInput_names (e : Expression k r m) (target : LifeIndependent.Edges n)
    (vertices : IndexMap (k+r) n) (arcs : IndexMap m target.size) (mapping : Relabeling (edges e) target)
    (accepted : verifyInput e target vertices arcs = some mapping) :
    mapping.vertex.rank = vertices.toTarget.get ∧
      ∀ i, mapping.edge.rank (edgeIndex e i) = arcs.toTarget.get i := by
  have laws := GraphEncoding.verifyRelabeling_maps _ _ _ _ _ accepted
  refine ⟨laws.1,fun i => ?_⟩
  rw [laws.2.2.1,castEdges_read]

/-- Local constraints and a prospective assignment in the original graph numbering.
    Tickets in this record have already been compacted within each filtered edge factor. -/
structure NamedInput (n m d : Nat) where
  weights : Fin m → Fin d → Fin d → Nat
  pins : Fin n → Fin d → Bool
  states : Fin n → Fin d
  tickets : Fin m → Nat

def numberedScore (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (data : NamedInput n target.size d) : NamedBalancedFold.Radix :=
  let vertex := mapping.vertex.rank
  let arc := mapping.edge.rank ∘ edgeIndex e
  e.closedScalar (data.weights ∘ arc)
    (fun i => data.pins (vertex (i.castAdd r))) (fun i => data.pins (vertex (i.natAdd k)))
    (fun i => data.states (vertex (i.castAdd r))) (fun i => data.states (vertex (i.natAdd k)))
    (data.tickets ∘ arc)

def highInputCatalog (e : Expression k r m) (mapping : Relabeling (edges e) target) :
    Counted (GraphEncoding.HighProgram target) :=
  (mapping.catalog (graphCatalog false e)).transport GraphEncoding.highProgram GraphEncoding.highState
    GraphEncoding.highState_program GraphEncoding.highProgram_state

def lifeInputCatalog (e : Expression k r m) (mapping : Relabeling (edges e) target) :
    Counted (LifeIndependent.LifeProgram target) :=
  (mapping.catalog (graphCatalog true e)).transport GraphEncoding.lifeProgram GraphEncoding.lifeState
    GraphEncoding.lifeState_program GraphEncoding.lifeProgram_state

theorem highInput_capacity (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (labels : Nat) :
    (∃ (encode : GraphEncoding.HighProgram target → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.decode) ↔ (highCatalog e).count ≤ labels :=
  image_capacity (highInputCatalog e mapping).code Program.decode emptyConfig
    (fun p q => IndependentEncoding.program_decode_injective p q) labels

theorem lifeInput_capacity (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (labels : Nat) :
    (∃ (encode : LifeIndependent.LifeProgram target → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.decode) ↔ (lifeCatalog e).count ≤ labels :=
  image_capacity (lifeInputCatalog e mapping).code Program.decode emptyConfig
    (fun p q => LifeIndependent.decode_injective target p q) labels

private def highInputMasked (mapping : Relabeling (edges e) target)
    (masks : Vector Mask n)
    (source : Counted {a : GraphEncoding.State false (edges e) //
      AllAllowed (mapping.highMasks masks) (GraphEncoding.highProgram a).values.get}) :
    Counted {p : GraphEncoding.HighProgram target // AllAllowed masks p.values.get} :=
  source.transportWhere (GraphEncoding.highProgram ∘ mapping.forward) (mapping.backward ∘ GraphEncoding.highState)
    (fun _ => by simp only [Function.comp_apply,GraphEncoding.highState_program,mapping.backward_forward])
    (fun _ => by simp only [Function.comp_apply,mapping.forward_backward,GraphEncoding.highProgram_state])
    (mapping.highMasks_exact masks)

private def lifeInputMasked (mapping : Relabeling (edges e) target)
    (masks : Vector Mask (n+target.size))
    (source : Counted {a : GraphEncoding.State true (edges e) //
      AllAllowed (mapping.lifeMasks masks) (GraphEncoding.lifeProgram a).values.get}) :
    Counted {p : LifeIndependent.LifeProgram target // AllAllowed masks p.values.get} :=
  source.transportWhere (GraphEncoding.lifeProgram ∘ mapping.forward) (mapping.backward ∘ GraphEncoding.lifeState)
    (fun _ => by simp only [Function.comp_apply,GraphEncoding.lifeState_program,mapping.backward_forward])
    (fun _ => by simp only [Function.comp_apply,mapping.forward_backward,GraphEncoding.lifeProgram_state])
    (mapping.lifeMasks_exact masks)

/-- Compile absolute observations in the target layout before pulling their masks back to the expression. -/
def highInputObserved (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (atlas : Atlas true) (requests : List Observation) :
    Counted {p : GraphEncoding.HighProgram target // p.Matches requests} :=
  withObservations (fun p : GraphEncoding.HighProgram target => p) atlas requests fun masks =>
    highInputMasked mapping masks (highMaskCatalog e (mapping.highMasks masks))

def lifeInputObserved (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (atlas : Atlas false) (requests : List Observation) :
    Counted {p : LifeIndependent.LifeProgram target // p.Matches requests} :=
  withObservations (fun p : LifeIndependent.LifeProgram target => p) atlas requests fun masks =>
    lifeInputMasked mapping masks (lifeMaskCatalog e (mapping.lifeMasks masks))

open TreeEncoding (OrdinalCatalog OrdinalView withObservedView withObservedView_catalog)
open IndependentEncoding (glyphOf)


open NamedSeparatorGlue (ConditionsHold TicketTest Witness restricted restricted_scalar ticketOffset)
open NamedTreeCounts (acceptCount Code)
open IndependentEncoding.Path (bitOf)

private abbrev InputTicketTest (full : Bool) (edgeCount : Nat) :=
  (i : Fin edgeCount) → (s t : Fin 2) → Fin (TreeEncoding.weight full s t) → Bool

private def namedPhysicalInput (full : Bool) (target : LifeIndependent.Edges n) (state : GraphEncoding.State full target)
    (pins : Fin n → Fin 2 → Bool) (test : InputTicketTest full target.size) :
    NamedInput n target.size 2 where
  weights := fun i s t => acceptCount (test i s t)
  pins := pins
  states := state.states
  tickets := fun i => ticketOffset (test i (state.states target[i.val].1) (state.states target[i.val].2))
    ⟨state.marks i,state.allowed i⟩

private theorem offsetSame {n : Nat} {testA testB : Fin n → Bool}
    (same : testA = testB) {a b : Fin n} (sameVal : a.val = b.val) :
    ticketOffset testA a = ticketOffset testB b := by
  cases same
  rw [Fin.ext sameVal]

private theorem numberedPhysicalScore (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (state : GraphEncoding.State full target) (pins : Fin n → Fin 2 → Bool) (tests : InputTicketTest full target.size)
    (test : TicketTest (e.piece (TreeEncoding.weight full)))
    (testsAgree : ∀ i s t ticket, test i s t ticket =
      tests (mapping.edge.rank (edgeIndex e i)) s t (Fin.cast (congrFun (congrFun (e.piece_weight _ i) s) t) ticket))
    (sourcePins : Fin (k+r) → Fin 2 → Bool) (pinsAgree : pins ∘ mapping.vertex.rank = sourcePins)
    (accepted : ConditionsHold (boundaryPins sourcePins) (privatePins sourcePins)
      test (fromGraph e (mapping.backward state))) :
    let source := restricted e (TreeEncoding.weight full) (boundaryPins sourcePins) (privatePins sourcePins) test
    numberedScore e mapping (namedPhysicalInput full target state pins tests) =
      ⟨source.count,(source.code.rank ⟨fromGraph e (mapping.backward state),accepted⟩).val⟩ := by
  let value := fromGraph e (mapping.backward state)
  have scalar := restricted_scalar e (TreeEncoding.weight full) (boundaryPins sourcePins)
    (privatePins sourcePins) test ⟨value,accepted⟩
  dsimp only at scalar
  refine Eq.trans ?_ scalar
  have weights (i : Fin m) (s t : Fin 2) :
      acceptCount (tests (mapping.edge.rank (edgeIndex e i)) s t) = acceptCount (test i s t) := by
    have same := congrFun (congrFun (e.piece_weight (TreeEncoding.weight full) i) s) t
    have cast_test {p q : Nat} (h : p = q) (original : Fin p → Bool) (mapped : Fin q → Bool)
        (matching : ∀ j, original j = mapped (Fin.cast h j)) : acceptCount mapped = acceptCount original := by
      cases h
      exact congrArg acceptCount (funext matching).symm
    exact cast_test same _ _ (testsAgree i s t)
  have tags (i : Fin m) :
      let j := mapping.edge.rank (edgeIndex e i)
      let port := e.piece (TreeEncoding.weight full) i
      (namedPhysicalInput full target state pins tests).tickets j =
        ticketOffset (test i (value.2.ports port.source) (value.2.ports port.target))
          ⟨value.2.tickets i,value.2.valid i⟩ := by
    let j := mapping.edge.rank (edgeIndex e i)
    let port := e.piece (TreeEncoding.weight full) i
    have names : target[j.val] =
        (mapping.vertex.rank (flatName port.source),mapping.vertex.rank (flatName port.target)) := by
      simpa only [j,edge_read e full] using mapping.endpoints (edgeIndex e i)
    have ports (a : Fin k ⊕ Fin r) :
        state.states (mapping.vertex.rank (flatName a)) = value.2.ports a := by
      cases a <;> rfl
    let a := value.2.ports port.source
    let b := value.2.ports port.target
    have sEq : state.states target[j.val].1 = a :=
      (congrArg (fun edge => state.states edge.1) names).trans (ports _)
    have tEq : state.states target[j.val].2 = b :=
      (congrArg (fun edge => state.states edge.2) names).trans (ports _)
    have mark (s t : Fin 2) (sEq : s = a) (tEq : t = b) (valid : state.marks j < TreeEncoding.weight full s t) :
        ticketOffset (tests j s t) ⟨state.marks j,valid⟩ =
          ticketOffset (test i a b) ⟨value.2.tickets i,value.2.valid i⟩ := by
      subst s t
      let matchWeight := congrFun (congrFun (e.piece_weight (TreeEncoding.weight full) i) a) b
      have swap {p q : Nat} (h : p = q) (original : Fin p → Bool) (mapped : Fin q → Bool)
          (matching : ∀ j, original j = mapped (Fin.cast h j)) (left : Fin q) (right : Fin p)
          (equal : left.val = right.val) : ticketOffset mapped left = ticketOffset original right := by
        cases h
        exact offsetSame (funext matching).symm equal
      exact swap matchWeight _ _ (testsAgree i a b) _ _ rfl
    exact mark _ _ sEq tEq (state.allowed j)
  have sameWeights : ((namedPhysicalInput full target state pins tests).weights ∘ mapping.edge.rank ∘ edgeIndex e) =
      (fun i s t => acceptCount (test i s t)) := funext fun i => funext fun s => funext fun t => weights i s t
  unfold numberedScore
  dsimp only
  change e.closedScalar _ (boundaryPins (pins ∘ mapping.vertex.rank)) (privatePins (pins ∘ mapping.vertex.rank))
    value.1 value.2.states _ = _
  rw [sameWeights,pinsAgree,show ((namedPhysicalInput full target state pins tests).tickets ∘ (mapping.edge.rank ∘ edgeIndex e)) =
    _ from funext tags]


private def observedInputsHigh (masks : Vector Mask n) (state : GraphEncoding.State false target) :
    NamedInput n target.size 2 :=
  namedPhysicalInput false target state (highPin masks) (fun _ _ _ _ => true)

private def observedInputsLife (masks : Vector Mask (n+target.size)) (state : GraphEncoding.State true target) :
    NamedInput n target.size 2 :=
  namedPhysicalInput true target state (fun i s =>
      (masks.get (LifeIndependent.vertex target.size i)).allows (glyphOf (bitOf s)))
    (fun j s t ticket => (masks.get (LifeIndependent.auxiliary n j)).allows
      (LifeIndependent.auxiliaryGlyph (bitOf s) (bitOf t) (ticket.val == 1)))

private def maskedHighCatalog (e : Expression k r m) (mapping : Relabeling (edges e) target) (masks : Vector Mask n) :=
  highInputMasked mapping masks (highMaskCatalog e (mapping.highMasks masks))

private def maskedLifeCatalog (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (masks : Vector Mask (n+target.size)) :=
  lifeInputMasked mapping masks (lifeMaskCatalog e (mapping.lifeMasks masks))

private theorem highMasked_score (e : Expression k r m) (mapping : Relabeling (edges e) target) (masks : Vector Mask n)
    (p : {p : GraphEncoding.HighProgram target // AllAllowed masks p.values.get}) :
    numberedScore e mapping (observedInputsHigh masks (GraphEncoding.highState p.val)) =
      ⟨(maskedHighCatalog e mapping masks).count,((maskedHighCatalog e mapping masks).code.rank p).val⟩ := by
  let state := GraphEncoding.highState p.val
  have allowed : AllAllowed (mapping.highMasks masks) (GraphEncoding.highProgram (mapping.backward state)).values.get := by
    apply (mapping.highMasks_exact masks _).mpr
    rw [mapping.forward_backward,GraphEncoding.highProgram_state]
    exact p.property
  have source := (high_exact e (mapping.highMasks masks) (fromGraph e (mapping.backward state))).mpr
    (by rw [toGraph_fromGraph]; exact allowed)
  have pins : highPin masks ∘ mapping.vertex.rank = highPin (mapping.highMasks masks) := by
    funext i s
    simp only [highPin,Function.comp_apply,mapping.highMasks_get]
  exact numberedPhysicalScore e mapping state (highPin masks) (fun _ _ _ _ => true) (allTickets e)
    (fun _ _ _ _ => rfl) (highPin (mapping.highMasks masks)) pins source

private theorem lifeMasked_score (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (masks : Vector Mask (n+target.size))
    (p : {p : LifeIndependent.LifeProgram target // AllAllowed masks p.values.get}) :
    numberedScore e mapping (observedInputsLife masks (GraphEncoding.lifeState p.val)) =
      ⟨(maskedLifeCatalog e mapping masks).count,((maskedLifeCatalog e mapping masks).code.rank p).val⟩ := by
  let state := GraphEncoding.lifeState p.val
  have allowed : AllAllowed (mapping.lifeMasks masks) (GraphEncoding.lifeProgram (mapping.backward state)).values.get := by
    apply (mapping.lifeMasks_exact masks _).mpr
    rw [mapping.forward_backward,GraphEncoding.lifeProgram_state]
    exact p.property
  have source := (life_exact e (mapping.lifeMasks masks) (fromGraph e (mapping.backward state))).mpr
    (by rw [toGraph_fromGraph]; exact allowed)
  let pin (i : Fin n) (s : Fin 2) := (masks.get (LifeIndependent.vertex target.size i)).allows (glyphOf (bitOf s))
  let tests : InputTicketTest true target.size := fun j s t ticket =>
    (masks.get (LifeIndependent.auxiliary n j)).allows
      (LifeIndependent.auxiliaryGlyph (bitOf s) (bitOf t) (ticket.val == 1))
  have pins : pin ∘ mapping.vertex.rank = lifePin e (mapping.lifeMasks masks) := by
    funext i s
    simp only [lifePin,pin,Function.comp_apply,mapping.lifeMasks_get,mapping.lifeNames_vertex]
  have edgesAgree (i : Fin m) (s t : Fin 2) (ticket : Fin ((e.piece (TreeEncoding.weight true) i).weight s t)) :
      lifeTicket e (mapping.lifeMasks masks) i s t ticket =
        tests (mapping.edge.rank (edgeIndex e i)) s t (Fin.cast (congrFun (congrFun (e.piece_weight _ i) s) t) ticket) := by
    simp only [lifeTicket,tests,mapping.lifeMasks_get,mapping.lifeNames_auxiliary,Fin.cast,Fin.val_mk]
  exact numberedPhysicalScore e mapping state pin tests (lifeTicket e (mapping.lifeMasks masks))
    edgesAgree (lifePin e (mapping.lifeMasks masks)) pins source

private theorem counted_eq {A : Type} (a b : Counted A) (same : ∀ x : A,
    (NamedBalancedFold.Radix.mk a.count (a.code.rank x).val) = ⟨b.count,(b.code.rank x).val⟩) : a = b := by
  classical
  have count : a.count = b.count := by
    by_cases present : Nonempty A
    · obtain ⟨x⟩ := present
      exact congrArg NamedBalancedFold.Radix.capacity (same x)
    · have za : a.count = 0 := by
        have : ¬ 0 < a.count := fun pos => present (a.nonempty.mp pos)
        omega
      have zb : b.count = 0 := by
        have : ¬ 0 < b.count := fun pos => present (b.nonempty.mp pos)
        omega
      exact za.trans zb.symm
  cases a with
  | mk ac ca =>
    cases b with
    | mk bc cb =>
      change ac = bc at count
      subst bc
      congr 1
      apply Code.eq_of_rank
      funext x
      exact Fin.ext (congrArg NamedBalancedFold.Radix.rank (same x))

/-- A numbered score equality gives equality of the physical HighLife codecs, including their ordinals. -/
theorem highInputObserved_eq_of_scores (a : Expression k r m) (b : Expression k' r' m')
    (lhs : Relabeling (edges a) target) (rhs : Relabeling (edges b) target)
    (same : ∀ data : NamedInput n target.size 2, numberedScore a lhs data = numberedScore b rhs data)
    (atlas : Atlas true) (requests : List Observation) :
    highInputObserved a lhs atlas requests = highInputObserved b rhs atlas requests := by
  unfold highInputObserved
  congr 1
  funext masks
  apply counted_eq
  intro p
  exact (highMasked_score a lhs masks p).symm.trans ((same _).trans (highMasked_score b rhs masks p))

/-- The full Life codec preserves the ordinal and each original directed edge's own selection. -/
theorem lifeInputObserved_eq_of_scores (a : Expression k r m) (b : Expression k' r' m')
    (lhs : Relabeling (edges a) target) (rhs : Relabeling (edges b) target)
    (same : ∀ data : NamedInput n target.size 2, numberedScore a lhs data = numberedScore b rhs data)
    (atlas : Atlas false) (requests : List Observation) :
    lifeInputObserved a lhs atlas requests = lifeInputObserved b rhs atlas requests := by
  unfold lifeInputObserved
  congr 1
  funext masks
  apply counted_eq
  intro p
  exact (lifeMasked_score a lhs masks p).symm.trans ((same _).trans (lifeMasked_score b rhs masks p))

private def highInputMaskedView (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (masks : Vector Mask n) : OrdinalCatalog true
      (fun p : {p : GraphEncoding.HighProgram target // AllAllowed masks p.values.get} => p.val.decode) :=
  let ready := highMaskAccess e (mapping.highMasks masks)
  let catalog := highInputMasked mapping masks ready.catalog
  let pick (key : Fin catalog.count) (i : Fin n) := glyphOf (ready.bits key (mapping.vertex.unrank i))
  ⟨catalog,OrdinalView.fromPrograms (fun key => (catalog.code.unrank key).val) pick (fun key => by
    funext i
    rw [show pick key i = glyphOf ((ready.catalog.code.unrank key).val.bits (mapping.vertex.unrank i))
      from congrArg glyphOf (ready.bits_exact key _)]
    exact (Vector.getElem_ofFn (f := fun j => glyphOf ((ready.catalog.code.unrank key).val.bits (mapping.vertex.unrank j))) i.isLt).symm)⟩

private def lifeGlyphs (target : LifeIndependent.Edges n) (bits : Fin n → Bool)
    (marks : Fin target.size → Nat) : LifeIndependent.Values target :=
  LifeIndependent.extend target bits (fun j => marks j.val == 1)

private def lifeInputMaskedView (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (masks : Vector Mask (n+target.size)) : OrdinalCatalog false
      (fun p : {p : LifeIndependent.LifeProgram target // AllAllowed masks p.values.get} => p.val.decode) :=
  let ready := lifeMaskAccess e (mapping.lifeMasks masks)
  let catalog := lifeInputMasked mapping masks ready.catalog
  let bits (key : Fin catalog.count) (i : Fin n) := ready.bits key (mapping.vertex.unrank i)
  let marks (key : Fin catalog.count) (i : Fin target.size) := ready.marks key (mapping.edge.unrank i)
  ⟨catalog,OrdinalView.fromPrograms (fun key => (catalog.code.unrank key).val)
    (fun key => lifeGlyphs target (bits key) (marks key)) (fun key => by
      let state := mapping.forward (ready.catalog.code.unrank key).val
      have exactBits : bits key = state.bits := funext fun i => ready.bits_exact key _
      have exactMarks : marks key = state.marks := funext fun i => ready.marks_exact key _
      change lifeGlyphs target (bits key) (marks key) = (GraphEncoding.lifeProgram state).values.get
      rw [exactBits,exactMarks,GraphEncoding.lifeProgram,LifeIndependent.program_values]
      rfl)⟩

/-- Query an ordinal in the original input layout using local projections of the count tables. -/
def highInputObservedView (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (atlas : Atlas true) (requests : List Observation) :
    OrdinalCatalog true (fun p : {p : GraphEncoding.HighProgram target // p.Matches requests} => p.val.decode) :=
  withObservedView (fun p : GraphEncoding.HighProgram target => p) atlas requests (highInputMaskedView e mapping)

def lifeInputObservedView (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (atlas : Atlas false) (requests : List Observation) :
    OrdinalCatalog false (fun p : {p : LifeIndependent.LifeProgram target // p.Matches requests} => p.val.decode) :=
  withObservedView (fun p : LifeIndependent.LifeProgram target => p) atlas requests (lifeInputMaskedView e mapping)

theorem highInputObservedView_catalog (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (atlas : Atlas true) (requests : List Observation) :
    (highInputObservedView e mapping atlas requests).catalog = highInputObserved e mapping atlas requests := by
  rw [highInputObservedView,withObservedView_catalog]
  unfold highInputObserved
  simp only [highInputMaskedView,highMaskAccess_catalog]

theorem lifeInputObservedView_catalog (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (atlas : Atlas false) (requests : List Observation) :
    (lifeInputObservedView e mapping atlas requests).catalog = lifeInputObserved e mapping atlas requests := by
  rw [lifeInputObservedView,withObservedView_catalog]
  unfold lifeInputObserved
  simp only [lifeInputMaskedView,lifeMaskAccess_catalog]

theorem highInputObserved_capacity (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (atlas : Atlas true) (requests : List Observation) (labels : Nat) :
    (∃ (encode : {p : GraphEncoding.HighProgram target // p.Matches requests} → Fin labels)
      (decode : Fin labels → Config), ∀ p, decode (encode p) = p.val.decode) ↔
      (highInputObserved e mapping atlas requests).count ≤ labels :=
  image_capacity (highInputObserved e mapping atlas requests).code (fun p => p.val.decode) emptyConfig
    (fun _ _ same => Subtype.ext (IndependentEncoding.program_decode_injective _ _ same)) labels

theorem lifeInputObserved_capacity (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (atlas : Atlas false) (requests : List Observation) (labels : Nat) :
    (∃ (encode : {p : LifeIndependent.LifeProgram target // p.Matches requests} → Fin labels)
      (decode : Fin labels → Config), ∀ p, decode (encode p) = p.val.decode) ↔
      (lifeInputObserved e mapping atlas requests).count ≤ labels :=
  image_capacity (lifeInputObserved e mapping atlas requests).code (fun p => p.val.decode) emptyConfig
    (fun _ _ same => Subtype.ext (LifeIndependent.decode_injective _ _ _ same)) labels

end CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding
