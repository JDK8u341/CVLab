import CVLab.DelayedBlockTreeOrdinalIndex
import CVLab.DelayedBlockOrdinalView
import CVLab.DelayedBlockTreePrograms
import CVLab.DelayedBlockNamedObservations

namespace CVLab.DelayedBlocks.Dense.Named.TreeEncoding

open NamedTreeCounts (Counted)
open IndependentEncoding (glyphOf)
open IndependentEncoding.Path (bitOf symbolOf bit_symbol symbol_bit)

variable {f : Shape}

def AllAllowed (masks : Vector Mask n) (pick : Fin n → Glyph) : Prop :=
  ∀ i, (masks.get i).allows (pick i) = true

private theorem condition_flat (a : State allLife f) (pins : Fin (f.size+1) → Fin 2 → Bool)
    (links : EdgeTests f) :
    a.condition pins links ↔
      (∀ i, pins i (symbolOf (a.bits i)) = true) ∧
      ∀ j, links j (symbolOf (a.bits (f.edgeSource j))) (symbolOf (a.bits j.succ)) (a.2.marks j) = true := by
  have root : symbolOf (a.bits 0) = a.1 := by
    change symbolOf (bitOf a.1) = a.1
    exact symbol_bit _
  simp only [bits_read_parent,bits_read_child,symbol_bit,State.condition]
  constructor
  · rintro ⟨h,p,e⟩
    refine ⟨fun i => ?_,e⟩
    cases i using Fin.cases with
    | zero => simpa only [root] using h
    | succ j => simpa only [bits_read_child,symbol_bit] using p j
  · rintro ⟨p,e⟩
    refine ⟨?_,?_,e⟩
    · simpa only [root] using p 0
    · intro j
      simpa only [bits_read_child,symbol_bit] using p j.succ

private def auxGlyph (parent child ticket : Bool) : Glyph :=
  if parent then Named.low else if child || ticket then Named.up else Named.low

private theorem extend_read_aux (es : LifeIndependent.Edges n) (bits : Fin n → Bool)
    (marks : Fin es.size → Bool) (j : Fin es.size) :
    LifeIndependent.extend es bits (fun key => marks key.val) (LifeIndependent.auxiliary n j) =
      auxGlyph (bits es[j.val].1) (bits es[j.val].2) (marks j) := by
  rw [LifeIndependent.extend_auxiliary]
  by_cases free : LifeIndependent.Free es bits j
  · rw [dif_pos free]
    rcases free with ⟨left,right⟩
    simp [auxGlyph,left,right]
  · rw [dif_neg free]
    cases h : bits es[j.val].1
    · have child : bits es[j.val].2 = true := by
        cases c : bits es[j.val].2
        · exact False.elim (free ⟨h,c⟩)
        · rfl
      simp [auxGlyph,h,child]
    · simp [auxGlyph,h]

private def highPins (masks : Vector Mask (f.size+1)) (i : Fin (f.size+1)) (s : Fin 2) :=
  (masks.get i).allows (glyphOf (bitOf s))

private def acceptEdges (f : Shape) : EdgeTests f := fun _ _ _ _ => true

private theorem highMasks_exact (masks : Vector Mask (f.size+1)) (a : State false f) :
    a.condition (highPins masks) (acceptEdges f) ↔ AllAllowed masks (highProgram a).values.get := by
  rw [condition_flat]
  have values : (highProgram a).values.get = fun i => glyphOf (a.bits i) := by
    funext i
    exact Vector.getElem_ofFn i.isLt
  rw [values]
  simp only [highPins,acceptEdges,bit_symbol,AllAllowed,implies_true,forall_const,and_true]

private def lifePins (f : Shape) (masks : Vector Mask (f.size+1+f.edges.size))
    (i : Fin (f.size+1)) (s : Fin 2) :=
  (masks.get (LifeIndependent.vertex f.edges.size i)).allows (glyphOf (bitOf s))

private theorem maskOffset (f : Shape) (masks : Vector Mask (f.size+1+f.edges.size)) :
    masks.toArray.size/2+1 = f.size+1 := by
  rw [masks.size_toArray,f.edges_size]
  omega

private def maskEdge (f : Shape) (masks : Vector Mask (f.size+1+f.edges.size)) (i : Fin f.size) :
    Fin (f.size+1+f.edges.size) :=
  ⟨masks.toArray.size/2+1+i.val,by rw [maskOffset,f.edges_size]; have := i.isLt; omega⟩

private theorem maskEdge_exact (f : Shape) (masks : Vector Mask (f.size+1+f.edges.size)) (i : Fin f.size) :
    maskEdge f masks i = LifeIndependent.auxiliary (f.size+1) (f.edgeIndex i) := by
  apply Fin.ext
  change masks.toArray.size/2+1+i.val = (f.size+1)+i.val
  rw [maskOffset]

private def lifeEdges (f : Shape) (canonical : Bool) (masks : Vector Mask (f.size+1+f.edges.size))
    (i : Fin f.size) (s t : Fin 2) (m : Nat) :=
  (masks.get (maskEdge f masks i)).allows
    (auxGlyph (bitOf s) (bitOf t) (canonical || m == 1))

private theorem lifeMasks_exact (f : Shape) (canonical : Bool) (masks : Vector Mask (f.size+1+f.edges.size))
    (a : State allLife f) :
    a.condition (lifePins f masks) (lifeEdges f canonical masks) ↔
      AllAllowed masks (LifeIndependent.extend f.edges a.bits
        (fun j => canonical || a.2.marks (f.indexOfEdge j.val) == 1)) := by
  rw [condition_flat]
  let marks : Fin f.edges.size → Bool := fun j => canonical || a.2.marks (f.indexOfEdge j) == 1
  let pick := LifeIndependent.extend f.edges a.bits (fun j => marks j.val)
  have atVertex (i : Fin (f.size+1)) :
      (masks.get (LifeIndependent.vertex f.edges.size i)).allows
          (pick (LifeIndependent.vertex f.edges.size i)) =
        lifePins f masks i (symbolOf (a.bits i)) := by
    rw [show pick (LifeIndependent.vertex f.edges.size i) = glyphOf (a.bits i) from
      LifeIndependent.extend_vertex _ _ _ _]
    simp only [lifePins,bit_symbol]
  have atEdge (i : Fin f.size) :
      (masks.get (LifeIndependent.auxiliary (f.size+1) (f.edgeIndex i))).allows
          (pick (LifeIndependent.auxiliary (f.size+1) (f.edgeIndex i))) =
        lifeEdges f canonical masks i (symbolOf (a.bits (f.edgeSource i))) (symbolOf (a.bits i.succ))
          (a.2.marks i) := by
    have localRead := extend_read_aux f.edges a.bits marks (f.edgeIndex i)
    rw [show f.edges[(f.edgeIndex i).val] = (f.edgeSource i,i.succ) from f.edge_read i] at localRead
    change _ = _
    unfold lifeEdges
    rw [maskEdge_exact]
    rw [show pick (LifeIndependent.auxiliary (f.size+1) (f.edgeIndex i)) = _ from localRead]
    simp only [bit_symbol,marks,Shape.indexOfEdge_edgeIndex]
  constructor
  · rintro ⟨v,e⟩ i
    change (masks.get i).allows (pick i) = true
    cases i using Fin.addCases
    case left j =>
      rw [show j.castAdd f.edges.size = LifeIndependent.vertex f.edges.size j from rfl,atVertex]
      exact v j
    case right j =>
      rw [show j.natAdd (f.size+1) = LifeIndependent.auxiliary (f.size+1) j from rfl,
        ← f.edgeIndex_indexOfEdge j,atEdge]
      simpa only [Shape.edgeIndex_indexOfEdge,Shape.indexOfEdge_edgeIndex] using e (f.indexOfEdge j)
  · intro accept
    change ∀ i, (masks.get i).allows (pick i) = true at accept
    exact ⟨fun i => (atVertex i).symm ▸ accept (LifeIndependent.vertex f.edges.size i),
      fun j => (atEdge j).symm ▸ accept (LifeIndependent.auxiliary (f.size+1) (f.edgeIndex j))⟩

private theorem rawLifeMasks_exact (masks : Vector Mask (f.size+1+f.edges.size)) (a : State true f) :
    a.condition (lifePins f masks) (lifeEdges f false masks) ↔ AllAllowed masks (lifeProgram a).values.get := by
  rw [lifeMasks_exact]
  unfold lifeProgram
  rw [LifeIndependent.program_values]
  rfl

private theorem canonicalMasks_exact (masks : Vector Mask (f.size+1+f.edges.size)) (a : State false f) :
    a.condition (lifePins f masks) (lifeEdges f true masks) ↔
      AllAllowed masks (canonicalProgram (highProgram a)).val.values.get := by
  rw [lifeMasks_exact]
  unfold canonicalProgram highProgram
  rw [LifeIndependent.program_values,IndependentEncoding.selected_chosen]
  rfl

private theorem rejectedMasks {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (atlas : Atlas high) (requests : List Observation)
    (compiled : problem.observationMasks atlas requests = none) :
    {w : W // (physical w).Matches requests} → False := by
  intro w
  have data := ((physical w.val).matches_iff requests).mp w.property
  have invalid := (problem.observationMasks_exact atlas requests _).mpr data
  rw [compiled] at invalid
  exact invalid

private theorem compiledMasks {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (atlas : Atlas high) (requests : List Observation)
    {masks : Vector Mask n} (compiled : problem.observationMasks atlas requests = some masks) (w : W) :
    AllAllowed masks (physical w).values.get ↔ (physical w).Matches requests := by
  have accepted := problem.observationMasks_exact atlas requests (physical w).values.get
  rw [compiled] at accepted
  exact accepted.trans ((physical w).matches_iff requests).symm

private def withObservations {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (atlas : Atlas high) (requests : List Observation)
    (certify : (masks : Vector Mask n) → Counted {w : W // AllAllowed masks (physical w).values.get}) :
    Counted {w : W // (physical w).Matches requests} :=
  match compiled : problem.observationMasks atlas requests with
  | none => Counted.empty (rejectedMasks physical atlas requests compiled)
  | some masks =>
    (certify masks).transportWhere id id (fun _ => rfl) (fun _ => rfl)
      (compiledMasks physical atlas requests compiled)

private def highMaskCatalog (masks : Vector Mask (f.size+1))
    (source : Counted {a : State false f // a.condition (highPins masks) (acceptEdges f)}) :
    Counted {p : HighProgram f // AllAllowed masks p.values.get} :=
  source.transportWhere highProgram highState highState_program highProgram_state (highMasks_exact masks)

private def lifeMaskCatalog (masks : Vector Mask (f.size+1+f.edges.size))
    (source : Counted {a : State true f // a.condition (lifePins f masks) (lifeEdges f false masks)}) :
    Counted {p : LifeProgram f // AllAllowed masks p.values.get} :=
  source.transportWhere lifeProgram lifeState lifeState_program lifeProgram_state (rawLifeMasks_exact masks)

private def canonicalMaskCatalog (masks : Vector Mask (f.size+1+f.edges.size))
    (source : Counted {a : State false f // a.condition (lifePins f masks) (lifeEdges f true masks)}) :
    Counted {p : CanonicalProgram f // AllAllowed masks p.val.values.get} :=
  source.transportWhere (canonicalProgram ∘ highProgram) (highState ∘ canonicalHigh)
    (fun a => by simp only [Function.comp_apply,canonicalHigh_program,highState_program])
    (fun p => by simp only [Function.comp_apply,highProgram_state,canonicalProgram_high])
    (canonicalMasks_exact masks)

def highObserved (f : Shape) (atlas : Atlas true) (requests : List Observation) :
    Counted {p : HighProgram f // p.Matches requests} :=
  withObservations (fun p : HighProgram f => p) atlas requests fun masks =>
    highMaskCatalog masks (restrictedStates false f (highPins masks) (acceptEdges f))

def lifeObserved (f : Shape) (atlas : Atlas false) (requests : List Observation) :
    Counted {p : LifeProgram f // p.Matches requests} :=
  withObservations (fun p : LifeProgram f => p) atlas requests fun masks =>
    lifeMaskCatalog masks (restrictedStates true f (lifePins f masks) (lifeEdges f false masks))

def canonicalObserved (f : Shape) (atlas : Atlas false) (requests : List Observation) :
    Counted {p : CanonicalProgram f // p.val.Matches requests} :=
  withObservations (fun p : CanonicalProgram f => p.val) atlas requests fun masks =>
    canonicalMaskCatalog masks (restrictedStates false f (lifePins f masks) (lifeEdges f true masks))

/-- Full decoding and direct finite-window queries over the same ordinal space. -/
structure OrdinalCatalog (high : Bool) {W : Type} (decode : W → Config) where
  catalog : Counted W
  view : OrdinalView high catalog.count (fun key => decode (catalog.code.unrank key))

private def withObservedView {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (atlas : Atlas high) (requests : List Observation)
    (prepare : (masks : Vector Mask n) →
      OrdinalCatalog high (fun w : {w : W // AllAllowed masks (physical w).values.get} => (physical w.val).decode)) :
    OrdinalCatalog high (fun w : {w : W // (physical w).Matches requests} => (physical w.val).decode) :=
  match compiled : problem.observationMasks atlas requests with
  | none =>
    let empty := Counted.empty (rejectedMasks physical atlas requests compiled)
    ⟨empty,
      OrdinalView.fromPrograms (problem := problem) (high := high)
        (fun key => physical (empty.code.unrank key).val) (fun key => key.elim0) (fun key => key.elim0)⟩
  | some masks =>
    let ready := prepare masks
    ⟨ready.catalog.transportWhere id id (fun _ => rfl) (fun _ => rfl)
      (compiledMasks physical atlas requests compiled), ready.view⟩

private theorem withObservedView_catalog {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (atlas : Atlas high) (requests : List Observation)
    (prepare : (masks : Vector Mask n) →
      OrdinalCatalog high (fun w : {w : W // AllAllowed masks (physical w).values.get} => (physical w.val).decode)) :
    (withObservedView physical atlas requests prepare).catalog =
      withObservations physical atlas requests (fun masks => (prepare masks).catalog) := by
  unfold withObservedView withObservations
  split <;> rfl

def highObservedView (f : Shape) (atlas : Atlas true) (requests : List Observation) :
    OrdinalCatalog true (fun p : {p : HighProgram f // p.Matches requests} => p.val.decode) :=
  withObservedView (fun p : HighProgram f => p) atlas requests fun masks =>
    let ready := prepareIndexedCondition false f (highPins masks) (acceptEdges f)
    ⟨highMaskCatalog masks ready.catalog,
      highStateView (fun key => (ready.catalog.code.unrank key).val) ready.bits ready.bits_exact⟩

def lifeObservedView (f : Shape) (atlas : Atlas false) (requests : List Observation) :
    OrdinalCatalog false (fun p : {p : LifeProgram f // p.Matches requests} => p.val.decode) :=
  withObservedView (fun p : LifeProgram f => p) atlas requests fun masks =>
    let ready := prepareIndexedCondition true f (lifePins f masks) (lifeEdges f false masks)
    ⟨lifeMaskCatalog masks ready.catalog,
      lifeStateViewUsing ready.nameCount ready.nameCount_exact (fun key => (ready.catalog.code.unrank key).val) ready.bits
        (fun key i => (ready.read key i.succ).mark) ready.bits_exact ready.mark_exact⟩

def canonicalObservedView (f : Shape) (atlas : Atlas false) (requests : List Observation) :
    OrdinalCatalog false (fun p : {p : CanonicalProgram f // p.val.Matches requests} => p.val.val.decode) :=
  withObservedView (fun p : CanonicalProgram f => p.val) atlas requests fun masks =>
    let ready := prepareIndexedCondition false f (lifePins f masks) (lifeEdges f true masks)
    ⟨canonicalMaskCatalog masks ready.catalog,
      canonicalStateViewUsing ready.nameCount ready.nameCount_exact (fun key => (ready.catalog.code.unrank key).val)
        ready.bits ready.bits_exact⟩

theorem highObservedView_catalog (f : Shape) (atlas : Atlas true) (requests : List Observation) :
    (highObservedView f atlas requests).catalog = highObserved f atlas requests := by
  unfold highObservedView highObserved
  rw [withObservedView_catalog]
  congr 1
  funext masks
  simp only [prepareIndexedCondition_catalog]

theorem lifeObservedView_catalog (f : Shape) (atlas : Atlas false) (requests : List Observation) :
    (lifeObservedView f atlas requests).catalog = lifeObserved f atlas requests := by
  unfold lifeObservedView lifeObserved
  rw [withObservedView_catalog]
  congr 1
  funext masks
  simp only [prepareIndexedCondition_catalog]

theorem canonicalObservedView_catalog (f : Shape) (atlas : Atlas false) (requests : List Observation) :
    (canonicalObservedView f atlas requests).catalog = canonicalObserved f atlas requests := by
  unfold canonicalObservedView canonicalObserved
  rw [withObservedView_catalog]
  congr 1
  funext masks
  simp only [prepareIndexedCondition_catalog]

theorem highObserved_capacity (f : Shape) (atlas : Atlas true) (requests : List Observation) (labels : Nat) :
    (∃ (encode : {p : HighProgram f // p.Matches requests} → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.val.decode) ↔ (highObserved f atlas requests).count ≤ labels :=
  image_capacity (highObserved f atlas requests).code (fun p => p.val.decode) emptyConfig
    (fun _ _ same => Subtype.ext (IndependentEncoding.program_decode_injective _ _ same)) labels

theorem lifeObserved_capacity (f : Shape) (atlas : Atlas false) (requests : List Observation) (labels : Nat) :
    (∃ (encode : {p : LifeProgram f // p.Matches requests} → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.val.decode) ↔ (lifeObserved f atlas requests).count ≤ labels :=
  image_capacity (lifeObserved f atlas requests).code (fun p => p.val.decode) emptyConfig
    (fun _ _ same => Subtype.ext (LifeIndependent.decode_injective _ _ _ same)) labels

theorem canonicalObserved_capacity (f : Shape) (atlas : Atlas false) (requests : List Observation) (labels : Nat) :
    (∃ (encode : {p : CanonicalProgram f // p.val.Matches requests} → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.val.val.decode) ↔ (canonicalObserved f atlas requests).count ≤ labels :=
  image_capacity (canonicalObserved f atlas requests).code (fun p => p.val.val.decode) emptyConfig
    (fun _ _ same => Subtype.ext (Subtype.ext (LifeIndependent.decode_injective _ _ _ same))) labels

end CVLab.DelayedBlocks.Dense.Named.TreeEncoding
