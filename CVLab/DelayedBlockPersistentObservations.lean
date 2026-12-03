import CVLab.NamedSeparatorEdgePatch
import CVLab.DelayedBlockSeparatorObserved
import CVLab.DelayedBlockOrdinalView

namespace CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding

open NamedSeparatorGlue (Expression EdgeFactors updateFactor uniformWeights prepareEdgePatch restrictedAccessFrom)
open NamedSeparatorGlue.VertexMasks (PathChart)
open TreeEncoding (weight)
open IndependentEncoding.Path (bitOf)

abbrev LifeMasks (e : Expression k r m) := Vector Mask (k+r+(edges e).size)

def auxName (e : Expression k r m) (edge : Fin m) :=
  LifeIndependent.auxiliary (k+r) (edgeIndex e edge)

def setAux (e : Expression k r m) (base : LifeMasks e) (edge : Fin m) (mask : Mask) : LifeMasks e :=
  base.set (auxName e edge).val mask (auxName e edge).isLt

private theorem setAux_pin (e : Expression k r m) (base : LifeMasks e) (edge : Fin m) (mask : Mask) :
    lifePin e (setAux e base edge mask) = lifePin e base := by
  funext i s
  have disjoint : k+r+edge.val ≠ i.val := by have := i.isLt; omega
  change ((base.set (k+r+edge.val) mask _)[i.val]).allows _ = base[i.val].allows _
  rw [Vector.getElem_set_ne _ _ disjoint]

private def factor (mask : Mask) (s t : Fin 2) : Nat :=
  NamedTreeCounts.acceptCount fun key : Fin (weight true s t) =>
    mask.allows (LifeIndependent.auxiliaryGlyph (bitOf s) (bitOf t) (key.val == 1))

private abbrev weights (e : Expression k r m) (base : LifeMasks e) :=
  uniformWeights e (weight true) (lifeTicket e base)

private theorem setAux_weights (e : Expression k r m) (base : LifeMasks e) (edge : Fin m) (mask : Mask) :
    updateFactor (weights e base) edge (factor mask) = weights e (setAux e base edge mask) := by
  funext i s t
  have hi := (auxName e i).isLt
  change (if i = edge then factor mask else factor (base.get (auxName e i))) s t =
    factor ((base.set (k+r+edge.val) mask _)[k+r+i.val]'hi) s t
  by_cases same : i = edge
  · subst i
    simp
  · have different : k+r+edge.val ≠ k+r+i.val := by
      intro h
      apply same
      exact Fin.ext (by omega)
    simp [same,Vector.getElem_set_ne _ _ different,auxName,LifeIndependent.auxiliary,edgeIndex,Vector.get]

/-- Reuse this preparation for different restrictions on one selected physical auxiliary. -/
structure LifeAuxPatch (e : Expression k r m) (base : LifeMasks e) (edge : Fin m) where
  access : (mask : Mask) → MaskAccess (edges e)
    (fun a => AllAllowed (setAux e base edge mask) (GraphEncoding.lifeProgram a).values.get)
  exact_access : ∀ mask, access mask = lifeMaskAccess e (setAux e base edge mask)

def prepareLifeAux (e : Expression k r m) (base : LifeMasks e) (edge : Fin m) : LifeAuxPatch e base edge :=
  let pins := privatePins (lifePin e base)
  let patch := prepareEdgePatch 2 e (weights e base) pins edge
  let finish (mask : Mask) (chart : PathChart (P := e.pieceWith (updateFactor (weights e base) edge (factor mask))) pins) :=
    let next := setAux e base edge mask
    let typed : PathChart (P := e.pieceWith (weights e next)) (privatePins (lifePin e next)) :=
      (setAux_pin e base edge mask).symm ▸ (setAux_weights e base edge mask ▸ chart)
    lifeMaskAccessFrom e next (restrictedAccessFrom e (weight true) (boundaryPins (lifePin e next))
      (privatePins (lifePin e next)) (lifeTicket e next) typed)
  ⟨fun mask => finish mask (patch.apply (factor mask)),fun mask => by
    dsimp only
    rw [patch.exact_compile]
    have align (w w' : EdgeFactors 2 m) (p p' : Fin (k+r) → Fin 2 → Bool)
        (hw : w = w') (hp : p = p') :
        (hp ▸ (hw ▸ PathChart.compile e w (privatePins p)) :
          PathChart (P := e.pieceWith w') (privatePins p')) = PathChart.compile e w' (privatePins p') := by
      subst w' p'
      rfl
    let next := setAux e base edge mask
    apply congrArg (fun c => lifeMaskAccessFrom e next (restrictedAccessFrom e (weight true)
      (boundaryPins (lifePin e next)) (privatePins (lifePin e next)) (lifeTicket e next) c))
    exact align _ _ _ _ (setAux_weights e base edge mask) (setAux_pin e base edge mask).symm⟩

private abbrev ViewBuilder (graph : LifeIndependent.Edges n) :=
  (problem : Problem (n+graph.size)) → problem = LifeIndependent.embed graph →
  (atlas : Atlas false) → (requests : List Observation) → (masks : Vector Mask (n+graph.size)) →
  (LifeIndependent.embed graph).observationMasks atlas requests = some masks →
  MaskAccess graph (fun a => AllAllowed masks (GraphEncoding.lifeProgram a).values.get) →
  TreeEncoding.OrdinalCatalog false
    (fun p : {p : LifeIndependent.LifeProgram graph // p.Matches requests} => p.val.decode)

private def buildView (graph : LifeIndependent.Edges n) : ViewBuilder graph :=
  fun problem layout atlas requests masks accepted ready =>
  let physical := ready.catalog.transportWhere GraphEncoding.lifeProgram GraphEncoding.lifeState
    GraphEncoding.lifeState_program GraphEncoding.lifeProgram_state (fun _ => Iff.rfl)
  let catalog := physical.transportWhere id id (fun _ => rfl) (fun _ => rfl)
    (compiledMasks (fun p : LifeIndependent.LifeProgram graph => p) atlas requests accepted)
  let values key := LifeIndependent.extend graph (ready.bits key) (fun j => ready.marks key j.val == 1)
  have agrees (key : Fin catalog.count) : values key = (catalog.code.unrank key).val.values.get := by
    let state := (ready.catalog.code.unrank key).val
    have bits : ready.bits key = state.bits := funext (ready.bits_exact key)
    have marks : ready.marks key = state.marks := funext (ready.marks_exact key)
    change LifeIndependent.extend graph (ready.bits key) _ = (GraphEncoding.lifeProgram state).values.get
    rw [bits,marks,GraphEncoding.lifeProgram,LifeIndependent.program_values]
  let view := TreeEncoding.OrdinalView.fromPrograms (fun key => (catalog.code.unrank key).val) values agrees
  ⟨catalog,⟨n+graph.size,problem.placements,values,fun key => by rw [layout]; exact view.legal key,
    fun key => by rw [layout]; exact view.decode_exact key⟩⟩

private abbrev observedViewFrom (e : Expression k r m) :=
  buildView (edges e) (LifeIndependent.embed (edges e)) rfl

private theorem observedViewFrom_catalog (e : Expression k r m) (atlas : Atlas false) (requests : List Observation)
    (masks : LifeMasks e) (accepted : (LifeIndependent.embed (edges e)).observationMasks atlas requests = some masks) :
    (observedViewFrom e atlas requests masks accepted (lifeMaskAccess e masks)).catalog = lifeObserved e atlas requests := by
  unfold lifeObserved withObservations
  split
  · rename_i missing
    rw [accepted] at missing
    contradiction
  · rename_i other again
    have eq := Option.some.inj (again.symm.trans accepted)
    subst other
    simp only [observedViewFrom,buildView,lifeMaskAccess_catalog]

/-- The returned view carries a proof of equality to full conditioning, including ordinal order. -/
abbrev CertifiedLifeView (e : Expression k r m) (atlas : Atlas false) (requests : List Observation) :=
  {view : TreeEncoding.OrdinalCatalog false (fun p : {p : LifeProgram e // p.Matches requests} => p.val.decode) //
    view.catalog = lifeObserved e atlas requests}

/-- Tables for all off-path subexpressions are materialized during preparation. -/
structure ObservedAuxPatch (e : Expression k r m) (atlas : Atlas false) (prior : List Observation) (edge : Fin m) where
  graph : LifeIndependent.Edges (k+r)
  graph_eq : graph = edges e
  problem : Problem (k+r+(edges e).size)
  layout_eq : problem = LifeIndependent.embed (edges e)
  base : LifeMasks e
  compiled : problem.observationMasks atlas prior = some base
  patch : LifeAuxPatch e base edge

def prepareObservedAux (e : Expression k r m) (atlas : Atlas false) (prior : List Observation) (edge : Fin m) :
    Option (ObservedAuxPatch e atlas prior edge) :=
  let problem := LifeIndependent.embed (edges e)
  (problem.observationMasks atlas prior).pbind fun base accepted =>
    some ⟨edges e,rfl,problem,rfl,base,accepted,prepareLifeAux e base edge⟩

/-- Use the stored arity for the runtime name lookup. The expression's edge array can be
    expensive to materialize just to obtain its size. -/
private def maskAtSize (size : Nat) (same : size = n) (obs : Observation) (atlas : Atlas high)
    (problem : Problem n) (name : Fin n) : Option Mask :=
  obs.maskAt atlas (same.symm ▸ problem : Problem size) (Fin.cast same.symm name)

private theorem maskAtSize_exact (size : Nat) (same : size = n) (obs : Observation) (atlas : Atlas high)
    (problem : Problem n) (name : Fin n) : maskAtSize size same obs atlas problem name = obs.maskAt atlas problem name := by
  cases same
  rfl

/-- A miss indicates a different name or an empty location. A hit can have zero capacity. -/
def ObservedAuxPatch.query {e : Expression k r m} (prepared : ObservedAuxPatch e atlas prior edge) (obs : Observation) :
    Option (CertifiedLifeView e atlas (prior ++ [obs])) :=
  let name := auxName e edge
  (maskAtSize (k+r+m) (congrArg (k+r+·) (edges_size e).symm) obs atlas prepared.problem name).pbind fun extra hit =>
    let mask := (prepared.base.get name).meet extra
    let next := setAux e prepared.base edge mask
    have ok : (LifeIndependent.embed (edges e)).observationMasks atlas (prior ++ [obs]) = some next := by
      rw [← prepared.layout_eq,Problem.observationMasks_push,prepared.compiled]
      exact obs.push_at atlas prepared.problem prepared.base name extra ((maskAtSize_exact _ _ _ _ _ _).symm.trans hit)
    let render : ViewBuilder (edges e) := prepared.graph_eq ▸ buildView prepared.graph
    some ⟨render prepared.problem prepared.layout_eq atlas _ next ok (prepared.patch.access mask),by
      have align {n : Nat} {a b : LifeIndependent.Edges n} (h : a = b) :
          (h ▸ buildView a : ViewBuilder b) = buildView b := by cases h; rfl
      simp only [render,align,prepared.layout_eq]
      rw [prepared.patch.exact_access]
      exact observedViewFrom_catalog e atlas _ next ok⟩

theorem ObservedAuxPatch.applicable (prepared : ObservedAuxPatch e atlas prior edge) (obs : Observation) :
    (prepared.query obs).isSome = (obs.maskAt atlas prepared.problem (auxName e edge)).isSome := by
  have law {α β : Type} (x : Option α) (f : (v : α) → x = some v → β) :
      (x.pbind fun v h => some (f v h)).isSome = x.isSome := by cases x <;> rfl
  unfold query
  exact (law _ _).trans (congrArg Option.isSome (maskAtSize_exact _ _ _ _ _ _))

end CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding
