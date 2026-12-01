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
