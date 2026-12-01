import CVLab.DelayedBlockSeparatorObserved
import CVLab.DelayedBlockRelabeledMasks

namespace CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding

open NamedSeparatorGlue (Expression)
open NamedTreeCounts (Counted)
open GraphEncoding (IndexMap Relabeling PreservesEndpoints)
open TreeEncoding (image_capacity)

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

/-- Compile absolute observations in the target layout before pulling their masks back to the expression. -/
def highInputObserved (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (atlas : Atlas true) (requests : List Observation) :
    Counted {p : GraphEncoding.HighProgram target // p.Matches requests} :=
  withObservations (fun p : GraphEncoding.HighProgram target => p) atlas requests fun masks =>
    (highMaskCatalog e (mapping.highMasks masks)).transportWhere
      (GraphEncoding.highProgram ∘ mapping.forward) (mapping.backward ∘ GraphEncoding.highState)
      (fun _ => by simp only [Function.comp_apply,GraphEncoding.highState_program,mapping.backward_forward])
      (fun _ => by simp only [Function.comp_apply,mapping.forward_backward,GraphEncoding.highProgram_state])
      (mapping.highMasks_exact masks)

def lifeInputObserved (e : Expression k r m) (mapping : Relabeling (edges e) target)
    (atlas : Atlas false) (requests : List Observation) :
    Counted {p : LifeIndependent.LifeProgram target // p.Matches requests} :=
  withObservations (fun p : LifeIndependent.LifeProgram target => p) atlas requests fun masks =>
    (lifeMaskCatalog e (mapping.lifeMasks masks)).transportWhere
      (GraphEncoding.lifeProgram ∘ mapping.forward) (mapping.backward ∘ GraphEncoding.lifeState)
      (fun _ => by simp only [Function.comp_apply,GraphEncoding.lifeState_program,mapping.backward_forward])
      (fun _ => by simp only [Function.comp_apply,mapping.forward_backward,GraphEncoding.lifeProgram_state])
      (mapping.lifeMasks_exact masks)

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
