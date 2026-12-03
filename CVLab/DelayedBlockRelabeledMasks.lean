import CVLab.DelayedBlockGraphRelabel
import CVLab.DelayedBlockNamedObservations

namespace CVLab.DelayedBlocks.Dense.Named.GraphEncoding

open NamedTreeCounts (Code)
open IndependentEncoding (glyphOf)
open IndependentEncoding.Path (bitOf)

variable {A : LifeIndependent.Edges n} {B : LifeIndependent.Edges n'}

private def joinCodes (vertex : Code (Fin n) n') (edge : Code (Fin m) m') :
    Code (Fin (n+m)) (n'+m') where
  rank := Fin.addCases (fun i => (vertex.rank i).castAdd m') (fun j => (edge.rank j).natAdd n')
  unrank := Fin.addCases (fun i => (vertex.unrank i).castAdd m) (fun j => (edge.unrank j).natAdd n)
  left_inv := fun i => by cases i using Fin.addCases <;> simp [Code.left_inv]
  right_inv := fun i => by cases i using Fin.addCases <;> simp [Code.right_inv]

/-- Vertex slots and auxiliary slots are reindexed independently. -/
def Relabeling.lifeNames (mapping : Relabeling A B) : Code (Fin (n+A.size)) (n'+B.size) :=
  joinCodes mapping.vertex mapping.edge

@[simp] theorem Relabeling.lifeNames_vertex (mapping : Relabeling A B) (i : Fin n) :
    mapping.lifeNames.rank (LifeIndependent.vertex A.size i) = LifeIndependent.vertex B.size (mapping.vertex.rank i) := by
  simp [Relabeling.lifeNames,joinCodes,LifeIndependent.vertex]

@[simp] theorem Relabeling.lifeNames_auxiliary (mapping : Relabeling A B) (i : Fin A.size) :
    mapping.lifeNames.rank (LifeIndependent.auxiliary n i) = LifeIndependent.auxiliary n' (mapping.edge.rank i) := by
  simp [Relabeling.lifeNames,joinCodes,LifeIndependent.auxiliary]

private def pullMasks (index : Code (Fin n) m) (masks : Vector Mask m) : Vector Mask n :=
  .ofFn fun i => masks.get (index.rank i)

private theorem pullMasks_exact (index : Code (Fin n) m) (masks : Vector Mask m)
    (original : Fin n → Glyph) (target : Fin m → Glyph) (same : ∀ i, target (index.rank i) = original i) :
    AllAllowed (pullMasks index masks) original ↔ AllAllowed masks target := by
  have atIndex (i : Fin n) : (pullMasks index masks).get i = masks.get (index.rank i) := Vector.getElem_ofFn i.isLt
  constructor
  · intro allowed j
    have h := allowed (index.unrank j)
    rw [atIndex,← same,Code.right_inv] at h
    exact h
  · intro allowed i
    rw [atIndex,← same]
    exact allowed (index.rank i)

def Relabeling.highMasks (mapping : Relabeling A B) (masks : Vector Mask n') : Vector Mask n :=
  pullMasks mapping.vertex masks

def Relabeling.lifeMasks (mapping : Relabeling A B) (masks : Vector Mask (n'+B.size)) :
    Vector Mask (n+A.size) :=
  pullMasks mapping.lifeNames masks

@[simp] theorem Relabeling.highMasks_get (mapping : Relabeling A B) (masks : Vector Mask n')
    (i : Fin n) : (mapping.highMasks masks).get i = masks.get (mapping.vertex.rank i) :=
  Vector.getElem_ofFn i.isLt

@[simp] theorem Relabeling.lifeMasks_get (mapping : Relabeling A B) (masks : Vector Mask (n'+B.size))
    (i : Fin (n+A.size)) : (mapping.lifeMasks masks).get i = masks.get (mapping.lifeNames.rank i) :=
  Vector.getElem_ofFn i.isLt

private theorem highProgram_read (a : State false A) (i : Fin n) :
    (highProgram a).values.get i = glyphOf (a.bits i) :=
  Vector.getElem_ofFn i.isLt

theorem Relabeling.highMasks_exact (mapping : Relabeling A B) (masks : Vector Mask n')
    (a : State false A) :
    AllAllowed (mapping.highMasks masks) (highProgram a).values.get ↔
      AllAllowed masks (highProgram (mapping.forward a)).values.get := by
  apply pullMasks_exact
  intro i
  rw [highProgram_read,highProgram_read]
  simp only [State.bits,Relabeling.forward,Code.left_inv]

theorem Relabeling.lifeMasks_exact (mapping : Relabeling A B) (masks : Vector Mask (n'+B.size))
    (a : State true A) :
    AllAllowed (mapping.lifeMasks masks) (lifeProgram a).values.get ↔
      AllAllowed masks (lifeProgram (mapping.forward a)).values.get := by
  apply pullMasks_exact
  intro i
  cases i using Fin.addCases with
  | left i =>
    change (lifeProgram (mapping.forward a)).values.get (mapping.lifeNames.rank (LifeIndependent.vertex A.size i)) =
      (lifeProgram a).values.get (LifeIndependent.vertex A.size i)
    rw [mapping.lifeNames_vertex,lifeProgram_vertex,lifeProgram_vertex]
    simp only [State.bits,Relabeling.forward,Code.left_inv]
  | right j =>
    change (lifeProgram (mapping.forward a)).values.get
      (mapping.lifeNames.rank (LifeIndependent.auxiliary n j)) =
        (lifeProgram a).values.get (LifeIndependent.auxiliary n j)
    rw [mapping.lifeNames_auxiliary,lifeProgram_auxiliary,lifeProgram_auxiliary,mapping.endpoints]
    simp only [State.bits,Relabeling.forward,Code.left_inv]

end CVLab.DelayedBlocks.Dense.Named.GraphEncoding
