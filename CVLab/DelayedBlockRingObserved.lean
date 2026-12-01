import CVLab.DelayedBlockRingPrograms
import CVLab.DelayedBlockNamedObservations

namespace CVLab.DelayedBlocks.Dense.Named.RingEncoding

open IndependentEncoding (glyphOf)
open IndependentEncoding.Path (bitOf)
open NamedBoundaryChain.Ring (Test Assignment next restrictedCatalog)
open NamedTreeCounts (Counted)
open TreeEncoding (weight image_capacity)

private def highTest (masks : Vector Mask (n+1)) :
    Test (fun _ : Fin (n+1) => weight false) :=
  fun i s _ _ => (masks.get i).allows (glyphOf (bitOf s))

private theorem highTest_exact (masks : Vector Mask (n+1)) (a : State false n) :
    a.accepts (highTest masks) ↔ AllAllowed masks (highProgram a).values.get := by
  have read : (highProgram a).values.get = fun i => glyphOf (a.bits i) := by
    funext i
    exact Vector.getElem_ofFn i.isLt
  rw [read]
  rfl

private def lifeTest (n : Nat) (masks : Vector Mask (n+1+(edges n).size)) :
    Test (fun _ : Fin (n+1) => weight true) :=
  fun i s t ticket =>
    (masks.get (LifeIndependent.vertex (edges n).size i)).allows (glyphOf (bitOf s)) &&
    (masks.get (LifeIndependent.auxiliary (n+1) (edgeIndex n i))).allows
      (LifeIndependent.auxiliaryGlyph (bitOf s) (bitOf t) (ticket.val == 1))

private theorem lifeTest_exact (masks : Vector Mask (n+1+(edges n).size)) (a : State true n) :
    a.accepts (lifeTest n masks) ↔ AllAllowed masks (lifeProgram a).values.get := by
  let values := (lifeProgram a).values.get
  have vertex (i : Fin (n+1)) : values (LifeIndependent.vertex (edges n).size i) = glyphOf (a.bits i) := by
    unfold values lifeProgram GraphEncoding.lifeProgram
    rw [LifeIndependent.program_values,LifeIndependent.extend_vertex]
    rfl
  have auxiliary (i : Fin (n+1)) : values (LifeIndependent.auxiliary (n+1) (edgeIndex n i)) =
      LifeIndependent.auxiliaryGlyph (a.bits i) (a.bits (next i)) (a.marks i == 1) := by
    unfold values lifeProgram GraphEncoding.lifeProgram
    rw [LifeIndependent.program_values]
    change LifeIndependent.extend (edges n) a.bits
      (fun j => a.marks (Fin.cast (edges_size n) j.val) == 1)
      (LifeIndependent.auxiliary (n+1) (edgeIndex n i)) = _
    rw [LifeIndependent.extend_auxiliaryGlyph (edges n) a.bits
      (fun j => a.marks (Fin.cast (edges_size n) j) == 1) (edgeIndex n i),edge_read]
    rfl
  change a.accepts (lifeTest n masks) ↔ AllAllowed masks values
  constructor
  · intro accepted name
    refine Fin.addCases (fun i => ?_) (fun j => ?_) name
    · change (masks.get (LifeIndependent.vertex (edges n).size i)).allows
        (values (LifeIndependent.vertex (edges n).size i)) = true
      rw [vertex]
      exact (Bool.and_eq_true_iff.mp (accepted i)).1
    · let i := Fin.cast (edges_size n) j
      have id : edgeIndex n i = j := Fin.ext rfl
      change (masks.get (LifeIndependent.auxiliary (n+1) j)).allows
        (values (LifeIndependent.auxiliary (n+1) j)) = true
      rw [← id,auxiliary]
      exact (Bool.and_eq_true_iff.mp (accepted i)).2
  · intro masksHold i
    refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
    · change (masks.get (LifeIndependent.vertex (edges n).size i)).allows (glyphOf (a.bits i)) = true
      rw [← vertex]
      exact masksHold _
    · change (masks.get (LifeIndependent.auxiliary (n+1) (edgeIndex n i))).allows
        (LifeIndependent.auxiliaryGlyph (a.bits i) (a.bits (next i)) (a.marks i == 1)) = true
      rw [← auxiliary]
      exact masksHold _

def highObserved (n : Nat) (atlas : Atlas true) (requests : List Observation) :
    Counted {p : HighProgram n // p.Matches requests} :=
  withObservations (fun p : HighProgram n => p) atlas requests fun masks =>
    (restrictedCatalog (highTest masks)).transportWhere
      highProgram highState highState_program highProgram_state (highTest_exact masks)

def lifeObserved (n : Nat) (atlas : Atlas false) (requests : List Observation) :
    Counted {p : LifeProgram n // p.Matches requests} :=
  withObservations (fun p : LifeProgram n => p) atlas requests fun masks =>
    (restrictedCatalog (lifeTest n masks)).transportWhere
      lifeProgram lifeState lifeState_program lifeProgram_state (lifeTest_exact masks)

theorem highObserved_capacity (n : Nat) (atlas : Atlas true) (requests : List Observation) (labels : Nat) :
    (∃ (encode : {p : HighProgram n // p.Matches requests} → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.val.decode) ↔ (highObserved n atlas requests).count ≤ labels :=
  image_capacity (highObserved n atlas requests).code (fun p => p.val.decode) emptyConfig
    (fun _ _ same => Subtype.ext (IndependentEncoding.program_decode_injective _ _ same)) labels

theorem lifeObserved_capacity (n : Nat) (atlas : Atlas false) (requests : List Observation) (labels : Nat) :
    (∃ (encode : {p : LifeProgram n // p.Matches requests} → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.val.decode) ↔ (lifeObserved n atlas requests).count ≤ labels :=
  image_capacity (lifeObserved n atlas requests).code (fun p => p.val.decode) emptyConfig
    (fun _ _ same => Subtype.ext (LifeIndependent.decode_injective _ _ _ same)) labels

end CVLab.DelayedBlocks.Dense.Named.RingEncoding
