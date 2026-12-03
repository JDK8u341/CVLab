import CVLab.DelayedBlockLifeHistory
import CVLab.DelayedBlockGraphHistoryCatalog

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory

open NamedDownwardFactors
open NamedSeparatorGlue
open NamedTreeCounts (Code Counted)
open SeparatorEncoding (edges edges_size edgeIndex flatName CheckedDecomposition)
open HistoryResidual (loopFlags portPair)

private def three (_ _ : Fin 3) := 3

private def test (e : Expression k r m) (flags : Vector Bool m) : TicketTest (e.piece three) :=
  fun i s t a => factor (flags.get i) s t ⟨a.val,by simpa [e.piece_weight,three] using a.isLt⟩

private def word (e : Expression k r m) (a : ClosedWitness (e.piece three)) : Word (k+r) (edges e).size :=
  Sum.elim a.state fun j =>
    let i := Fin.cast (edges_size e) j
    ⟨a.2.tickets i,by simpa only [edgeWeight,e.piece_weight,three] using a.2.valid i⟩

private theorem conditions (e : Expression k r m) (a : ClosedWitness (e.piece three)) :
    ConditionsHold (fun _ _ => true) (fun _ _ => true) (test e (loopFlags e)) a ↔
      Tight (system (edges e)) (word e a) := by
  rw [tight_factor]
  have each (i : Fin m) :
      test e (loopFlags e) i (a.2.ports (e.piece three i).source) (a.2.ports (e.piece three i).target)
          ⟨_,a.2.valid i⟩ =
        let j := edgeIndex e i
        factor ((edges e)[j.val].1 == (edges e)[j.val].2) (word e a (.inl (edges e)[j.val].1))
          (word e a (.inl (edges e)[j.val].2)) (word e a (.inr j)) := by
    have flag : (loopFlags e).get i = ((edges e)[(edgeIndex e i).val].1 == (edges e)[(edgeIndex e i).val].2) :=
      Vector.getElem_ofFn i.isLt
    simp only [test,flag,portPair e three,word,Sum.elim_inl,Sum.elim_inr,flatName,ClosedWitness.state_flat]
    rfl
  constructor
  · intro h j
    let i := Fin.cast (edges_size e) j
    exact (each i).symm.trans (h.2 i)
  · intro h
    exact ⟨⟨fun _ => rfl,fun _ => rfl⟩,fun i => (each i).trans (h _)⟩

private def recover (e : Expression k r m) (p : Word (k+r) (edges e).size) : ClosedWitness (e.piece three) :=
  ⟨fun i => p (.inl (i.castAdd r)),fun i => p (.inl (i.natAdd k)),fun i => (p (.inr (edgeIndex e i))).val,
    fun i => by simp only [edgeWeight,e.piece_weight,three]; exact (p _).isLt⟩

private theorem recover_word (e : Expression k r m) (a : ClosedWitness (e.piece three)) : recover e (word e a) = a := by
  have boundary : (recover e (word e a)).1 = a.1 := by
    funext i
    simp [recover,word,ClosedWitness.state]
  apply Sigma.ext boundary
  have witnessEq {b c : Fin k → Fin 3} (eq : b = c) (x : NamedSeparatorGlue.Witness (e.piece three) b)
      (y : NamedSeparatorGlue.Witness (e.piece three) c) (states : x.states = y.states)
      (tickets : x.tickets = y.tickets) : HEq x y := by
    cases eq
    exact heq_of_eq (NamedSeparatorGlue.Witness.extensional _ _ states tickets)
  apply witnessEq boundary
  · funext i
    simp [recover,word,ClosedWitness.state]
  · rfl

private theorem word_recover (e : Expression k r m) (p : Word (k+r) (edges e).size) : word e (recover e p) = p := by
  funext i
  cases i with
  | inl v => cases v using Fin.addCases <;> simp [recover,word,ClosedWitness.state]
  | inr j => rfl

/-- Three possible auxiliary *history digits* per edge before local filtering. -/
def expressionCatalog (e : Expression k r m) : Counted (Normal (system (edges e))) :=
  (restricted e three (fun _ _ => true) (fun _ _ => true) (test e (loopFlags e))).transportWhere
    (word e) (recover e) (recover_word e) (word_recover e) (conditions e)

private def forward {A : LifeIndependent.Edges n} {B : LifeIndependent.Edges l}
    (m : GraphEncoding.Relabeling A B) : Name n A.size → Name l B.size := Sum.map m.vertex.rank m.edge.rank

private def backward {A : LifeIndependent.Edges n} {B : LifeIndependent.Edges l}
    (m : GraphEncoding.Relabeling A B) : Name l B.size → Name n A.size := Sum.map m.vertex.unrank m.edge.unrank

private theorem relabel {A : LifeIndependent.Edges n} {B : LifeIndependent.Edges l}
    (m : GraphEncoding.Relabeling A B) (p : Word n A.size) :
    Tight (system A) p ↔ Tight (system B) (p ∘ backward m) := by
  rw [tight_factor,tight_factor]
  have one (u v : Fin n) : (m.vertex.rank u == m.vertex.rank v) = (u == v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun eq => by simpa only [Code.left_inv] using congrArg m.vertex.unrank eq,congrArg _⟩
  have pair (i : Fin A.size) :
      let q := p ∘ backward m
      let j := m.edge.rank i
      factor (B[j.val].1 == B[j.val].2) (q (.inl B[j.val].1)) (q (.inl B[j.val].2)) (q (.inr j)) =
        factor (A[i.val].1 == A[i.val].2) (p (.inl A[i.val].1)) (p (.inl A[i.val].2)) (p (.inr i)) := by
    simp [m.endpoints,one,backward,Code.left_inv]
  constructor
  · intro h j
    simpa only [Code.right_inv] using (pair (m.edge.unrank j)).trans (h _)
  · intro h i
    exact (pair i).symm.trans (h _)

def inputCatalog {g : LifeIndependent.Edges n} (plan : CheckedDecomposition g width) : Counted (Normal (system g)) :=
  let m := plan.numbering
  (expressionCatalog plan.expression).transportWhere (fun p => p ∘ backward m) (fun q => q ∘ forward m)
    (fun p => funext fun i => by cases i <;> simp [forward,backward,Code.left_inv])
    (fun q => funext fun i => by cases i <;> simp [forward,backward,Code.right_inv]) (relabel m)

structure View (g : LifeIndependent.Edges n) (c : Counted (Normal (system g))) where
  digit : Fin c.count → Name n g.size → Fin 3
  exact_digit : ∀ key i, digit key i = (c.code.unrank key).val i

def expressionView (e : Expression k r m) : View (edges e) (expressionCatalog e) :=
  let mask := test e (loopFlags e)
  let access := restrictedAccess e three (fun _ _ => true) (fun _ _ => true) mask
  have eq := restrictedAccess_catalog e three (fun _ _ => true) (fun _ _ => true) mask
  let keyOf (key : Fin (expressionCatalog e).count) := Fin.cast (congrArg Counted.count eq.symm) key
  have move {A : Type} (a b : Counted A) (eq : a = b) (j : Fin b.count) :
      a.code.unrank (Fin.cast (congrArg Counted.count eq.symm) j) = b.code.unrank j := by cases eq; rfl
  have exact_word (key : Fin (expressionCatalog e).count) :
      word e (access.catalog.code.unrank (keyOf key)).val = ((expressionCatalog e).code.unrank key).val :=
    congrArg (fun a => word e a.val) (move _ _ eq key)
  let side (key : Fin (expressionCatalog e).count) (j : Fin (edges e).size) : Fin 3 :=
    let i := Fin.cast (edges_size e) j
    ⟨access.mark (keyOf key) i,by
      rw [access.mark_exact]
      simpa only [edgeWeight,e.piece_weight,three] using (access.catalog.code.unrank (keyOf key)).val.2.valid i⟩
  ⟨fun key => Sum.elim (access.state (keyOf key)) (side key),fun key i => by
    rw [← exact_word key]
    cases i with
    | inl v => exact access.state_exact _ _
    | inr j => exact Fin.ext (access.mark_exact _ _)⟩

def inputView {g : LifeIndependent.Edges n} (plan : CheckedDecomposition g width) : View g (inputCatalog plan) :=
  let view := expressionView plan.expression
  ⟨fun key i => view.digit key (backward plan.numbering i),fun key i => view.exact_digit key (backward plan.numbering i)⟩

def View.reply {g : LifeIndependent.Edges n} {c : Counted (Normal (system g))} (v : View g c)
    (key : Fin (c.count+1)) (i : Name n g.size) (b : Bool) :=
  if h : key.val < c.count then HistoryResidual.allows (v.digit ⟨key.val,h⟩ i) b else false

theorem View.reply_exact {g : LifeIndependent.Edges n} {c : Counted (Normal (system g))} (v : View g c)
    (key : Fin (c.count+1)) (i : Name n g.size) (b : Bool) :
    v.reply key i b = response (c.code.withNone.unrank key) i b := by
  by_cases h : key.val < c.count <;> simp [View.reply,Code.withNone,h,response,room,v.exact_digit]

theorem View.reply_probe {g : LifeIndependent.Edges n} {c : Counted (Normal (system g))} (v : View g c)
    (atlas : Atlas false) (xs : List Observation) (i : Name n g.size) (b : Bool) :
    v.reply (c.code.withNone.rank (summary g atlas xs)) i b = true ↔ Feasible g (xs ++ [probe g i b]) := by
  rw [v.reply_exact,Code.left_inv,summary_probe]

theorem input_capacity {g : LifeIndependent.Edges n} (plan : CheckedDecomposition g width) (i₀ : Name n g.size)
    (atlas : Atlas false) (labels : Nat) :
    (∃ (encode : List Observation → Fin labels) (answer : Fin labels → List Observation → Bool),
      ∀ xs ys, answer (encode xs) ys = true ↔ Feasible g (xs ++ ys)) ↔
      (inputCatalog plan).count+1 ≤ labels :=
  suffix_capacity i₀ atlas (inputCatalog plan).code labels

end CVLab.DelayedBlocks.Dense.Named.LifeHistory
