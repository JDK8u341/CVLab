import CVLab.DelayedBlockGraphHistory
import CVLab.DelayedBlockBagPrograms

namespace CVLab.DelayedBlocks.Dense.Named.HistoryResidual

open NamedSeparatorGlue
open NamedTreeCounts (Counted Code)
open SeparatorEncoding (edges edges_size edgeIndex flatName CheckedDecomposition)

/-- Reading a graph predicate by original edge ID handles parallel edges as well as loops. -/
private theorem canonical_index (graph : LifeIndependent.Edges n) (p : Partial n) :
    Canonical graph.toList p ↔ ∀ i : Fin graph.size, canonicalEdge p graph[i.val] = true := by
  constructor
  · intro h i
    exact h _ (Array.getElem_mem_toList _)
  · intro h e member
    obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp member)
    exact eq ▸ h ⟨i,hi⟩

private def unitWeight (_ _ : Fin 3) := 1

theorem portPair (e : Expression k r m) (w : Fin d → Fin d → Nat) (i : Fin m) :
    (edges e)[(edgeIndex e i).val] =
      (flatName (e.piece w i).source,flatName (e.piece w i).target) := by
  have read : (edges e)[(edgeIndex e i).val] =
      (flatName (e.piece (fun (_ _ : Fin 2) => 0) i).source,
        flatName (e.piece (fun (_ _ : Fin 2) => 0) i).target) := Array.getElem_ofFn _
  exact read.trans (congrArg (fun pair => (flatName pair.1,flatName pair.2))
    (e.piece_ports _ w i))

/-- Resolve endpoint identities in the final graph. Reindexing can turn two
    different leaf ports into one name. All later row tests use the cached bit. -/
def loopFlags (e : Expression k r m) : Vector Bool m :=
  let graph := edges e
  Vector.ofFn fun i =>
    let pair := graph[(edgeIndex e i).val]
    pair.1 == pair.2

private def edgeMask (e : Expression k r m) (flags : Vector Bool m) : TicketTest (e.piece unitWeight) :=
  fun i s t _ => edgeTest (flags.get i) s t

private theorem edgeMask_read (e : Expression k r m) (a : ClosedWitness (e.piece unitWeight)) (i : Fin m) :
    edgeMask e (loopFlags e) i (a.2.ports (e.piece unitWeight i).source)
      (a.2.ports (e.piece unitWeight i).target) ⟨_,a.2.valid i⟩ =
      canonicalEdge a.state (edges e)[(edgeIndex e i).val] := by
  have flag : (loopFlags e).get i =
      ((edges e)[(edgeIndex e i).val].1 == (edges e)[(edgeIndex e i).val].2) := Vector.getElem_ofFn i.isLt
  simp only [edgeMask,flag,canonicalEdge,portPair e unitWeight,flatName,ClosedWitness.state_flat]

private theorem conditions_canonical (e : Expression k r m) (a : ClosedWitness (e.piece unitWeight)) :
    ConditionsHold (fun _ _ => true) (fun _ _ => true) (edgeMask e (loopFlags e)) a ↔
      Canonical (edges e).toList a.state := by
  rw [canonical_index]
  constructor
  · intro h j
    let i := Fin.cast (edges_size e) j
    exact (edgeMask_read e a i).symm.trans (h.2 i)
  · intro h
    exact ⟨⟨fun _ => rfl,fun _ => rfl⟩,fun i => (edgeMask_read e a i).trans (h _)⟩

private def recover (e : Expression k r m) (p : Partial (k+r)) : ClosedWitness (e.piece unitWeight) :=
  ⟨fun i => p (i.castAdd r),fun i => p (i.natAdd k),fun _ => 0,fun i => by
    simp [edgeWeight,e.piece_weight,unitWeight]⟩

private theorem recover_state (e : Expression k r m) (a : ClosedWitness (e.piece unitWeight)) :
    recover e a.state = a := by
  have boundary : (recover e a.state).1 = a.1 := by
    funext i
    simp [recover,ClosedWitness.state]
  apply Sigma.ext boundary
  have witnessEq {b c : Fin k → Fin 3} (eq : b = c) (x : NamedSeparatorGlue.Witness (e.piece unitWeight) b)
      (y : NamedSeparatorGlue.Witness (e.piece unitWeight) c) (states : x.states = y.states)
      (tickets : x.tickets = y.tickets) : HEq x y := by
    cases eq
    exact heq_of_eq (NamedSeparatorGlue.Witness.extensional _ _ states tickets)
  apply witnessEq boundary
  · funext i
    simp [recover,ClosedWitness.state]
  · funext i
    have bound := a.2.valid i
    simp only [edgeWeight,e.piece_weight,unitWeight] at bound
    change 0 = a.2.tickets i
    omega

private theorem state_recover (e : Expression k r m) (p : Partial (k+r)) : (recover e p).state = p := by
  funext i
  cases i using Fin.addCases <;> simp [recover,ClosedWitness.state]

/-- Dense consecutive ordinals for all nonempty future equivalence classes,
    using ternary separator tables and one allowed ticket per accepted edge. -/
def expressionCatalog (e : Expression k r m) : Counted (Normal (edges e).toList) :=
  (restricted e unitWeight (fun _ _ => true) (fun _ _ => true) (edgeMask e (loopFlags e))).transportWhere
    ClosedWitness.state (recover e) (recover_state e) (state_recover e) (conditions_canonical e)

private theorem relabel_canonical {A : LifeIndependent.Edges n} {B : LifeIndependent.Edges n'}
    (m : GraphEncoding.Relabeling A B) (p : Partial n) :
    Canonical A.toList p ↔ Canonical B.toList (p ∘ m.vertex.unrank) := by
  have one (u v : Fin n) : (m.vertex.rank u == m.vertex.rank v) = (u == v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun eq => by simpa only [Code.left_inv] using congrArg m.vertex.unrank eq,congrArg _⟩
  have pair (i : Fin A.size) : canonicalEdge (p ∘ m.vertex.unrank) B[(m.edge.rank i).val] =
      canonicalEdge p A[i.val] := by
    simp only [m.endpoints,canonicalEdge,Function.comp_apply,one,Code.left_inv]
  rw [canonical_index,canonical_index]
  constructor
  · intro h j
    have hit := (pair (m.edge.unrank j)).trans (h _)
    simpa only [Code.right_inv] using hit
  · intro h i
    exact (pair i).symm.trans (h _)

/-- Dense ordinals in the original input vertex coordinates of a checked bag tree. -/
def inputCatalog {target : LifeIndependent.Edges n} (plan : CheckedDecomposition target width) :
    Counted (Normal target.toList) :=
  let m := plan.numbering
  (expressionCatalog plan.expression).transportWhere (fun p => p ∘ m.vertex.unrank) (fun q => q ∘ m.vertex.rank)
    (fun p => funext fun i => congrArg p (m.vertex.left_inv i))
    (fun q => funext fun i => congrArg q (m.vertex.right_inv i)) (relabel_canonical m)

/-- A single named digit can be read along the separator path for that name. -/
structure NormalView (graph : List (Fin n × Fin n)) (c : Counted (Normal graph)) where
  digit : Fin c.count → Fin n → Fin 3
  exact_digit : ∀ key i, digit key i = (c.code.unrank key).val i

def expressionView (e : Expression k r m) : NormalView (edges e).toList (expressionCatalog e) :=
  let test := edgeMask e (loopFlags e)
  let access := restrictedAccess e unitWeight (fun _ _ => true) (fun _ _ => true) test
  have eq := restrictedAccess_catalog e unitWeight (fun _ _ => true) (fun _ _ => true) test
  let keyOf (key : Fin (expressionCatalog e).count) := Fin.cast (congrArg Counted.count eq.symm) key
  ⟨fun key i => access.state (keyOf key) i,fun key i => by
    refine (access.state_exact (keyOf key) i).trans ?_
    have move {A : Type} (a b : Counted A) (eq : a = b) (j : Fin b.count) :
        a.code.unrank (Fin.cast (congrArg Counted.count eq.symm) j) = b.code.unrank j := by cases eq; rfl
    exact congrArg (fun a => a.val.state i) (move _ _ eq key)⟩

def inputView {target : LifeIndependent.Edges n} (plan : CheckedDecomposition target width) :
    NormalView target.toList (inputCatalog plan) :=
  let view := expressionView plan.expression
  ⟨fun key i => view.digit key (plan.numbering.vertex.unrank i),
    fun key i => view.exact_digit key (plan.numbering.vertex.unrank i)⟩

def NormalView.reply {graph : List (Fin n × Fin n)} {c : Counted (Normal graph)} (view : NormalView graph c)
    (key : Fin (c.count+1)) (i : Fin n) (b : Bool) : Bool :=
  if h : key.val < c.count then allows (view.digit ⟨key.val,h⟩ i) b else false

theorem NormalView.reply_exact {graph : List (Fin n × Fin n)} {c : Counted (Normal graph)}
    (view : NormalView graph c) (key : Fin (c.count+1)) (i : Fin n) (b : Bool) :
    view.reply key i b = bitResponse ((residualCode c.code).unrank key) i b := by
  by_cases h : key.val < c.count <;> simp [NormalView.reply,residualCode,Code.withNone,h,bitResponse,view.exact_digit]

/-- For bulk reuse, visit the path for each name once and retain a digit vector. -/
def NormalView.expand {graph : List (Fin n × Fin n)} {c : Counted (Normal graph)}
    (view : NormalView graph c) (key : Fin (c.count+1)) : Residual graph :=
  if h : key.val < c.count then
    let j : Fin c.count := ⟨key.val,h⟩
    let digits := Vector.ofFn (view.digit j)
    have eq : digits.get = (c.code.unrank j).val :=
      funext fun i => (Vector.getElem_ofFn i.isLt).trans (view.exact_digit j i)
    some ⟨digits.get,eq.symm ▸ (c.code.unrank j).property⟩
  else none

theorem NormalView.expand_exact {graph : List (Fin n × Fin n)} {c : Counted (Normal graph)}
    (view : NormalView graph c) (key : Fin (c.count+1)) :
    view.expand key = (residualCode c.code).unrank key := by
  by_cases h : key.val < c.count
  · simp only [NormalView.expand,residualCode,Code.withNone,dif_pos h]
    apply congrArg some
    apply Subtype.ext
    exact funext fun i => (Vector.getElem_ofFn i.isLt).trans (view.exact_digit _ i)
  · simp [NormalView.expand,residualCode,Code.withNone,h]

theorem NormalView.reply_probe {graph : List (Fin n × Fin n)} {c : Counted (Normal graph)}
    (view : NormalView graph c) (atlas : Atlas true) (xs : List Observation) (i : Fin n) (b : Bool) :
    view.reply ((residualCode c.code).rank (graphSummary graph atlas xs)) i b = true ↔
      GraphFeasible graph (xs ++ [graphProbe graph i b]) := by
  rw [view.reply_exact,Code.left_inv,graphSummary_probe]

theorem input_suffix_capacity {target : LifeIndependent.Edges n} (plan : CheckedDecomposition target width)
    (i₀ : Fin n) (atlas : Atlas true) (labels : Nat) :
    (∃ (encode : List Observation → Fin labels) (answer : Fin labels → List Observation → Bool),
      ∀ xs ys, answer (encode xs) ys = true ↔ GraphFeasible target.toList (xs ++ ys)) ↔
      (inputCatalog plan).count+1 ≤ labels :=
  graph_suffix_capacity i₀ atlas (inputCatalog plan).code labels

end CVLab.DelayedBlocks.Dense.Named.HistoryResidual
