import CVLab.DelayedBlockInputGraph
import CVLab.NamedBagMatching
import CVLab.NamedSeparatorWidth

namespace CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding

open NamedSeparatorGlue (Expression findName distinct matchBoundary)
open NamedTreeCounts (Counted)

mutual
/-- Bags list input vertex names and own input edge IDs. The root fixes the
    direction of elimination. An edge may be assigned to any bag containing its endpoints. -/
inductive BagTree (n m : Nat) where
  | node (vertices : Array (Fin n)) (owned : List (Fin m)) (children : BagForest n m)
inductive BagForest (n m : Nat) where
  | nil
  | cons (tree : BagTree n m) (rest : BagForest n m)
end

mutual
def BagTree.width : BagTree n m → Nat
  | .node names _ children => max names.size children.width
def BagForest.width : BagForest n m → Nat
  | .nil => 0
  | .cons tree rest => max tree.width rest.width
end

private structure OpenPlan (bag : Vector (Fin n) k) (edgeCount : Nat) where
  r : Nat
  arcCount : Nat
  expression : Expression k r arcCount
  privateNames : Vector (Fin n) r
  edgeNames : Vector (Fin edgeCount) arcCount

private def OpenPlan.empty (bag : Vector (Fin n) k) (m : Nat) : OpenPlan bag m :=
  ⟨0,0,.empty,#v[],#v[]⟩

private def OpenPlan.join {bag : Vector (Fin n) k} (a b : OpenPlan bag m) : OpenPlan bag m :=
  ⟨a.r+b.r,a.arcCount+b.arcCount,.combine a.expression b.expression,a.privateNames ++ b.privateNames,
    a.edgeNames ++ b.edgeNames⟩

private def remainingIndex (removed : Fin (k+1)) (i : Fin k) : Fin (k+1) :=
  if i.val < removed.val then i.castSucc else i.succ

private def without (bag : Vector (Fin n) (k+1)) (removed : Fin (k+1)) : Vector (Fin n) k :=
  Vector.ofFn fun i => bag.get (remainingIndex removed i)

private def moveLast (removed i : Fin (k+1)) : Fin (k+1) :=
  if i = removed then Fin.last k
  else if i.val < removed.val then i else ⟨i.val-1,Nat.lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩

private def OpenPlan.hide {bag : Vector (Fin n) (k+1)} (plan : OpenPlan bag m)
    (removed : Fin (k+1)) : OpenPlan (without bag removed) m :=
  ⟨plan.r+1,plan.arcCount,.hide (.reindex plan.expression (moveLast removed)),
    (#[bag.get removed] ++ plan.privateNames.toArray).toVector.cast (by simp [Nat.add_comm]),
    plan.edgeNames⟩

private theorem OpenPlan.hide_width {bag : Vector (Fin n) (k+1)} (plan : OpenPlan bag m)
    (removed : Fin (k+1)) : (plan.hide removed).expression.width = plan.expression.width :=
  Nat.max_eq_right plan.expression.width_boundary

/-- Hide each child name missing from its parent before extending to the parent interface. -/
private def OpenPlan.align {k : Nat} {bag : Vector (Fin n) k} (plan : OpenPlan bag m)
    (parent : Vector (Fin n) l) :
    Option {q : OpenPlan parent m // q.expression.width ≤ max l plan.expression.width} :=
  match k,bag,plan with
  | 0,old,current => extend old current
  | width+1,old,current =>
    match (List.finRange (width+1)).find? (fun i => (findName parent (old.get i)).isNone) with
    | some removed => do
      let q ← OpenPlan.align (current.hide removed) parent
      return ⟨q.val,by simpa only [OpenPlan.hide_width] using q.property⟩
    | none => extend old current
where
  extend {width : Nat} (old : Vector (Fin n) width) (current : OpenPlan old m) :
      Option {q : OpenPlan parent m // q.expression.width ≤ max l current.expression.width} := do
    let common ← matchBoundary old parent
    return ⟨⟨current.r,current.arcCount,.reindex current.expression common.positions.get,
      current.privateNames,current.edgeNames⟩,Nat.le_refl _⟩

private def compileOwned (target : LifeIndependent.Edges n) (bag : Vector (Fin n) k) :
    List (Fin target.size) → Option {p : OpenPlan bag target.size // p.expression.width ≤ k}
  | [] => some ⟨.empty bag _,Nat.le_refl _⟩
  | i :: rest => do
    let ports := target[i.val]
    let source ← findName bag ports.1
    let dest ← findName bag ports.2
    let tail ← compileOwned target bag rest
    let leaf : OpenPlan bag target.size := ⟨0,1,.edge source dest,#v[],#v[i]⟩
    return ⟨leaf.join tail.val,Nat.max_le.mpr ⟨Nat.le_refl _,tail.property⟩⟩

private abbrev TreePlan (n m maxWidth : Nat) :=
  (k : Nat) × (bag : Vector (Fin n) k) × {p : OpenPlan bag m // p.expression.width ≤ maxWidth}

mutual
private def compileTree (target : LifeIndependent.Edges n) :
    (tree : BagTree n target.size) → Option (TreePlan n target.size tree.width)
  | .node vertices owned children => do
    let bag := vertices.toVector
    if !distinct bag then none
    else
      let here ← compileOwned target bag owned
      let below ← compileForest target bag children
      return ⟨vertices.size,bag,here.val.join below.val,
        Nat.max_le.mpr ⟨Nat.le_trans here.property (Nat.le_max_left _ _),below.property⟩⟩

private def compileForest (target : LifeIndependent.Edges n) (bag : Vector (Fin n) k) :
    (forest : BagForest n target.size) →
      Option {p : OpenPlan bag target.size // p.expression.width ≤ max k forest.width}
  | .nil => some ⟨.empty bag _,Nat.le_max_left _ _⟩
  | .cons child rest => do
    let ⟨_,_,plan⟩ ← compileTree target child
    let aligned ← plan.val.align bag
    let tail ← compileForest target bag rest
    return ⟨aligned.val.join tail.val,by
      simp only [OpenPlan.join,Expression.width,BagForest.width]
      have childWidth := Nat.le_trans plan.property (Nat.le_max_left child.width rest.width)
      have restWidth := Nat.le_max_right child.width rest.width
      exact Nat.max_le.mpr ⟨
        Nat.le_trans aligned.property (Nat.max_le.mpr ⟨Nat.le_max_left _ _,Nat.le_trans childWidth (Nat.le_max_right _ _)⟩),
        Nat.le_trans tail.property (Nat.max_le.mpr ⟨Nat.le_max_left _ _,Nat.le_trans restWidth (Nat.le_max_right _ _)⟩)⟩⟩
end

structure CheckedDecomposition (target : LifeIndependent.Edges n) (maxWidth : Nat) where
  boundaryCount : Nat
  privateCount : Nat
  edgeCount : Nat
  expression : Expression boundaryCount privateCount edgeCount
  numbering : GraphEncoding.Relabeling (edges expression) target
  width_le : expression.width ≤ maxWidth

/-- Check the named decomposition and synthesize both graph permutations.
    Disconnected occurrences of a name yield multiple private or root slots,
    so the inferred vertex permutation rejects them. -/
def compileBags (target : LifeIndependent.Edges n) (tree : BagTree n target.size) :
    Option (CheckedDecomposition target tree.width) := do
  let ⟨k,bag,checked⟩ ← compileTree target tree
  let plan := checked.val
  let vertices ← GraphEncoding.inferIndexMap (bag ++ plan.privateNames)
  let arcs ← GraphEncoding.inferIndexMap plan.edgeNames
  let mapping ← verifyInput plan.expression target vertices.val arcs.val
  return ⟨k,plan.r,plan.arcCount,plan.expression,mapping,checked.property⟩

theorem CheckedDecomposition.entryWork_bound (plan : CheckedDecomposition target maxWidth)
    (d : Nat) (alphabet : 0 < d) :
    plan.expression.entryWork d ≤ plan.expression.nodes * d^maxWidth :=
  Nat.le_trans (plan.expression.entryWork_bound d alphabet)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right alphabet plan.width_le))

def CheckedDecomposition.highObserved (plan : CheckedDecomposition target maxWidth)
    (atlas : Atlas true) (requests : List Observation) :
    Counted {p : GraphEncoding.HighProgram target // p.Matches requests} :=
  highInputObserved plan.expression plan.numbering atlas requests

def CheckedDecomposition.lifeObserved (plan : CheckedDecomposition target maxWidth)
    (atlas : Atlas false) (requests : List Observation) :
    Counted {p : LifeIndependent.LifeProgram target // p.Matches requests} :=
  lifeInputObserved plan.expression plan.numbering atlas requests

def CheckedDecomposition.highObservedView (plan : CheckedDecomposition target maxWidth)
    (atlas : Atlas true) (requests : List Observation) :
    TreeEncoding.OrdinalCatalog true (fun p : {p : GraphEncoding.HighProgram target // p.Matches requests} =>
      p.val.decode) :=
  highInputObservedView plan.expression plan.numbering atlas requests

def CheckedDecomposition.lifeObservedView (plan : CheckedDecomposition target maxWidth)
    (atlas : Atlas false) (requests : List Observation) :
    TreeEncoding.OrdinalCatalog false (fun p : {p : LifeIndependent.LifeProgram target // p.Matches requests} =>
      p.val.decode) :=
  lifeInputObservedView plan.expression plan.numbering atlas requests

end CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding
