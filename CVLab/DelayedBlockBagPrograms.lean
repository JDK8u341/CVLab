import CVLab.DelayedBlockInputGraph
import CVLab.NamedBagMatching
import CVLab.NamedSeparatorWidth
import CVLab.NamedBalancedFold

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

def BagForest.count : BagForest n m → Nat
  | .nil => 0
  | .cons _ rest => rest.count+1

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
    Option {q : OpenPlan parent m // q.expression.width ≤ max l plan.expression.width ∧
      q.expression.depth ≤ plan.expression.depth + 2*k + 1} :=
  match k,bag,plan with
  | 0,old,current => extend old current
  | width+1,old,current =>
    match (List.finRange (width+1)).find? (fun i => (findName parent (old.get i)).isNone) with
    | some removed => do
      let q ← OpenPlan.align (current.hide removed) parent
      return ⟨q.val,by simpa only [OpenPlan.hide_width] using q.property.1,by
        have prior := q.property.2
        change q.val.expression.depth ≤ current.expression.depth + 1 + 1 + 2*width + 1 at prior
        omega⟩
    | none => extend old current
where
  extend {width : Nat} (old : Vector (Fin n) width) (current : OpenPlan old m) :
      Option {q : OpenPlan parent m // q.expression.width ≤ max l current.expression.width ∧
        q.expression.depth ≤ current.expression.depth + 2*width + 1} := do
    let common ← matchBoundary old parent
    return ⟨⟨current.r,current.arcCount,.reindex current.expression common.positions.get,
      current.privateNames,current.edgeNames⟩,Nat.le_refl _,by
        change current.expression.depth+1 ≤ current.expression.depth + 2*width + 1
        omega⟩

private abbrev BoundedPlan (bag : Vector (Fin n) k) (m maxWidth : Nat) :=
  {p : OpenPlan bag m // p.expression.width ≤ maxWidth}

private def joinBounded {bag : Vector (Fin n) k} (a b : BoundedPlan bag m width) :
    BoundedPlan bag m width :=
  ⟨a.val.join b.val,Nat.max_le.mpr ⟨a.property,b.property⟩⟩

private inductive JoinOrder where
  | linear
  | balanced

private def assemble (order : JoinOrder) (bag : Vector (Fin n) k) (bound : k ≤ width)
    (parts : List (BoundedPlan bag m width)) : BoundedPlan bag m width :=
  let empty : BoundedPlan bag m width := ⟨.empty bag _,bound⟩
  match order with
  | .linear => parts.foldr joinBounded empty
  | .balanced =>
    match NamedBalancedFold.balanced (parts ++ [empty]) with
    | none => empty
    | some tree => tree.fold joinBounded id

private theorem assemble_labels {bag : Vector (Fin n) k} (bound : k ≤ width)
    (parts : List (BoundedPlan bag m width)) (order : JoinOrder) {A : Type}
    (labels : BoundedPlan bag m width → List A) (emptyLabels : labels ⟨.empty bag _,bound⟩ = [])
    (joinLabels : ∀ a b, labels (joinBounded a b) = labels a ++ labels b) :
    labels (assemble order bag bound parts) = parts.flatMap labels := by
  cases order with
  | linear =>
    change labels (parts.foldr joinBounded ⟨.empty bag _,bound⟩) = _
    induction parts with
    | nil => exact emptyLabels
    | cons item rest prior => simp only [List.foldr_cons,List.flatMap_cons,joinLabels,prior]
  | balanced =>
    let empty : BoundedPlan bag m width := ⟨.empty bag _,bound⟩
    have ordered := NamedBalancedFold.balanced_flat (parts ++ [empty])
    dsimp only [assemble]
    split
    · rename_i missing
      rw [missing] at ordered
      cases parts <;> simp at ordered
    · rename_i tree found
      rw [found] at ordered
      have leaves : tree.flat = parts ++ [empty] := by simpa using ordered
      rw [tree.fold_map _ _ labels _ joinLabels]
      change tree.fold List.append labels = _
      rw [tree.fold_append,leaves,List.flatMap_append]
      simp [empty,emptyLabels]

private theorem assemble_privateNames {bag : Vector (Fin n) k} (bound : k ≤ width)
    (parts : List (BoundedPlan bag m width)) (order : JoinOrder) :
    (assemble order bag bound parts).val.privateNames.toList = parts.flatMap (·.val.privateNames.toList) :=
  assemble_labels bound parts order (·.val.privateNames.toList) rfl (by
    intro a b
    simp [joinBounded,OpenPlan.join])

private theorem assemble_edgeNames {bag : Vector (Fin n) k} (bound : k ≤ width)
    (parts : List (BoundedPlan bag m width)) (order : JoinOrder) :
    (assemble order bag bound parts).val.edgeNames.toList = parts.flatMap (·.val.edgeNames.toList) :=
  assemble_labels bound parts order (·.val.edgeNames.toList) rfl (by
    intro a b
    simp [joinBounded,OpenPlan.join])

private theorem assemble_depth {bag : Vector (Fin n) k} (bound : k ≤ width)
    (parts : List (BoundedPlan bag m width)) (limit : Nat)
    (maxChild : ∀ a ∈ parts, a.val.expression.depth ≤ limit) :
    (assemble .balanced bag bound parts).val.expression.depth ≤ limit+NamedBalancedFold.levels (parts.length+1) := by
  let empty : BoundedPlan bag m width := ⟨.empty bag _,bound⟩
  dsimp only [assemble]
  split
  · exact Nat.zero_le _
  · rename_i tree found
    have ordered := NamedBalancedFold.balanced_flat (parts ++ [empty])
    rw [found] at ordered
    have leaves : tree.flat = parts ++ [empty] := by simpa using ordered
    have groupDepth := NamedBalancedFold.balanced_height (parts ++ [empty]) tree found
    apply Nat.le_trans (tree.fold_height_bound joinBounded id (·.val.expression.depth) (fun _ _ => rfl) limit ?_)
    · simpa using Nat.add_le_add_left groupDepth limit
    · intro a listed
      rw [leaves,List.mem_append] at listed
      rcases listed with inside|extra
      · exact maxChild a inside
      · have same := List.mem_singleton.mp extra
        subst a
        exact Nat.zero_le _

private def compileOwned (target : LifeIndependent.Edges n) (bag : Vector (Fin n) k)
    (bound : k ≤ width) : (owned : List (Fin target.size)) →
    Option {parts : List (BoundedPlan bag target.size width) //
      parts.length = owned.length ∧ ∀ a ∈ parts, a.val.expression.depth = 0}
  | [] => some ⟨[],rfl,fun _ bad => False.elim (List.not_mem_nil bad)⟩
  | i :: rest => do
    let ports := target[i.val]
    let source ← findName bag ports.1
    let dest ← findName bag ports.2
    let tail ← compileOwned target bag bound rest
    let leaf : BoundedPlan bag target.size width := ⟨⟨0,1,.edge source dest,#v[],#v[i]⟩,bound⟩
    return ⟨leaf :: tail.val,congrArg Nat.succ tail.property.1,fun a listed => by
      rcases List.mem_cons.mp listed with same|later
      · subst a
        rfl
      · exact tail.property.2 a later⟩

mutual
/-- Upper bound on the generated expression depth. Each seam can retire at most the bag width. -/
def BagTree.depthBound : BagTree n m → Nat
  | .node _ owned children =>
    max (NamedBalancedFold.levels (owned.length+1))
      (children.alignedDepth + NamedBalancedFold.levels (children.count+1)) + 1
def BagForest.alignedDepth : BagForest n m → Nat
  | .nil => 0
  | .cons (.node names owned children) rest =>
    max ((BagTree.node names owned children).depthBound + 2*names.size + 1) rest.alignedDepth
end

private def HasDepth (order : JoinOrder) (depth limit : Nat) : Prop :=
  match order with
  | .linear => True
  | .balanced => depth ≤ limit

def BagTree.rootBag : BagTree n m → Array (Fin n)
  | .node vertices _ _ => vertices

private abbrev TreePlan (tree : BagTree n m) (order : JoinOrder) :=
  {p : BoundedPlan tree.rootBag.toVector m tree.width // HasDepth order p.val.expression.depth tree.depthBound}

private structure ForestPlan (bag : Vector (Fin n) k) (m maxWidth count depthLimit : Nat)
    (order : JoinOrder) where
  parts : List (BoundedPlan bag m maxWidth)
  length_eq : parts.length = count
  depths : ∀ p ∈ parts, HasDepth order p.val.expression.depth depthLimit

mutual
private def compileTree (order : JoinOrder) (target : LifeIndependent.Edges n) :
    (tree : BagTree n target.size) → Option (TreePlan tree order)
  | .node vertices owned children => do
    let bag := vertices.toVector
    if !distinct bag then none
    else
      let interfaceWidth : vertices.size ≤ max vertices.size children.width := Nat.le_max_left _ _
      let here ← compileOwned target bag interfaceWidth owned
      let below ← compileForest order target bag interfaceWidth children (Nat.le_max_right _ _)
      return ⟨joinBounded (assemble order bag interfaceWidth here.val) (assemble order bag interfaceWidth below.parts),by
          cases order with
          | linear => trivial
          | balanced =>
            have ownedShape := here.property
            have hereDepth := assemble_depth interfaceWidth here.val 0 (fun p hp => Nat.le_of_eq (ownedShape.2 p hp))
            have belowDepth := assemble_depth interfaceWidth below.parts children.alignedDepth below.depths
            change max (assemble .balanced bag interfaceWidth here.val).val.expression.depth
              (assemble .balanced bag interfaceWidth below.parts).val.expression.depth + 1 ≤ _
            rw [ownedShape.1,Nat.zero_add] at hereDepth
            rw [below.length_eq] at belowDepth
            exact Nat.succ_le_succ (Nat.max_le.mpr ⟨Nat.le_trans hereDepth (Nat.le_max_left _ _),
              Nat.le_trans belowDepth (Nat.le_max_right _ _)⟩)⟩

private def compileForest (order : JoinOrder) (target : LifeIndependent.Edges n) (bag : Vector (Fin n) k)
    (interfaceWidth : k ≤ maxWidth) :
    (forest : BagForest n target.size) → forest.width ≤ maxWidth →
      Option (ForestPlan bag target.size maxWidth forest.count forest.alignedDepth order)
  | .nil,_ => some ⟨[],rfl,fun _ h => False.elim (List.not_mem_nil h)⟩
  | .cons (.node vertices owned children) rest,bound => do
    let child := BagTree.node vertices owned children
    let plan ← compileTree order target child
    let aligned ← plan.val.val.align bag
    let tail ← compileForest order target bag interfaceWidth rest (Nat.le_trans (Nat.le_max_right _ _) bound)
    let childWidth := Nat.le_trans plan.val.property (Nat.le_trans (Nat.le_max_left _ _) bound)
    let first : BoundedPlan bag target.size maxWidth :=
      ⟨aligned.val,Nat.le_trans aligned.property.1 (Nat.max_le.mpr ⟨interfaceWidth,childWidth⟩)⟩
    return ⟨first :: tail.parts,congrArg Nat.succ tail.length_eq,fun p found => by
      cases order with
      | linear => trivial
      | balanced =>
        have childDepth := plan.property
        change plan.val.val.expression.depth ≤ child.depthBound at childDepth
        rcases List.mem_cons.mp found with same|later
        · subst p
          exact Nat.le_trans (Nat.le_trans aligned.property.2
            (Nat.add_le_add_right (Nat.add_le_add_right childDepth _) _)) (Nat.le_max_left _ _)
        · exact Nat.le_trans (tail.depths p later) (Nat.le_max_right _ _)⟩
end

structure CheckedDecomposition (target : LifeIndependent.Edges n) (maxWidth : Nat) where
  boundaryCount : Nat
  privateCount : Nat
  edgeCount : Nat
  expression : Expression boundaryCount privateCount edgeCount
  numbering : GraphEncoding.Relabeling (edges expression) target
  width_le : expression.width ≤ maxWidth

private def compileBagsUsing (order : JoinOrder) (target : LifeIndependent.Edges n)
    (tree : BagTree n target.size) : Option {p : CheckedDecomposition target tree.width //
      HasDepth order p.expression.depth tree.depthBound} := do
  let checked ← compileTree order target tree
  let bag := tree.rootBag.toVector
  let plan := checked.val.val
  let vertices ← GraphEncoding.inferIndexMap (bag ++ plan.privateNames)
  let arcs ← GraphEncoding.inferIndexMap plan.edgeNames
  let mapping ← verifyInput plan.expression target vertices.val arcs.val
  return ⟨⟨tree.rootBag.size,plan.r,plan.arcCount,plan.expression,mapping,checked.val.property⟩,checked.property⟩

/-- Check the named decomposition and synthesize both graph permutations.
    Consecutive factors at each bag are joined by a balanced ordered tree. -/
def compileBags (target : LifeIndependent.Edges n) (tree : BagTree n target.size) :
    Option (CheckedDecomposition target tree.width) :=
  (compileBagsUsing .balanced target tree).map Subtype.val

/-- Right-associated reference for comparisons with the balanced compiler. -/
def compileBagsLinear (target : LifeIndependent.Edges n) (tree : BagTree n target.size) :
    Option (CheckedDecomposition target tree.width) :=
  (compileBagsUsing .linear target tree).map Subtype.val

theorem compileBags_depth (target : LifeIndependent.Edges n) (tree : BagTree n target.size)
    (plan : CheckedDecomposition target tree.width) (ok : compileBags target tree = some plan) :
    plan.expression.depth ≤ tree.depthBound := by
  unfold compileBags at ok
  cases h : compileBagsUsing .balanced target tree with
  | none => simp [h] at ok
  | some checked =>
    rw [h] at ok
    have same : checked.val = plan := Option.some.inj ok
    exact same ▸ checked.property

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
