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
    (#v[bag.get removed] ++ plan.privateNames).cast (Nat.add_comm 1 _),
    plan.edgeNames⟩


open NamedBalancedFold (Radix)

/-- Interpret a plan using the input's vertex and edge identities rather than its local numbering. -/
private def OpenPlan.score {bag : Vector (Fin n) k} (p : OpenPlan bag m)
    (data : NamedInput n m d) (b : Fin k → Fin d) : Radix :=
  p.expression.scalar (data.weights ∘ p.edgeNames.get) (data.pins ∘ p.privateNames.get)
    b (data.states ∘ p.privateNames.get) (data.tickets ∘ p.edgeNames.get)

private structure PlanMeaning (n m k : Nat) where
  locals : List (Fin n)
  arcs : List (Fin m)
  score : {d : Nat} → NamedInput n m d → (Fin k → Fin d) → Radix

private def OpenPlan.meaning {bag : Vector (Fin n) k} (p : OpenPlan bag m) : PlanMeaning n m k :=
  ⟨p.privateNames.toList,p.edgeNames.toList,p.score⟩

private def PlanMeaning.empty : PlanMeaning n m k := ⟨[],[],fun _ _ => Radix.unit⟩

private def PlanMeaning.join (a b : PlanMeaning n m k) : PlanMeaning n m k :=
  ⟨a.locals ++ b.locals,a.arcs ++ b.arcs,fun input boundary => (a.score input boundary).join (b.score input boundary)⟩

private theorem PlanMeaning.join_assoc (a b c : PlanMeaning n m k) : (a.join b).join c = a.join (b.join c) := by
  cases a
  cases b
  cases c
  simp [PlanMeaning.join,List.append_assoc,Radix.join_assoc]

private theorem PlanMeaning.join_empty (a : PlanMeaning n m k) : a.join .empty = a := by
  cases a
  simp [PlanMeaning.join,PlanMeaning.empty]

private theorem PlanMeaning.empty_join (a : PlanMeaning n m k) : PlanMeaning.empty.join a = a := by
  cases a
  simp [PlanMeaning.join,PlanMeaning.empty]

@[simp] private theorem get_left (a : Vector α p) (b : Vector α q) (i : Fin p) :
    (a ++ b).get (i.castAdd q) = a.get i :=
  Vector.getElem_append_left i.isLt

@[simp] private theorem get_right (a : Vector α p) (b : Vector α q) (i : Fin q) :
    (a ++ b).get (i.natAdd p) = b.get i := by
  change (a ++ b)[p+i.val] = _
  rw [Vector.getElem_append_right]
  · congr 1
    omega
  · omega

private theorem OpenPlan.meaning_join {bag : Vector (Fin n) k} (a b : OpenPlan bag m) :
    (a.join b).meaning = a.meaning.join b.meaning := by
  simp only [OpenPlan.join,OpenPlan.meaning,PlanMeaning.join,Vector.toList_append]
  congr 1
  funext d input boundary
  simp only [OpenPlan.score,Expression.scalar,Function.comp_apply,get_left,get_right]
  rfl

private def PlanMeaning.reindex (p : PlanMeaning n m k) (positions : Fin k → Fin l) : PlanMeaning n m l :=
  ⟨p.locals,p.arcs,fun input b => p.score input (b ∘ positions)⟩

private def PlanMeaning.hide (p : PlanMeaning n m (k+1)) (name : Fin n) (positions : Fin (k+1) → Fin (k+1)) :
    PlanMeaning n m k :=
  ⟨name :: p.locals,p.arcs,fun {d} input b =>
    let child (s : Fin d) := p.score input (Fin.lastCases s b ∘ positions)
    let counts (s : Fin d) := if input.pins name s then (child s).capacity else 0
    let actual := input.states name
    ⟨WeightedChoiceCode.total d counts,WeightedChoiceCode.before counts actual + (child actual).rank⟩⟩

private def OpenPlan.reindex {bag : Vector (Fin n) k} (p : OpenPlan bag m) (parent : Vector (Fin n) l)
    (positions : Fin k → Fin l) : OpenPlan parent m :=
  ⟨p.r,p.arcCount,.reindex p.expression positions,p.privateNames,p.edgeNames⟩

private theorem OpenPlan.meaning_reindex {bag : Vector (Fin n) k} (p : OpenPlan bag m) (parent : Vector (Fin n) l)
    (positions : Fin k → Fin l) :
    (p.reindex parent positions).meaning = p.meaning.reindex positions := rfl

private theorem get_named_cons (name : α) (names : Vector α r) (i : Fin (r+1)) :
    ((#v[name] ++ names).cast (Nat.add_comm 1 r)).get i = Fin.cases name names.get i := by
  change ((#v[name] ++ names).cast (Nat.add_comm 1 r))[i.val] = _
  rw [Vector.getElem_cast]
  cases i using Fin.cases with
  | zero => exact Vector.getElem_append_left (by decide : 0 < 1)
  | succ i =>
    simpa only [Fin.cases_succ,Fin.val_succ,Fin.natAdd, Nat.add_comm i.val 1] using get_right #v[name] names i

private theorem OpenPlan.meaning_hide {bag : Vector (Fin n) (k+1)} (p : OpenPlan bag m)
    (removed : Fin (k+1)) :
    (p.hide removed).meaning = p.meaning.hide (bag.get removed) (moveLast removed) := by
  simp only [OpenPlan.hide,OpenPlan.meaning,PlanMeaning.hide,Vector.toList_cast,Vector.toList_append]
  change PlanMeaning.mk (bag.get removed :: p.privateNames.toList) p.edgeNames.toList _ = _
  congr 1
  funext d input b
  simp only [OpenPlan.score,Expression.scalar,Function.comp_apply,get_named_cons,Fin.cases_zero,Fin.cases_succ]
  rfl

private theorem OpenPlan.hide_width {bag : Vector (Fin n) (k+1)} (plan : OpenPlan bag m)
    (removed : Fin (k+1)) : (plan.hide removed).expression.width = plan.expression.width :=
  Nat.max_eq_right plan.expression.width_boundary

private inductive Alignment (l : Nat) : Nat → Type
  | finish (positions : Fin k → Fin l) : Alignment l k
  | retire (removed : Fin (k+1)) (rest : Alignment l k) : Alignment l (k+1)

/-- Decisions depend only on the two bags. Names retire in their original order. -/
private def alignment {k : Nat} (bag : Vector (Fin n) k) (parent : Vector (Fin n) l) :
    Option (Alignment l k) :=
  match k,bag with
  | 0,old => (matchBoundary old parent).map fun common => .finish common.positions.get
  | width+1,old =>
    match (List.finRange (width+1)).find? (fun i => (findName parent (old.get i)).isNone) with
    | some removed => (alignment (without old removed) parent).map (.retire removed)
    | none => (matchBoundary old parent).map fun common => .finish common.positions.get

private def Alignment.apply (parent : Vector (Fin n) l) :
    (steps : Alignment l k) → {bag : Vector (Fin n) k} → (p : OpenPlan bag m) →
    {q : OpenPlan parent m // q.expression.width ≤ max l p.expression.width ∧
      q.expression.depth ≤ p.expression.depth + 2*k + 1}
  | .finish positions,_,p => ⟨p.reindex parent positions,Nat.le_refl _,by
      change p.expression.depth+1 ≤ p.expression.depth+2*k+1
      omega⟩
  | .retire removed rest,_,p =>
    let q := Alignment.apply parent rest (p.hide removed)
    ⟨q.val,by simpa only [OpenPlan.hide_width] using q.property.1,by
      have prior := q.property.2
      change _ ≤ p.expression.depth + 1 + 1 + 2*_ + 1 at prior
      omega⟩

private theorem Alignment.apply_agrees (parent : Vector (Fin n) l) (steps : Alignment l k)
    {bag : Vector (Fin n) k} (a b : OpenPlan bag m) (same : a.meaning = b.meaning) :
    (steps.apply parent a).val.meaning = (steps.apply parent b).val.meaning := by
  induction steps with
  | finish positions => simp only [Alignment.apply,OpenPlan.meaning_reindex,same]
  | retire removed rest prior =>
    simp only [Alignment.apply]
    apply prior
    simp only [OpenPlan.meaning_hide,same]

private def OpenPlan.align {bag : Vector (Fin n) k} (plan : OpenPlan bag m)
    (parent : Vector (Fin n) l) :
    Option {q : OpenPlan parent m // q.expression.width ≤ max l plan.expression.width ∧
      q.expression.depth ≤ plan.expression.depth + 2*k + 1} :=
  (alignment bag parent).map fun steps => steps.apply parent plan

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

private theorem assemble_meaning {bag : Vector (Fin n) k} (bound : k ≤ width)
    (parts : List (BoundedPlan bag m width)) (order : JoinOrder) :
    (assemble order bag bound parts).val.meaning =
      parts.foldr (fun p r => p.val.meaning.join r) PlanMeaning.empty := by
  have compatible (a b : BoundedPlan bag m width) :
      (joinBounded a b).val.meaning = a.val.meaning.join b.val.meaning := OpenPlan.meaning_join _ _
  cases order with
  | linear =>
    induction parts with
    | nil => rfl
    | cons a rest prior =>
      change (joinBounded a (assemble .linear bag bound rest)).val.meaning = _
      rw [compatible,prior,List.foldr_cons]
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
      rw [tree.fold_map joinBounded id (fun p : BoundedPlan bag m width => p.val.meaning) PlanMeaning.join compatible,tree.fold_ordered _ _ PlanMeaning.empty
        PlanMeaning.join_assoc PlanMeaning.join_empty PlanMeaning.empty_join,leaves,List.foldr_append]
      have identity : empty.val.meaning = PlanMeaning.empty := rfl
      simp only [List.foldr_cons,List.foldr_nil,Function.comp_apply,id_eq,identity,PlanMeaning.empty_join]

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


private def treeMeaning {tree : BagTree n m} (plan : TreePlan tree order) : PlanMeaning n m tree.rootBag.size :=
  plan.val.val.meaning

private def ForestPlan.meanings {bag : Vector (Fin n) k} (p : ForestPlan bag m width count depth order) :
    List (PlanMeaning n m k) :=
  p.parts.map fun plan => plan.val.meaning

private theorem assemble_agrees {bag : Vector (Fin n) k} (bound : k ≤ width)
    (a b : List (BoundedPlan bag m width))
    (same : a.map (fun p => p.val.meaning) = b.map (fun p => p.val.meaning)) :
    (assemble .balanced bag bound a).val.meaning = (assemble .linear bag bound b).val.meaning := by
  rw [assemble_meaning,assemble_meaning]
  simpa only [List.foldr_map,Function.comp_apply] using
    congrArg (List.foldr PlanMeaning.join PlanMeaning.empty) same

mutual
private theorem compileTree_agrees (target : LifeIndependent.Edges n) (tree : BagTree n target.size) :
    (compileTree .balanced target tree).map treeMeaning = (compileTree .linear target tree).map treeMeaning := by
  cases tree with
  | node vertices owned children =>
    simp only [compileTree]
    split
    · rfl
    · let bag := vertices.toVector
      let bound : vertices.size ≤ max vertices.size children.width := Nat.le_max_left _ _
      have below := compileForest_agrees target bag bound children (Nat.le_max_right _ _)
      cases h : compileOwned target bag bound owned with
      | none => simp [bag,h]
      | some here =>
        simp only [bag,h,Option.bind_some]
        cases hb : compileForest .balanced target bag bound children (Nat.le_max_right _ _) <;>
          cases hl : compileForest .linear target bag bound children (Nat.le_max_right _ _) <;>
          rw [hb,hl] at below <;> (try simp only [Option.map_none,Option.map_some,Option.some.injEq] at below)
        · simp [bag,hb,hl]
        · contradiction
        · contradiction
        · rename_i left right
          simp only [bag,hb,hl]
          change some (((assemble .balanced bag bound here.val).val.join
            (assemble .balanced bag bound left.parts).val).meaning) =
            some (((assemble .linear bag bound here.val).val.join
              (assemble .linear bag bound right.parts).val).meaning)
          have sameParts : left.meanings = right.meanings := Option.some.inj below
          rw [OpenPlan.meaning_join,OpenPlan.meaning_join,assemble_agrees bound here.val here.val rfl,
            assemble_agrees bound _ _ sameParts]

private theorem compileForest_agrees (target : LifeIndependent.Edges n) (bag : Vector (Fin n) k)
    (interfaceWidth : k ≤ maxWidth) (forest : BagForest n target.size) (bound : forest.width ≤ maxWidth) :
    (compileForest .balanced target bag interfaceWidth forest bound).map ForestPlan.meanings =
      (compileForest .linear target bag interfaceWidth forest bound).map ForestPlan.meanings := by
  cases forest with
  | nil => rfl
  | cons child rest =>
    cases child with
    | node vertices owned children =>
      let child := BagTree.node vertices owned children
      let restBound : rest.width ≤ maxWidth := Nat.le_trans (Nat.le_max_right _ _) bound
      have here := compileTree_agrees target child
      have later := compileForest_agrees target bag interfaceWidth rest restBound
      simp only [compileForest]
      cases hb : compileTree .balanced target child <;> cases hl : compileTree .linear target child <;>
        rw [hb,hl] at here <;> (try simp only [Option.map_none,Option.map_some,Option.some.injEq] at here)
      · simp [child,hb,hl]
      · contradiction
      · contradiction
      · rename_i a b
        simp only [child,hb,hl,Option.bind_some,OpenPlan.align,BagTree.rootBag]
        cases ha : alignment vertices.toVector bag with
        | none => simp [ha]
        | some steps =>
          have aligned := Alignment.apply_agrees bag steps a.val.val b.val.val (Option.some.inj here)
          try simp only [ha,Option.map_some,Option.bind_some]
          cases rb : compileForest .balanced target bag interfaceWidth rest restBound <;>
            cases rl : compileForest .linear target bag interfaceWidth rest restBound <;>
            rw [rb,rl] at later <;> (try simp only [Option.map_none,Option.map_some,Option.some.injEq] at later)
          · simp [rb,rl]
          · contradiction
          · contradiction
          · rename_i left right
            try simp only [rb,rl,Option.bind_some]
            change some ((steps.apply bag a.val.val).val.meaning :: left.meanings) =
              some ((steps.apply bag b.val.val).val.meaning :: right.meanings)
            rw [aligned,show left.meanings = right.meanings from Option.some.inj later]
end

structure CheckedDecomposition (target : LifeIndependent.Edges n) (maxWidth : Nat) where
  boundaryCount : Nat
  privateCount : Nat
  edgeCount : Nat
  expression : Expression boundaryCount privateCount edgeCount
  numbering : GraphEncoding.Relabeling (edges expression) target
  width_le : expression.width ≤ maxWidth

private def completeNumbering (target : LifeIndependent.Edges n) (tree : BagTree n target.size)
    (checked : TreePlan tree order) :
    Option {p : CheckedDecomposition target tree.width // HasDepth order p.expression.depth tree.depthBound} :=
  let plan := checked.val.val
  match GraphEncoding.inferIndexMap (tree.rootBag.toVector ++ plan.privateNames),
      GraphEncoding.inferIndexMap plan.edgeNames with
  | some vertex,some arc =>
    (verifyInput plan.expression target vertex.val arc.val).map fun mapping =>
      ⟨⟨tree.rootBag.size,plan.r,plan.arcCount,plan.expression,mapping,checked.val.property⟩,checked.property⟩
  | _,_ => none

private def compileBagsUsing (order : JoinOrder) (target : LifeIndependent.Edges n)
    (tree : BagTree n target.size) : Option {p : CheckedDecomposition target tree.width //
      HasDepth order p.expression.depth tree.depthBound} :=
  (compileTree order target tree).bind (completeNumbering target tree)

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

private def PlanMeaning.close {bag : Vector (Fin n) k} (p : PlanMeaning n m k) (data : NamedInput n m d) :
    Radix :=
  NamedSeparatorGlue.closeScores (data.pins ∘ bag.get) (data.states ∘ bag.get) (p.score data)

private theorem OpenPlan.numberedScore_eq (target : LifeIndependent.Edges n) {bag : Vector (Fin n) k}
    (p : OpenPlan bag target.size) (mapping : GraphEncoding.Relabeling (edges p.expression) target)
    (vertex : mapping.vertex.rank = (bag ++ p.privateNames).get)
    (arc : ∀ i, mapping.edge.rank (edgeIndex p.expression i) = p.edgeNames.get i)
    (data : NamedInput n target.size d) :
    numberedScore p.expression mapping data = p.meaning.close (bag := bag) data := by
  have arcs : mapping.edge.rank ∘ edgeIndex p.expression = p.edgeNames.get := funext arc
  unfold numberedScore PlanMeaning.close OpenPlan.meaning OpenPlan.score NamedSeparatorGlue.Expression.closedScalar
  rw [vertex,arcs]
  simp only [get_left,get_right]
  rfl

private theorem compileBagsUsing_score (order : JoinOrder) (target : LifeIndependent.Edges n)
    (tree : BagTree n target.size) (plan : CheckedDecomposition target tree.width)
    (ok : (compileBagsUsing order target tree).map Subtype.val = some plan) :
    ∃ p, compileTree order target tree = some p ∧
      ∀ (d : Nat) (data : NamedInput n target.size d),
        numberedScore plan.expression plan.numbering data = (treeMeaning p).close (bag := tree.rootBag.toVector) data := by
  unfold compileBagsUsing at ok
  cases ht : compileTree order target tree with
  | none => simp [ht] at ok
  | some p =>
    rw [ht] at ok
    change (completeNumbering target tree p).map Subtype.val = some plan at ok
    unfold completeNumbering at ok
    dsimp only at ok
    cases hv : GraphEncoding.inferIndexMap (tree.rootBag.toVector ++ p.val.val.privateNames) <;>
      cases ha : GraphEncoding.inferIndexMap p.val.val.edgeNames <;> (try simp only [hv,ha] at ok)
    · cases ok
    · cases ok
    · cases ok
    · rename_i vertex arc
      cases hm : verifyInput p.val.val.expression target vertex.val arc.val with
      | none => simp [hm] at ok
      | some mapping =>
        rw [hm] at ok
        have equal := Option.some.inj ok
        subst plan
        obtain ⟨namedVertices,namedEdges⟩ := verifyInput_names _ _ _ _ _ hm
        rw [vertex.property.1] at namedVertices
        have arcs (i : Fin p.val.val.arcCount) :
            mapping.edge.rank (edgeIndex p.val.val.expression i) = p.val.val.edgeNames.get i :=
          (namedEdges i).trans (congrArg (fun names => names.get i) arc.property.1)
        exact ⟨p,rfl,fun _ data => p.val.val.numberedScore_eq target mapping namedVertices arcs data⟩

theorem compileBags_scores (target : LifeIndependent.Edges n) (tree : BagTree n target.size)
    (balanced linear : CheckedDecomposition target tree.width)
    (hb : compileBags target tree = some balanced) (hl : compileBagsLinear target tree = some linear)
    (data : NamedInput n target.size d) :
    numberedScore balanced.expression balanced.numbering data = numberedScore linear.expression linear.numbering data := by
  obtain ⟨b,bt,scoreB⟩ := compileBagsUsing_score .balanced target tree balanced hb
  obtain ⟨l,lt,scoreL⟩ := compileBagsUsing_score .linear target tree linear hl
  have same := compileTree_agrees target tree
  rw [bt,lt] at same
  rw [scoreB d data,scoreL d data,show treeMeaning b = treeMeaning l from Option.some.inj same]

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

/-- Both compilation orders assign the same ordinals to HighLife programs in the input layout. -/
theorem compileBags_highObserved_eq (target : LifeIndependent.Edges n) (tree : BagTree n target.size)
    (balanced linear : CheckedDecomposition target tree.width)
    (hb : compileBags target tree = some balanced) (hl : compileBagsLinear target tree = some linear)
    (atlas : Atlas true) (requests : List Observation) :
    balanced.highObserved atlas requests = linear.highObserved atlas requests :=
  highInputObserved_eq_of_scores balanced.expression linear.expression balanced.numbering linear.numbering
    (compileBags_scores target tree balanced linear hb hl) atlas requests

/-- Both compilation orders assign the same ordinals to Life programs with all auxiliary choices. -/
theorem compileBags_lifeObserved_eq (target : LifeIndependent.Edges n) (tree : BagTree n target.size)
    (balanced linear : CheckedDecomposition target tree.width)
    (hb : compileBags target tree = some balanced) (hl : compileBagsLinear target tree = some linear)
    (atlas : Atlas false) (requests : List Observation) :
    balanced.lifeObserved atlas requests = linear.lifeObserved atlas requests :=
  lifeInputObserved_eq_of_scores balanced.expression linear.expression balanced.numbering linear.numbering
    (compileBags_scores target tree balanced linear hb hl) atlas requests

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
