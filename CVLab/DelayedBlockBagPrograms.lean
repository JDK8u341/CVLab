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

private theorem without_exact (bag : Vector (Fin n) (k+1)) (removed : Fin (k+1)) :
    without bag removed = bag.eraseIdx removed.val removed.isLt := by
  apply Vector.ext
  intro i h
  have erased := Vector.getElem_eraseIdx (xs := bag) removed.isLt (j := i) (by omega)
  refine Eq.trans ?_ erased.symm
  unfold without
  rw [Vector.getElem_ofFn]
  unfold remainingIndex
  split <;> rfl

private theorem without_counts (bag : Vector (Fin n) (k+1)) (removed : Fin (k+1)) (name : Fin n) :
    (without bag removed).toList.count name + (if bag.get removed == name then 1 else 0) =
      bag.toList.count name := by
  rw [without_exact, Vector.toList_eraseIdx,List.eraseIdx_eq_take_drop_succ,List.count_append]
  have index : removed.val < bag.toList.length := by simpa only [Vector.length_toList] using removed.isLt
  have split := List.take_append_drop (l := bag.toList) removed.val
  have tail := List.drop_eq_getElem_cons index
  have count := congrArg (List.count name) split
  rw [List.count_append,tail,List.count_cons] at count
  have read : bag.toList[removed.val] = bag.get removed := by rw [Vector.getElem_toList]; rfl
  rw [read] at count
  split <;> split at count <;> simp_all <;> omega

private theorem without_preserves_remaining (bag : Vector (Fin n) (k+1)) (removed namePos : Fin (k+1)) :
    Fin.lastCases (bag.get removed) (without bag removed).get (moveLast removed namePos) = bag.get namePos := by
  by_cases selected : namePos = removed
  · simp [moveLast,selected]
  · by_cases lower : namePos.val < removed.val
    · have bound : namePos.val < k := by have := removed.isLt; omega
      let j : Fin k := ⟨namePos.val,bound⟩
      have same : moveLast removed namePos = j.castSucc := by simp [moveLast,selected,lower,j]
      rw [same,Fin.lastCases_castSucc]
      unfold without
      rw [show (Vector.ofFn (fun i => bag.get (remainingIndex removed i))).get j =
        bag.get (remainingIndex removed j) from Vector.getElem_ofFn j.isLt]
      have exactIndex : remainingIndex removed j = namePos := by simp [remainingIndex,j,lower]
      rw [exactIndex]
    · have distinct : namePos.val ≠ removed.val := fun eq => selected (Fin.ext eq)
      have bound : namePos.val-1 < k := by have := namePos.isLt; omega
      let j : Fin k := ⟨namePos.val-1,bound⟩
      have same : moveLast removed namePos = j.castSucc := by
        simp only [moveLast,if_neg selected,if_neg lower]
        rfl
      rw [same,Fin.lastCases_castSucc]
      unfold without
      rw [show (Vector.ofFn (fun i => bag.get (remainingIndex removed i))).get j =
        bag.get (remainingIndex removed j) from Vector.getElem_ofFn j.isLt]
      have above : ¬ j.val < removed.val := by change ¬ namePos.val-1 < removed.val; omega
      have exactIndex : remainingIndex removed j = namePos := by
        simp only [remainingIndex,if_neg above]
        apply Fin.ext
        change namePos.val-1+1 = namePos.val
        omega
      rw [exactIndex]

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

private theorem findName_none (bag : Vector (Fin n) k) (name : Fin n) :
    findName bag name = none ↔ ∀ i, bag.get i ≠ name := by
  have h := NamedSeparatorGlue.findName_has bag name
  cases q : findName bag name with
  | none =>
    have excluded : ¬ ∃ i, bag.get i = name := by simpa [q] using h.symm
    exact ⟨fun _ i eq => excluded ⟨i,eq⟩,fun _ => rfl⟩
  | some index =>
    simp only [q,Option.some.injEq] at h ⊢
    have found :=  h.mp rfl
    constructor
    · intro bad
      cases bad
    · intro forbidden
      obtain ⟨pos,eq⟩ := found
      exact False.elim (forbidden pos eq)

private theorem countWithout_zero {n k : Nat} (bag : Vector (Fin n) k) (name : Fin n)
    (missing : ∀ i, bag.get i ≠ name) : bag.toList.count name = 0 := by
  apply List.count_eq_zero.mpr
  intro found
  obtain ⟨i,h,equal⟩ := List.mem_iff_getElem.mp found
  have bound : i < k := by simpa using h
  have value : bag.get ⟨i,bound⟩ = name := (Vector.getElem_toList (xs := bag) (i := i) h).symm.trans equal
  exact missing _ value

private theorem alignment_retired_names {n : Nat} {k l : Nat}
    (bag : Vector (Fin n) k) (parent : Vector (Fin n) l)
    (steps : Alignment l k) (ok : alignment bag parent = some steps)
    (p : OpenPlan bag m) (name : Fin n) :
    (steps.apply parent p).val.privateNames.toList.count name =
      p.privateNames.toList.count name + (if (findName parent name).isNone then bag.toList.count name else 0) := by
  induction steps with
  | @finish width positions =>
    cases width with
    | zero =>
      have empty : bag.toList = [] := List.eq_nil_of_length_eq_zero (by simp)
      rw [Alignment.apply]
      unfold OpenPlan.reindex
      rw [empty]
      simp
    | succ k =>
      simp only [alignment] at ok
      cases selected : (List.finRange (k+1)).find? (fun i => (findName parent (bag.get i)).isNone) with
      | none =>
        rw [Alignment.apply]
        unfold OpenPlan.reindex
        by_cases missing : (findName parent name).isNone
        · have absent : findName parent name = none := by cases h : findName parent name <;> simp_all
          have noneListed := List.find?_eq_none.mp selected
          have count := countWithout_zero bag name (fun i eq => by
            have fail := noneListed i (by simp only [List.finRange,List.mem_ofFn]; exact ⟨i,rfl⟩)
            simp [eq,absent] at fail)
          simp [Alignment.apply,OpenPlan.reindex,missing,count]
        · simp [Alignment.apply,OpenPlan.reindex,missing]
      | some i =>
        simp only [selected] at ok
        cases aux : alignment (without bag i) parent <;> simp [aux] at ok
  | retire removed rest prior =>
    simp only [alignment] at ok
    cases picked : (List.finRange (_+1)).find? (fun i => (findName parent (bag.get i)).isNone) with
    | none =>
      simp only [picked] at ok
      cases h : matchBoundary bag parent <;> simp [h] at ok
    | some i =>
      simp only [picked] at ok
      cases later : alignment (without bag i) parent with
      | none => simp [later] at ok
      | some next =>
        simp only [later,Option.map_some,Option.some.injEq,Alignment.retire.injEq] at ok
        obtain ⟨same,nextSame⟩ := ok
        have miss := List.find?_some (p := fun i => (findName parent (bag.get i)).isNone) picked
        rw [Alignment.apply]
        change (rest.apply parent (p.hide removed)).val.privateNames.toList.count name = _
        rw [prior (without bag removed) later (p.hide removed)]
        have privateCount := congrArg (List.count name) (congrArg PlanMeaning.locals (p.meaning_hide removed))
        change (p.hide removed).privateNames.toList.count name = (bag.get removed :: p.privateNames.toList).count name at privateCount
        rw [privateCount,List.count_cons]
        have counts := without_counts bag removed name
        by_cases absent : (findName parent name).isNone
        · rw [if_pos absent,if_pos absent]
          omega
        · have other : (bag.get removed == name) = false := by
            apply beq_eq_false_iff_ne.mpr
            intro eq
            exact absent (eq ▸ miss)
          simp [absent,other]

private def OpenPlan.incidence {bag : Vector (Fin n) k} {target : LifeIndependent.Edges n} (p : OpenPlan bag target.size) : Prop :=
  ∀ i, let edge := p.expression.piece (fun (_ _ : Fin 2) => 0) i
    let names := Sum.elim bag.get p.privateNames.get
    target[(p.edgeNames.get i).val] = (names edge.source,names edge.target)

private theorem join_ports_left {bag : Vector (Fin n) k} (a b : OpenPlan bag m)
    (v : Fin k ⊕ Fin a.r) :
    Sum.elim bag.get (a.join b).privateNames.get (NamedSeparatorGlue.intoLeft b.r v) =
      Sum.elim bag.get a.privateNames.get v := by
  cases v <;> simp [OpenPlan.join,NamedSeparatorGlue.intoLeft]

private theorem join_ports_right {bag : Vector (Fin n) k} (a b : OpenPlan bag m)
    (v : Fin k ⊕ Fin b.r) :
    Sum.elim bag.get (a.join b).privateNames.get (NamedSeparatorGlue.intoRight a.r v) =
      Sum.elim bag.get b.privateNames.get v := by
  cases v <;> simp [OpenPlan.join,NamedSeparatorGlue.intoRight]

private theorem OpenPlan.join_incidence {bag : Vector (Fin n) k} {target : LifeIndependent.Edges n}
    (a b : OpenPlan bag target.size) (ha : a.incidence (target := target)) (hb : b.incidence (target := target)) :
    (a.join b).incidence (target := target) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    change target[((a.edgeNames ++ b.edgeNames).get (i.castAdd b.arcCount)).val] = _
    rw [get_left]
    change _ = ((Sum.elim bag.get (a.join b).privateNames.get)
        ((NamedSeparatorGlue.combine (a.expression.piece _) (b.expression.piece _) (i.castAdd b.arcCount)).source),
      (Sum.elim bag.get (a.join b).privateNames.get)
        ((NamedSeparatorGlue.combine (a.expression.piece _) (b.expression.piece _) (i.castAdd b.arcCount)).target))
    simp only [NamedSeparatorGlue.combine,Fin.addCases_left,NamedSeparatorGlue.Edge.map,join_ports_left]
    exact ha i
  | right i =>
    change target[((a.edgeNames ++ b.edgeNames).get (i.natAdd a.arcCount)).val] = _
    rw [get_right]
    change _ = ((Sum.elim bag.get (a.join b).privateNames.get)
        ((NamedSeparatorGlue.combine (a.expression.piece _) (b.expression.piece _) (i.natAdd a.arcCount)).source),
      (Sum.elim bag.get (a.join b).privateNames.get)
        ((NamedSeparatorGlue.combine (a.expression.piece _) (b.expression.piece _) (i.natAdd a.arcCount)).target))
    simp only [NamedSeparatorGlue.combine,Fin.addCases_right,NamedSeparatorGlue.Edge.map,join_ports_right]
    exact hb i

private theorem OpenPlan.reindex_incidence {bag : Vector (Fin n) k} {target : LifeIndependent.Edges n}
    (p : OpenPlan bag target.size) (parent : Vector (Fin n) l) (map : Fin k → Fin l)
    (agrees : ∀ i, parent.get (map i) = bag.get i) (ok : p.incidence (target := target)) :
    (p.reindex parent map).incidence (target := target) := by
  intro i
  have names (v : Fin k ⊕ Fin p.r) :
      Sum.elim parent.get p.privateNames.get (Sum.map map id v) = Sum.elim bag.get p.privateNames.get v := by
    cases v
    · apply agrees
    · rfl
  simpa only [OpenPlan.reindex,Expression.piece,NamedSeparatorGlue.reindex,NamedSeparatorGlue.Edge.map,names] using ok i


private def hiddenSlot : Fin (k+1) ⊕ Fin r → Fin k ⊕ Fin (r+1) :=
  Sum.elim (Fin.lastCases (.inr 0) Sum.inl) (fun j => .inr j.succ)

private theorem OpenPlan.hide_incidence {bag : Vector (Fin n) (k+1)} {target : LifeIndependent.Edges n}
    (p : OpenPlan bag target.size) (removed : Fin (k+1)) (ok : p.incidence (target := target)) :
    (p.hide removed).incidence (target := target) := by
  intro i
  let after : Fin (p.r+1) → Fin n := (p.hide removed).privateNames.get
  let before := bag.get
  have names (v : Fin (k+1) ⊕ Fin p.r) :
      Sum.elim (without bag removed).get after
        (hiddenSlot (Sum.map (moveLast removed) id v)) =
        Sum.elim before p.privateNames.get v := by
    cases v with
    | inl boundary =>
      change Sum.elim (without bag removed).get after (Fin.lastCases (.inr 0) Sum.inl (moveLast removed boundary)) = _
      have distribution (pos : Fin (k+1)) :
          Sum.elim (without bag removed).get after (Fin.lastCases (.inr 0) Sum.inl pos) =
            Fin.lastCases (bag.get removed) (without bag removed).get pos := by
        cases pos using Fin.lastCases
        · simp only [Fin.lastCases_last,Sum.elim_inr,after,OpenPlan.hide,get_named_cons,Fin.cases_zero]
        · simp only [Fin.lastCases_castSucc,Sum.elim_inl]
      rw [distribution,without_preserves_remaining]
      rfl
    | inr loc =>
      change after loc.succ = p.privateNames.get loc
      simp only [after,OpenPlan.hide,get_named_cons,Fin.cases_succ]
  let edge := p.expression.piece (fun (_ _ : Fin 2) => 0) i
  change target[(p.edgeNames.get i).val] =
    (Sum.elim (without bag removed).get after (hiddenSlot (Sum.map (moveLast removed) id edge.source)),
     Sum.elim (without bag removed).get after (hiddenSlot (Sum.map (moveLast removed) id edge.target)))
  rw [names,names]
  exact ok i


private theorem alignment_incidence {bag : Vector (Fin n) k} {target : LifeIndependent.Edges n}
    (parent : Vector (Fin n) l) (steps : Alignment l k) (ok : alignment bag parent = some steps)
    (p : OpenPlan bag target.size) (valid : p.incidence (target := target)) :
    (steps.apply parent p).val.incidence (target := target) := by
  induction steps with
  | @finish width positions =>
    have sound (ok : (matchBoundary bag parent).map
        (fun common => Alignment.finish common.positions.get) = some (Alignment.finish positions)) :
        ∀ i, parent.get (positions i) = bag.get i := by
      cases h : matchBoundary bag parent with
      | none => simp [h] at ok
      | some common =>
        rw [h] at ok
        have same := Option.some.inj ok
        cases same
        exact common.agrees
    rw [Alignment.apply]
    apply p.reindex_incidence parent positions _ valid
    apply sound
    cases width with
    | zero => exact ok
    | succ width =>
      simp only [alignment] at ok
      cases prev : (List.finRange (width+1)).find? (fun i => (findName parent (bag.get i)).isNone) with
      | none => rw [prev] at ok; exact ok
      | some removed =>
        rw [prev] at ok
        cases h : alignment (without bag removed) parent <;> simp [h] at ok
  | @retire width removed rest prior =>
    simp only [alignment] at ok
    cases finding : (List.finRange (width+1)).find? (fun i => (findName parent (bag.get i)).isNone) with
    | none =>
      rw [finding] at ok
      cases h : matchBoundary bag parent <;> simp [h] at ok
    | some selected =>
      simp only [finding] at ok
      cases h : alignment (without bag selected) parent with
      | none => simp [h] at ok
      | some restPlan =>
        rw [h] at ok
        have same := Option.some.inj ok
        cases same
        rw [Alignment.apply]
        apply prior h (p.hide removed)
        exact p.hide_incidence removed valid

private theorem empty_incidence (bag : Vector (Fin n) k) (target : LifeIndependent.Edges n) :
    (OpenPlan.empty bag target.size).incidence (target := target) := fun i => i.elim0

private theorem edge_incidence (target : LifeIndependent.Edges n) (bag : Vector (Fin n) k) (i : Fin target.size)
    (s t : Fin k) (source : bag.get s = target[i.val].1) (dest : bag.get t = target[i.val].2) :
    (⟨0,1,.edge s t,#v[],#v[i]⟩ : OpenPlan bag target.size).incidence (target := target) := by
  intro a
  have zero : a = 0 := by
    apply Fin.ext
    have bound : a.val < 1 := a.isLt
    exact Nat.lt_one_iff.mp bound
  subst a
  change target[i.val] = (bag.get s,bag.get t)
  exact Prod.ext source.symm dest.symm

private theorem list_mem_vector {v : Vector α k} {name : α} : name ∈ v.toList ↔ ∃ i, v.get i = name := by
  constructor
  · intro h
    obtain ⟨i,hi,same⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨i,by simpa using hi⟩,(Vector.getElem_toList (xs := v) hi).symm.trans same⟩
  · rintro ⟨i,same⟩
    have hi : i.val < v.toList.length := by simp
    exact List.mem_iff_getElem.mpr ⟨i.val,hi,(Vector.getElem_toList (xs := v) hi).trans same⟩

private theorem findName_parent (bag : Vector (Fin n) k) (name : Fin n) :
    (findName bag name).isSome = bag.toArray.contains name := by
  apply Bool.eq_iff_iff.mpr
  rw [NamedSeparatorGlue.findName_has,Array.contains_iff_mem,← Array.mem_toList,← list_mem_vector]

private theorem list_unique_count {xs : List (Fin n)} :
    xs.Nodup ↔ ∀ a, xs.count a ≤ 1 := by
  induction xs with
  | nil => simp
  | cons head rest prior =>
    rw [List.nodup_cons,prior]
    constructor
    · rintro ⟨absent,lower⟩ a
      by_cases eq : head = a
      · subst a
        simp only [List.count_cons_self,List.count_eq_zero.mpr absent,Nat.zero_add,Nat.le_refl]
      · simpa only [List.count_cons_of_ne eq] using lower a
    · intro bounded
      have h := bounded head
      rw [List.count_cons_self] at h
      refine ⟨List.count_eq_zero.mp (by omega),fun a => ?_⟩
      exact Nat.le_trans List.count_le_count_cons (bounded a)

private theorem list_vector_unique (v : Vector (Fin n) k) :
    v.toList.Nodup ↔ ∀ i j, v.get i = v.get j → i = j := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  constructor
  · intro unique i j same
    by_cases eq : i = j
    · exact eq
    · have different : i.val ≠ j.val := fun h => eq (Fin.ext h)
      have wi : i.val < v.toList.length := by simp
      have wj : j.val < v.toList.length := by simp
      rcases Nat.lt_or_gt_of_ne different with h|h
      · exact False.elim (unique _ _ wi wj h (by simp only [Vector.getElem_toList]; exact same))
      · exact False.elim (unique _ _ wj wi h (by simp only [Vector.getElem_toList]; exact same.symm))
  · intro unique i j wi wj before same
    have ii : i < k := by simpa using wi
    have jj : j < k := by simpa using wj
    have eq : (⟨i,ii⟩ : Fin k) = ⟨j,jj⟩ :=
      unique _ _ same
    have eqVal : i = j := congrArg Fin.val eq
    omega

private theorem count_once_of_unique (bag : Vector (Fin n) k)
    (unique : ∀ i j, bag.get i = bag.get j → i = j) (name : Fin n) :
    bag.toList.count name = if bag.toArray.contains name then 1 else 0 := by
  have atMost := list_unique_count.mp ((list_vector_unique bag).mpr unique) name
  simp only [Array.contains_iff_mem,← Array.mem_toList]
  by_cases h : name ∈ bag.toList
  · rw [if_pos h]
    have := List.count_pos_iff.mpr h
    omega
  · rw [if_neg h,List.count_eq_zero.mpr h]

private theorem indexMap_count (v : Vector (Fin n) k) :
    (GraphEncoding.inferIndexMap v).isSome = true ↔ ∀ name, v.toList.count name = 1 := by
  rw [GraphEncoding.inferIndexMap_has,← list_vector_unique,list_unique_count]
  constructor
  · rintro ⟨unique,covers⟩ name
    have positive := List.count_pos_iff.mpr (list_mem_vector.mpr (covers name))
    have atMost := unique name
    omega
  · intro counts
    exact ⟨fun j => Nat.le_of_eq (counts j),fun j => list_mem_vector.mp (List.count_pos_iff.mp (by rw [counts]; decide))⟩

private theorem alignment_has (bag : Vector (Fin n) k) (parent : Vector (Fin n) l)
    (unique : distinct parent = true) : (alignment bag parent).isSome = true := by
  have finish {p : Nat} (v : Vector (Fin n) p) (present : ∀ i, ∃ j, parent.get j = v.get i) :
      ((matchBoundary v parent).map (fun common => Alignment.finish common.positions.get)).isSome = true := by
    have found := (NamedSeparatorGlue.matchBoundary_has v parent).mpr
      ⟨(NamedSeparatorGlue.distinct_exact _).mp unique,present⟩
    cases answer : matchBoundary v parent <;> simp_all
  induction k with
  | zero =>
    exact finish bag fun i => i.elim0
  | succ k prior =>
    rw [alignment]
    split
    · rename_i removed _
      have found := prior (without bag removed)
      cases answer : alignment (without bag removed) parent <;> simp_all
    · rename_i missing
      apply finish
      intro i
      have listed : i ∈ List.finRange (k+1) := by simp only [List.finRange,List.mem_ofFn]; exact ⟨i,rfl⟩
      have accepted := List.find?_eq_none.mp missing i listed
      apply (NamedSeparatorGlue.findName_has parent (bag.get i)).mp
      cases h : findName parent (bag.get i) <;> simp_all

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

mutual
def BagTree.sources (name : Fin n) (parentHas : Bool) : BagTree n m → Nat
  | .node vertices _ children =>
    let here := vertices.contains name
    (if here && !parentHas then 1 else 0) + children.sources name here
def BagForest.sources (name : Fin n) (parentHas : Bool) : BagForest n m → Nat
  | .nil => 0
  | .cons child rest => child.sources name parentHas + rest.sources name parentHas
end

mutual
def BagTree.occurs (name : Fin n) : BagTree n m → Prop
  | .node vertices _ children => vertices.contains name = true ∨ children.occurs name
def BagForest.occurs (name : Fin n) : BagForest n m → Prop
  | .nil => False
  | .cons child rest => child.occurs name ∨ rest.occurs name
end

mutual
theorem BagTree.sources_le (name : Fin n) (tree : BagTree n m) :
    tree.sources name true ≤ tree.sources name false := by
  cases tree with
  | node names _ children => simp [BagTree.sources,BagForest.sources]
theorem BagForest.sources_le (name : Fin n) (forest : BagForest n m) :
    forest.sources name true ≤ forest.sources name false := by
  cases forest with
  | nil => exact Nat.le_refl _
  | cons child rest =>
    exact Nat.add_le_add (BagTree.sources_le name child) (rest.sources_le name)
end

mutual
theorem BagTree.occurs_iff_sources_pos (name : Fin n) (tree : BagTree n m) :
    tree.occurs name ↔ 0 < tree.sources name false := by
  cases tree with
  | node names owned children =>
    simp only [BagTree.occurs,BagForest.occurs,BagTree.sources,BagForest.sources]
    cases h : names.contains name
    · simp only [h, Bool.false_eq_true, false_or, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Nat.zero_add]
      exact children.occurs_iff_sources_pos name
    · simp; omega
theorem BagForest.occurs_iff_sources_pos (name : Fin n) (forest : BagForest n m) :
    forest.occurs name ↔ 0 < forest.sources name false := by
  cases forest with
  | nil => simp [BagTree.occurs,BagForest.occurs,BagTree.sources,BagForest.sources]
  | cons child rest =>
    simp only [BagTree.occurs,BagForest.occurs,BagTree.sources,BagForest.sources,child.occurs_iff_sources_pos name,rest.occurs_iff_sources_pos name]
    omega
end

-- A component that is attached to the parent cannot disappear and then restart below an empty bag.
mutual
def BagTree.attached (name : Fin n) : BagTree n m → Prop
  | .node vertices _ children =>
    if vertices.contains name then children.attached name else ¬ children.occurs name
def BagForest.attached (name : Fin n) : BagForest n m → Prop
  | .nil => True
  | .cons child rest => child.attached name ∧ rest.attached name
end

mutual
theorem BagTree.attached_iff_no_sources (name : Fin n) (tree : BagTree n m) :
    tree.attached name ↔ tree.sources name true = 0 := by
  cases tree with
  | node names owned children =>
    simp only [BagTree.attached,BagForest.attached,BagTree.sources,BagForest.sources]
    cases h : names.contains name
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false,Bool.false_eq_true,Nat.zero_add]
      rw [children.occurs_iff_sources_pos]
      omega
    · simp only [↓reduceIte, Bool.not_true, Bool.and_false,Bool.false_eq_true,Nat.zero_add]
      exact children.attached_iff_no_sources name
theorem BagForest.attached_iff_no_sources (name : Fin n) (forest : BagForest n m) :
    forest.attached name ↔ forest.sources name true = 0 := by
  cases forest with
  | nil => simp [BagTree.attached,BagForest.attached,BagTree.sources,BagForest.sources]
  | cons child rest =>
    simp only [BagTree.attached,BagForest.attached,BagTree.sources,BagForest.sources, child.attached_iff_no_sources, rest.attached_iff_no_sources]
    omega
end

mutual
def BagTree.connected (name : Fin n) : BagTree n m → Prop
  | .node vertices _ children =>
    if vertices.contains name then children.attached name else children.connected name
def BagForest.connected (name : Fin n) : BagForest n m → Prop
  | .nil => True
  | .cons child rest => child.connected name ∧ rest.connected name ∧
    ¬ (child.occurs name ∧ rest.occurs name)
end

mutual
theorem BagTree.connected_iff (name : Fin n) (tree : BagTree n m) :
    tree.connected name ↔ tree.sources name false ≤ 1 := by
  cases tree with
  | node names owned children =>
    simp only [BagTree.connected,BagForest.connected,BagTree.sources,BagForest.sources]
    cases h : names.contains name
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and,Nat.zero_add]
      exact children.connected_iff name
    · simp only [↓reduceIte, Bool.not_false,Bool.and_self, BagForest.attached_iff_no_sources]
      omega
theorem BagForest.connected_iff (name : Fin n) (forest : BagForest n m) :
    forest.connected name ↔ forest.sources name false ≤ 1 := by
  cases forest with
  | nil => simp [BagTree.connected,BagForest.connected,BagTree.sources,BagForest.sources]
  | cons child rest =>
    simp only [BagTree.connected,BagForest.connected,BagTree.sources,BagForest.sources,child.connected_iff,rest.connected_iff,child.occurs_iff_sources_pos,
      rest.occurs_iff_sources_pos]
    omega
end

theorem BagTree.unique_source (name : Fin n) (tree : BagTree n m) :
    tree.sources name false = 1 ↔ tree.connected name ∧ tree.occurs name := by
  rw [tree.connected_iff,tree.occurs_iff_sources_pos]
  omega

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


/-- The bag lists have no repeated vertices, and an owned arc has both endpoints in its bag. -/
private def owns (target : LifeIndependent.Edges n) (bag : Vector (Fin n) k) (owned : List (Fin target.size)) : Prop :=
  ∀ i ∈ owned, (findName bag target[i.val].1).isSome = true ∧ (findName bag target[i.val].2).isSome = true

mutual
def BagTree.locallyValid (target : LifeIndependent.Edges n) : BagTree n target.size → Prop
  | .node names edges children =>
    distinct names.toVector = true ∧ owns target names.toVector edges ∧ children.locallyValid target
def BagForest.locallyValid (target : LifeIndependent.Edges n) : BagForest n target.size → Prop
  | .nil => True
  | .cons child rest => child.locallyValid target ∧ rest.locallyValid target
end

mutual
def BagTree.ownedEdges : BagTree n m → List (Fin m)
  | .node _ here children => here ++ children.ownedEdges
def BagForest.ownedEdges : BagForest n m → List (Fin m)
  | .nil => []
  | .cons child rest => child.ownedEdges ++ rest.ownedEdges
end

private def ownedLists (parts : List (BoundedPlan bag m width)) : List (Fin m) :=
  parts.flatMap fun p => p.val.edgeNames.toList

private def privateLists {bag : Vector (Fin n) k} (parts : List (BoundedPlan bag m width)) : List (Fin n) :=
  parts.flatMap fun p => p.val.privateNames.toList

private theorem assemble_lists {bag : Vector (Fin n) k} (bound : k ≤ width)
    (parts : List (BoundedPlan bag m width)) (order : JoinOrder) :
    (assemble order bag bound parts).val.edgeNames.toList = ownedLists parts ∧
      (assemble order bag bound parts).val.privateNames.toList = privateLists parts := by
  let asMeaning := fun (plan : BoundedPlan bag m width) => plan.val.meaning
  let ordered := fun (ps : List (BoundedPlan bag m width)) => ps.foldr (fun p r => (asMeaning p).join r) PlanMeaning.empty
  have arcs (ps : List (BoundedPlan bag m width)) : (ordered ps).arcs = ownedLists ps := by
    induction ps with
    | nil => rfl
    | cons p rest prior =>
      change p.val.edgeNames.toList ++ (ordered rest).arcs = p.val.edgeNames.toList ++ ownedLists rest
      rw [prior]
  have names (ps : List (BoundedPlan bag m width)) : (ordered ps).locals = privateLists ps := by
    induction ps with
    | nil => rfl
    | cons p rest prior =>
      change p.val.privateNames.toList ++ (ordered rest).locals = p.val.privateNames.toList ++ privateLists rest
      rw [prior]
  have meaning : (assemble order bag bound parts).val.meaning = ordered parts :=
    assemble_meaning bound parts order
  exact ⟨(congrArg PlanMeaning.arcs meaning).trans (arcs parts),
    (congrArg PlanMeaning.locals meaning).trans (names parts)⟩

private theorem assemble_incidence {bag : Vector (Fin n) k} {target : LifeIndependent.Edges n}
    (bound : k ≤ width) (parts : List (BoundedPlan bag target.size width)) (order : JoinOrder)
    (valid : ∀ p ∈ parts, p.val.incidence (target := target)) :
    (assemble order bag bound parts).val.incidence (target := target) := by
  cases order with
  | linear =>
    induction parts with
    | nil => exact empty_incidence bag target
    | cons head tail prior =>
      exact head.val.join_incidence _ (valid head (by simp)) (prior (fun p seen => valid p (by simp [seen])))
  | balanced =>
    let empty : BoundedPlan bag target.size width := ⟨.empty bag _,bound⟩
    dsimp only [assemble]
    split
    · exact empty_incidence bag target
    · rename_i tree found
      have ordered := NamedBalancedFold.balanced_flat (parts ++ [empty])
      rw [found] at ordered
      have leaves : tree.flat = parts ++ [empty] := by simpa using ordered
      have each : ∀ p ∈ tree.flat, p.val.incidence (target := target) := by
        intro p member
        rw [leaves,List.mem_append] at member
        rcases member with h|h
        · exact valid p h
        · obtain rfl := List.mem_singleton.mp h
          exact empty_incidence bag target
      clear leaves found ordered
      induction tree with
      | leaf p => exact each p (by simp [NamedBalancedFold.Tree.flat])
      | fork a b ha hb =>
        apply OpenPlan.join_incidence
        · apply ha
          intro p h
          exact each p (List.mem_append_left _ h)
        · apply hb
          intro p h
          exact each p (List.mem_append_right _ h)

private theorem compileOwned_exact (target : LifeIndependent.Edges n) (bag : Vector (Fin n) k)
    (bound : k ≤ width) (owned : List (Fin target.size)) :
    match compileOwned target bag bound owned with
    | none => ¬ owns target bag owned
    | some plan => owns target bag owned ∧ ownedLists plan.val = owned ∧ privateLists plan.val = [] ∧
      ∀ p ∈ plan.val, p.val.incidence (target := target) := by
  induction owned with
  | nil =>
    change owns target bag [] ∧ [] = [] ∧ [] = [] ∧ _
    simp [owns]
  | cons i rest prior =>
    rw [compileOwned]
    cases left : findName bag target[i.val].1 with
    | none =>
      change ¬ owns target bag (i::rest)
      intro valid
      have h := (valid i (by simp)).1
      rw [left] at h
      contradiction
    | some s =>
      cases right : findName bag target[i.val].2 with
      | none =>
        change ¬ owns target bag (i::rest)
        intro valid
        have h := (valid i (by simp)).2
        rw [right] at h
        contradiction
      | some t =>
        cases tail : compileOwned target bag bound rest with
        | none =>
          rw [tail] at prior
          change ¬ owns target bag (i::rest)
          exact fun valid => prior (fun j h => valid j (List.mem_cons_of_mem _ h))
        | some tailPlan =>
          rw [tail] at prior
          obtain ⟨valid,arcs,names,ports⟩ := prior
          simp only [left,right,tail]
          change _ ∧ _ ∧ _ ∧ _
          refine ⟨?_,?_,?_,?_⟩
          · intro j h
            rcases List.mem_cons.mp h with eq|later
            · subst j
              simp [left,right]
            · exact valid j later
          · exact congrArg (i :: ·) arcs
          · exact names
          · intro p h
            rcases List.mem_cons.mp h with eq|later
            · subst p
              exact edge_incidence target bag i s t (NamedSeparatorGlue.findName_correct _ _ _ left)
                (NamedSeparatorGlue.findName_correct _ _ _ right)
            · exact ports p later

private theorem alignment_arcs {bag : Vector (Fin n) k} (parent : Vector (Fin n) l)
    (steps : Alignment l k) (p : OpenPlan bag m) :
    (steps.apply parent p).val.edgeNames.toList = p.edgeNames.toList := by
  induction steps with
  | finish => rw [Alignment.apply]; rfl
  | retire removed rest prior =>
    rw [Alignment.apply]
    exact prior (p.hide removed)

private def TreeFacts (target : LifeIndependent.Edges n) (tree : BagTree n target.size)
    (plan : TreePlan tree order) : Prop :=
  plan.val.val.incidence (target := target) ∧
    plan.val.val.edgeNames.toList = tree.ownedEdges ∧
    ∀ name, plan.val.val.privateNames.toList.count name = match tree with
      | .node vertices _ children => children.sources name (vertices.contains name)

private def ForestFacts (target : LifeIndependent.Edges n) (bag : Vector (Fin n) k)
    (forest : BagForest n target.size) (plan : ForestPlan bag target.size width forest.count forest.alignedDepth order) : Prop :=
  (∀ p ∈ plan.parts, p.val.incidence (target := target)) ∧
    ownedLists plan.parts = forest.ownedEdges ∧
    ∀ name, (privateLists plan.parts).count name = forest.sources name (bag.toArray.contains name)

mutual
private theorem compileTree_exact (order : JoinOrder) (target : LifeIndependent.Edges n) (tree : BagTree n target.size) :
    match compileTree order target tree with
    | none => ¬ tree.locallyValid target
    | some result => tree.locallyValid target ∧ TreeFacts target tree result := by
  cases tree with
  | node names owned children =>
    let bag := names.toVector
    let width := max names.size children.width
    let bound : names.size ≤ width := Nat.le_max_left _ _
    let forestBound : children.width ≤ width := Nat.le_max_right _ _
    have rest := compileForest_exact order target bag bound children forestBound
    have ownedResult := compileOwned_exact target bag bound owned
    rw [compileTree]
    by_cases unique : distinct bag = true
    · have guard : (!distinct bag) = false := by simp [unique]
      simp only [bag] at guard
      simp only [guard,Bool.false_eq_true,if_false]
      cases first : compileOwned target bag bound owned with
      | none =>
        rw [first] at ownedResult
        simp [bag,first,BagTree.locallyValid,ownedResult]
      | some head =>
        rw [first] at ownedResult
        cases after : compileForest order target bag bound children forestBound with
        | none =>
          rw [after] at rest
          simp [bag,first,after,BagTree.locallyValid]
          exact fun _ _ => rest unique
        | some tail =>
          rw [after] at rest
          obtain ⟨ownedOk,ownedArcs,ownedNames,ownedIncidence⟩ := ownedResult
          obtain ⟨forestOk,childIncidence,childArcs,childNames⟩ := rest unique
          have assembledOwned := assemble_lists bound head.val order
          have assembledChildren := assemble_lists bound tail.parts order
          have joinIncidence := OpenPlan.join_incidence (assemble order bag bound head.val).val
            (assemble order bag bound tail.parts).val
            (assemble_incidence bound head.val order ownedIncidence)
            (assemble_incidence bound tail.parts order childIncidence)
          simp only [bag,first,after]
          refine ⟨⟨unique,ownedOk,forestOk⟩,joinIncidence,?_,?_⟩
          · simp only [joinBounded,OpenPlan.join,Vector.toList_append,BagTree.ownedEdges]
            rw [assembledOwned.1,assembledChildren.1,ownedArcs,childArcs]
          · intro name
            simp only [joinBounded,OpenPlan.join,Vector.toList_append]
            rw [assembledOwned.2,assembledChildren.2,ownedNames,List.nil_append]
            exact childNames name
    · have guard : (!distinct names.toVector) = true := by cases h : distinct bag <;> simp_all [bag]
      simp only [guard,if_true,BagTree.locallyValid]
      exact fun h => unique h.1

private theorem compileForest_exact (order : JoinOrder) (target : LifeIndependent.Edges n) (bag : Vector (Fin n) k)
    (interfaceWidth : k ≤ width) (forest : BagForest n target.size) (bound : forest.width ≤ width) :
    distinct bag = true →
    match compileForest order target bag interfaceWidth forest bound with
    | none => ¬ forest.locallyValid target
    | some plan => forest.locallyValid target ∧ ForestFacts target bag forest plan := by
  intro unique
  cases forest with
  | nil =>
    refine ⟨trivial,?_,rfl,fun _ => rfl⟩
    exact fun _ h => False.elim (List.not_mem_nil h)
  | cons first rest =>
    cases first with
    | node names owned children =>
      let child := BagTree.node names owned children
      let restBound : rest.width ≤ width := Nat.le_trans (Nat.le_max_right child.width rest.width) bound
      have childResult := compileTree_exact order target child
      have remaining := compileForest_exact order target bag interfaceWidth rest restBound unique
      rw [compileForest]
      cases hc : compileTree order target child with
      | none =>
        rw [hc] at childResult
        simp [child,hc,BagForest.locallyValid,childResult]
      | some head =>
        rw [hc] at childResult
        obtain ⟨childOk,incidence,arcNames,privateCount⟩ := childResult
        have existsAlignment := alignment_has names.toVector bag unique
        cases ready : alignment names.toVector bag with
        | none => simp [ready] at existsAlignment
        | some steps =>
          cases later : compileForest order target bag interfaceWidth rest restBound with
          | none =>
            rw [later] at remaining
            simp [child,hc,OpenPlan.align,BagTree.rootBag,ready,later,BagForest.locallyValid,remaining]
          | some tail =>
            rw [later] at remaining
            obtain ⟨tailOk,tailIncidence,tailArcs,tailNames⟩ := remaining
            simp only [child,hc,OpenPlan.align,BagTree.rootBag,ready,later]
            let aligned := steps.apply bag head.val.val
            have carried := alignment_incidence bag steps ready head.val.val incidence
            have carriedArcs := alignment_arcs bag steps head.val.val
            refine ⟨⟨childOk,tailOk⟩,?_,?_,?_⟩
            · intro p h
              rcases List.mem_cons.mp h with eq|inTail
              · subst p
                exact carried
              · exact tailIncidence p inTail
            · change aligned.val.edgeNames.toList ++ ownedLists tail.parts = _
              rw [show aligned.val.edgeNames.toList = _ from carriedArcs,arcNames,tailArcs,BagForest.ownedEdges]
            · intro name
              change (aligned.val.privateNames.toList ++ privateLists tail.parts).count name = _
              rw [List.count_append,tailNames,show aligned.val.privateNames.toList.count name = _ from
                alignment_retired_names names.toVector bag steps ready head.val.val name,privateCount]
              have rootUnique := (NamedSeparatorGlue.distinct_exact _).mp childOk.1
              have once := count_once_of_unique names.toVector rootUnique name
              have found := findName_parent bag name
              have absent : (findName bag name).isNone = !bag.toArray.contains name := by
                rw [← found]
                cases findName bag name <;> rfl
              change (children.sources name (names.contains name) +
                (if (findName bag name).isNone then names.toVector.toList.count name else 0)) +
                rest.sources name (bag.toArray.contains name) = _
              rw [once,absent]
              simp only [BagForest.sources,BagTree.sources]
              cases names.contains name <;> cases bag.toArray.contains name <;> simp <;> omega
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

/-- A tree decomposition with distinct names in each bag, endpoints at their owning bag,
    a nonempty connected occurrence set for every vertex, and one owner for each edge ID. -/
def BagTree.Valid (target : LifeIndependent.Edges n) (tree : BagTree n target.size) : Prop :=
  tree.locallyValid target ∧ (∀ name, tree.connected name ∧ tree.occurs name) ∧
    ∀ arc, tree.ownedEdges.count arc = 1

private theorem vertex_sources (target : LifeIndependent.Edges n) (tree : BagTree n target.size)
    (plan : TreePlan tree order) (valid : tree.locallyValid target) (facts : TreeFacts target tree plan) (name : Fin n) :
    (tree.rootBag.toVector ++ plan.val.val.privateNames).toList.count name = tree.sources name false := by
  cases tree with
  | node vertices owned children =>
    have localNames := (NamedSeparatorGlue.distinct_exact _).mp valid.1
    have rootCount := count_once_of_unique vertices.toVector localNames name
    have retired := facts.2.2 name
    change (vertices.toVector ++ plan.val.val.privateNames).toList.count name = _
    rw [Vector.toList_append,List.count_append,rootCount,retired]
    change (if vertices.contains name then 1 else 0) + children.sources name (vertices.contains name) = _
    cases h : vertices.contains name <;> simp only [BagTree.sources,h,Bool.not_false,Bool.and_true,
      Bool.true_eq,Bool.false_eq_true,↓reduceIte]

private theorem completeNumbering_exact (target : LifeIndependent.Edges n) (tree : BagTree n target.size)
    (plan : TreePlan tree order) (valid : tree.locallyValid target) (facts : TreeFacts target tree plan) :
    (completeNumbering target tree plan).isSome = true ↔
      (∀ name, tree.connected name ∧ tree.occurs name) ∧ ∀ arc, tree.ownedEdges.count arc = 1 := by
  let p := plan.val.val
  let vertexLabels := tree.rootBag.toVector ++ p.privateNames
  let arcLabels := p.edgeNames
  have vertices : (GraphEncoding.inferIndexMap vertexLabels).isSome = true ↔
      ∀ name, tree.connected name ∧ tree.occurs name := by
    rw [indexMap_count]
    exact forall_congr' fun name => by
      rw [show vertexLabels.toList.count name = _ from vertex_sources target tree plan valid facts name]
      exact tree.unique_source name
  have arcs : (GraphEncoding.inferIndexMap arcLabels).isSome = true ↔ ∀ arc, tree.ownedEdges.count arc = 1 := by
    rw [indexMap_count,show arcLabels.toList = _ from facts.2.1]
  have check (v : GraphEncoding.IndexMap (tree.rootBag.size+p.r) n) (a : GraphEncoding.IndexMap p.arcCount target.size)
      (hv : v.toTarget = vertexLabels) (ha : a.toTarget = arcLabels) (iv : v.Inverse) (ia : a.Inverse) :
      (verifyInput p.expression target v a).isSome = true :=
    verifyInput_of_labels p.expression target v a iv ia fun i => by
      rw [hv,ha]
      have label (pos : Fin tree.rootBag.size ⊕ Fin p.r) :
          vertexLabels.get (flatName pos) = Sum.elim tree.rootBag.toVector.get p.privateNames.get pos := by
        cases pos <;> simp [vertexLabels,flatName]
      dsimp only
      rw [label,label]
      exact facts.1 i
  have complete : (completeNumbering target tree plan).isSome = true ↔
      (GraphEncoding.inferIndexMap vertexLabels).isSome = true ∧
      (GraphEncoding.inferIndexMap arcLabels).isSome = true := by
    unfold completeNumbering
    dsimp only
    cases hv : GraphEncoding.inferIndexMap vertexLabels <;> cases ha : GraphEncoding.inferIndexMap arcLabels
    · simp [vertexLabels,arcLabels,p,hv,ha]
    · simp [vertexLabels,arcLabels,p,hv,ha]
    · simp [vertexLabels,arcLabels,p,hv,ha]
    · rename_i v a
      have verified := check v.val a.val v.property.1 a.property.1 v.property.2 a.property.2
      cases ready : verifyInput p.expression target v.val a.val with
      | none => simp [ready] at verified
      | some mapping => simp [vertexLabels,arcLabels,p,hv,ha,ready]
  rw [complete,vertices,arcs]

private theorem compileBagsUsing_exact (order : JoinOrder) (target : LifeIndependent.Edges n)
    (tree : BagTree n target.size) :
    ((compileBagsUsing order target tree).map Subtype.val).isSome = true ↔ tree.Valid target := by
  have facts := compileTree_exact order target tree
  unfold compileBagsUsing BagTree.Valid
  cases h : compileTree order target tree with
  | none =>
    rw [h] at facts
    constructor
    · intro fail; cases fail
    · intro good; exact False.elim (facts good.1)
  | some plan =>
    rw [h] at facts
    have done := completeNumbering_exact target tree plan facts.1 facts.2
    change ((completeNumbering target tree plan).map Subtype.val).isSome = true ↔ _
    cases ready : completeNumbering target tree plan <;> simp_all

theorem compileBags_exact (target : LifeIndependent.Edges n) (tree : BagTree n target.size) :
    (compileBags target tree).isSome = true ↔ tree.Valid target :=
  compileBagsUsing_exact .balanced target tree

theorem compileBagsLinear_exact (target : LifeIndependent.Edges n) (tree : BagTree n target.size) :
    (compileBagsLinear target tree).isSome = true ↔ tree.Valid target :=
  compileBagsUsing_exact .linear target tree

theorem compileBags_sameAcceptance (target : LifeIndependent.Edges n) (tree : BagTree n target.size) :
    (compileBags target tree).isSome = (compileBagsLinear target tree).isSome :=
  Bool.eq_iff_iff.mpr ((compileBags_exact target tree).trans (compileBagsLinear_exact target tree).symm)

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
