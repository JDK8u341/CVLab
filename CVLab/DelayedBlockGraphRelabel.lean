import CVLab.DelayedBlockGraphPrograms
import CVLab.NamedTreeRestrictions

namespace CVLab.DelayedBlocks.Dense.Named.GraphEncoding

open NamedTreeCounts (Code Counted)

variable {A : LifeIndependent.Edges n} {B : LifeIndependent.Edges n'}

/-- Edge positions are independently bijected, including repeated endpoints. -/
structure Relabeling (A : LifeIndependent.Edges n) (B : LifeIndependent.Edges n') where
  vertex : Code (Fin n) n'
  edge : Code (Fin A.size) B.size
  endpoints : ∀ i : Fin A.size,
    B[(edge.rank i).val] = (vertex.rank A[i.val].1,vertex.rank A[i.val].2)

def Relabeling.forward (mapping : Relabeling A B) (a : State full A) : State full B where
  states := fun i => a.states (mapping.vertex.unrank i)
  marks := fun j => a.marks (mapping.edge.unrank j)
  allowed := fun j => by
    let i := mapping.edge.unrank j
    have mapped : B[j.val] = (mapping.vertex.rank A[i.val].1,mapping.vertex.rank A[i.val].2) := by
      simpa only [i,Code.right_inv] using mapping.endpoints i
    rw [mapped,Code.left_inv,Code.left_inv]
    exact a.allowed i

def Relabeling.backward (mapping : Relabeling A B) (b : State full B) : State full A where
  states := fun i => b.states (mapping.vertex.rank i)
  marks := fun j => b.marks (mapping.edge.rank j)
  allowed := fun j => by
    have ok := b.allowed (mapping.edge.rank j)
    rw [mapping.endpoints] at ok
    exact ok

theorem Relabeling.backward_forward (mapping : Relabeling A B) (a : State full A) :
    mapping.backward (mapping.forward a) = a := by
  apply State.extensional
  · funext i
    simp [Relabeling.forward,Relabeling.backward,Code.left_inv]
  · funext i
    simp [Relabeling.forward,Relabeling.backward,Code.left_inv]

theorem Relabeling.forward_backward (mapping : Relabeling A B) (a : State full B) :
    mapping.forward (mapping.backward a) = a := by
  apply State.extensional
  · funext i
    simp [Relabeling.forward,Relabeling.backward,Code.right_inv]
  · funext i
    simp [Relabeling.forward,Relabeling.backward,Code.right_inv]

def Relabeling.catalog (mapping : Relabeling A B) (source : Counted (State full A)) :
    Counted (State full B) :=
  source.transport mapping.forward mapping.backward mapping.backward_forward mapping.forward_backward

/-- Candidate index tables carry bounds in their types. Inverse and incidence laws are checked. -/
structure IndexMap (source target : Nat) where
  toTarget : Vector (Fin target) source
  toSource : Vector (Fin source) target

def IndexMap.Inverse (map : IndexMap n m) : Prop :=
  (∀ i, map.toSource.get (map.toTarget.get i) = i) ∧
  (∀ j, map.toTarget.get (map.toSource.get j) = j)

private def allFin (test : Fin m → Bool) : Bool := (List.finRange m).all test

private theorem allFin_exact (test : Fin m → Bool) : allFin test = true ↔ ∀ j, test j = true := by
  simp [allFin,List.all_eq_true,List.finRange,List.mem_ofFn]

private def IndexMap.check (map : IndexMap n m) : Bool :=
  allFin (fun i => map.toSource.get (map.toTarget.get i) == i) &&
    allFin (fun j => map.toTarget.get (map.toSource.get j) == j)

private theorem IndexMap.check_exact (map : IndexMap n m) :
    map.check = true ↔ map.Inverse := by
  simp only [IndexMap.check,IndexMap.Inverse,Bool.and_eq_true_iff,allFin_exact,beq_iff_eq]

private def IndexMap.code (map : IndexMap n m) (okay : map.Inverse) : Code (Fin n) m :=
  ⟨map.toTarget.get,map.toSource.get,okay.1,okay.2⟩

private def invertEntries (forward : Vector (Fin m) n) (seed : Vector (Option (Fin n)) m)
    (indices : List (Fin n)) : Vector (Option (Fin n)) m :=
  indices.foldl (fun slots i => slots.set (forward.get i).val (some i) (forward.get i).isLt) seed

private theorem survives (forward : Vector (Fin m) n) (unique : ∀ i j, forward.get i = forward.get j → i = j)
    (indices : List (Fin n)) (seed : Vector (Option (Fin n)) m) (i : Fin n)
    (present : seed.get (forward.get i) = some i) :
    (invertEntries forward seed indices).get (forward.get i) = some i := by
  induction indices generalizing seed with
  | nil => exact present
  | cons j rest prior =>
    unfold invertEntries
    rw [List.foldl_cons]
    apply prior
    change (seed.set (forward.get j).val (some j) (forward.get j).isLt)[(forward.get i).val] = _
    rw [Vector.getElem_set]
    split
    · rename_i h
      rw [unique j i (Fin.ext h)]
    · exact present

private theorem recorded (forward : Vector (Fin m) n) (unique : ∀ i j, forward.get i = forward.get j → i = j)
    (indices : List (Fin n)) (seed : Vector (Option (Fin n)) m) (i : Fin n)
    (listed : i ∈ indices) :
    (invertEntries forward seed indices).get (forward.get i) = some i := by
  induction indices generalizing seed with
  | nil => simp at listed
  | cons j rest prior =>
    unfold invertEntries
    rw [List.foldl_cons]
    rcases List.mem_cons.mp listed with same|later
    · subst j
      exact survives forward unique rest _ i (Vector.getElem_set_self (forward.get i).isLt)
    · exact prior _ later

private def inverseSlots (forward : Vector (Fin m) n) : Vector (Option (Fin n)) m :=
  invertEntries forward (Vector.replicate m none) (List.finRange n)

private theorem found (forward : Vector (Fin m) n) (unique : ∀ i j, forward.get i = forward.get j → i = j)
    (i : Fin n) : (inverseSlots forward).get (forward.get i) = some i :=
  recorded forward unique _ _ i (by simp [List.finRange,List.mem_ofFn])

def inferIndexMap (forward : Vector (Fin m) n) :
    Option {mapping : IndexMap n m // mapping.toTarget = forward ∧ mapping.Inverse} :=
  let inverse := inverseSlots forward
  if complete : allFin (fun i => (inverse.get i).isSome) then
    let pull := Vector.ofFn fun i => (inverse.get i).get ((allFin_exact _).mp complete i)
    let proposal : IndexMap n m := ⟨forward,pull⟩
    if valid : proposal.check then some ⟨proposal,rfl,(IndexMap.check_exact _).mp valid⟩
    else none
  else none

theorem inferIndexMap_has (forward : Vector (Fin m) n) :
    (inferIndexMap forward).isSome = true ↔
      (∀ i j, forward.get i = forward.get j → i = j) ∧ ∀ j, ∃ i, forward.get i = j := by
  constructor
  · intro status
    cases h : inferIndexMap forward with
    | none => rw [h] at status; cases status
    | some success =>
      obtain ⟨mapping,same,valid⟩ := success
      rw [← same]
      exact ⟨fun i j eq => by
        have checked := congrArg mapping.toSource.get eq
        simpa only [valid.1] using checked,fun j => ⟨mapping.toSource.get j,valid.2 j⟩⟩
  · rintro ⟨unique,covers⟩
    have complete : allFin (fun i => ((inverseSlots forward).get i).isSome) = true := by
      apply (allFin_exact _).mpr
      intro j
      obtain ⟨i,rfl⟩ := covers j
      rw [found forward unique]
      rfl
    unfold inferIndexMap
    dsimp only
    rw [dif_pos complete]
    have lookup (i : Fin n) :
        (Vector.ofFn fun j => ((inverseSlots forward).get j).get ((allFin_exact _).mp complete j)).get
          (forward.get i) = i := by
      have eq : ((inverseSlots forward).get (forward.get i)) = some i := found forward unique i
      have read := Vector.getElem_ofFn (f := fun j => ((inverseSlots forward).get j).get ((allFin_exact _).mp complete j))
        (forward.get i).isLt
      change (Vector.ofFn _).get (forward.get i) = _ at read
      exact read.trans (Option.some.inj ((Option.some_get ((allFin_exact _).mp complete (forward.get i))).trans eq))
    have inverse : (⟨forward,Vector.ofFn fun i => ((inverseSlots forward).get i).get
      ((allFin_exact _).mp complete i)⟩ : IndexMap n m).Inverse := by
      constructor
      · exact lookup
      · intro j
        obtain ⟨i,rfl⟩ := covers j
        exact congrArg forward.get (lookup i)
    rw [dif_pos ((IndexMap.check_exact _).mpr inverse)]
    rfl

def PreservesEndpoints (A : LifeIndependent.Edges n) (B : LifeIndependent.Edges n')
    (vertex : IndexMap n n') (edge : IndexMap A.size B.size) : Prop :=
  ∀ i : Fin A.size, B[(edge.toTarget.get i).val] =
    (vertex.toTarget.get A[i.val].1,vertex.toTarget.get A[i.val].2)

private def checkEndpoints (A : LifeIndependent.Edges n) (B : LifeIndependent.Edges n')
    (vertex : IndexMap n n') (edge : IndexMap A.size B.size) : Bool :=
  allFin (fun i => B[(edge.toTarget.get i).val] ==
    (vertex.toTarget.get A[i.val].1,vertex.toTarget.get A[i.val].2))

private theorem checkEndpoints_exact (A : LifeIndependent.Edges n) (B : LifeIndependent.Edges n')
    (vertex : IndexMap n n') (edge : IndexMap A.size B.size) :
    checkEndpoints A B vertex edge = true ↔ PreservesEndpoints A B vertex edge := by
  simp [checkEndpoints,PreservesEndpoints,allFin_exact,beq_iff_eq]

def verifyRelabeling (A : LifeIndependent.Edges n) (B : LifeIndependent.Edges n')
    (vertex : IndexMap n n') (edge : IndexMap A.size B.size) : Option (Relabeling A B) :=
  if okay : vertex.check && edge.check && checkEndpoints A B vertex edge then
    have both := Bool.and_eq_true_iff.mp okay
    have maps := Bool.and_eq_true_iff.mp both.1
    some ⟨vertex.code (vertex.check_exact.mp maps.1),edge.code (edge.check_exact.mp maps.2),
      (checkEndpoints_exact A B vertex edge).mp both.2⟩
  else none

theorem verifyRelabeling_has (A : LifeIndependent.Edges n) (B : LifeIndependent.Edges n')
    (vertex : IndexMap n n') (edge : IndexMap A.size B.size) :
    (verifyRelabeling A B vertex edge).isSome = true ↔
      vertex.Inverse ∧ edge.Inverse ∧ PreservesEndpoints A B vertex edge := by
  have exactChecks : (vertex.check && edge.check && checkEndpoints A B vertex edge) = true ↔
      vertex.Inverse ∧ edge.Inverse ∧ PreservesEndpoints A B vertex edge := by
    simp only [Bool.and_eq_true_iff,IndexMap.check_exact,checkEndpoints_exact,and_assoc]
  unfold verifyRelabeling
  split
  · rename_i h
    exact ⟨fun _ => exactChecks.mp h,fun _ => rfl⟩
  · rename_i h
    exact ⟨(fun invalid => by cases invalid),fun hold => False.elim (h (exactChecks.mpr hold))⟩

theorem verifyRelabeling_maps (A : LifeIndependent.Edges n) (B : LifeIndependent.Edges n')
    (vertex : IndexMap n n') (edge : IndexMap A.size B.size) (checked : Relabeling A B)
    (ok : verifyRelabeling A B vertex edge = some checked) :
    checked.vertex.rank = vertex.toTarget.get ∧ checked.vertex.unrank = vertex.toSource.get ∧
      checked.edge.rank = edge.toTarget.get ∧ checked.edge.unrank = edge.toSource.get := by
  unfold verifyRelabeling at ok
  split at ok
  · cases ok
    exact ⟨rfl,rfl,rfl,rfl⟩
  · contradiction

end CVLab.DelayedBlocks.Dense.Named.GraphEncoding
