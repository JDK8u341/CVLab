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
