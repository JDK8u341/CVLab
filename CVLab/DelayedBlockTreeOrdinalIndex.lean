import CVLab.NamedTreeOrdinalIndex
import CVLab.DelayedBlockTreeConditions

namespace CVLab.DelayedBlocks.Dense.Named.TreeEncoding

open NamedTreeCounts (Counted OrdinalLabel)
open IndependentEncoding.Path (bitOf)

def Shape.level : (f : Shape) → Fin f.size → Nat
  | .empty,i => i.elim0
  | .branch below rest,i =>
    Fin.addCases (Fin.cases 1 fun j => below.level j + 1) rest.level i

theorem Shape.level_star (n : Nat) (i : Fin (Shape.star n).size) : (Shape.star n).level i = 1 := by
  induction n with
  | zero => exact i.elim0
  | succ n prior =>
    change (Shape.branch .empty (Shape.star n)).level i = 1
    cases i using Fin.addCases with
    | left k =>
      cases k using Fin.cases with
      | zero => simp [Shape.level,Fin.addCases_left]
      | succ j => exact j.elim0
    | right k => simpa only [Shape.level,Fin.addCases_right] using prior k

private theorem Shape.slots_model (allLife : Bool) (f : Shape) : (f.model allLife).slots = f.size := by
  induction f with
  | empty => rfl
  | branch a b ha hb =>
    simp only [Shape.model,NamedTreeCounts.Forest.slots,NamedTreeCounts.Tree.slots,Shape.size,ha,hb]

private theorem labels_length (allLife : Bool) (f : Shape) (s : Fin 2)
    (w : (f.model allLife).Witness s) (depth : Nat) :
    ((f.model allLife).labels s w depth).length = f.size := by
  induction f generalizing s depth with
  | empty => rfl
  | branch a b ha hb =>
    rcases w with ⟨⟨next,mark,one,child⟩,siblings⟩
    simp only [Shape.model,NamedTreeCounts.Forest.labels,NamedTreeCounts.Tree.labels,
      List.length_cons,List.length_append,Shape.size,ha,hb]
    omega

private theorem labels_get (allLife : Bool) (f : Shape) (s : Fin 2)
    (w : (f.model allLife).Witness s) (depth : Nat) (i : Fin f.size) :
    ((f.model allLife).labels s w depth)[i.val]? =
      some ⟨(unpack allLife f s w).values i,(unpack allLife f s w).marks i,depth + f.level i⟩ := by
  induction f generalizing s depth with
  | empty => exact i.elim0
  | branch a b ha hb =>
    rcases w with ⟨⟨next,mark,one,child⟩,siblings⟩
    let left := (a.model allLife).labels next child (depth+1)
    let right := (b.model allLife).labels s siblings depth
    let assignment := joinAssignment allLife a b s next mark
      (unpack allLife a next child) (unpack allLife b s siblings)
    change ((⟨next,mark.val,depth+1⟩ : OrdinalLabel 2) :: (left ++ right))[i.val]? =
      some ⟨assignment.values i,assignment.marks i,depth + (Shape.branch a b).level i⟩
    have len : left.length = a.size := labels_length allLife a next child (depth+1)
    cases i using Fin.addCases with
    | left k =>
      cases k using Fin.cases with
      | zero =>
        simp [assignment,joinAssignment,stitch,Shape.level,Fin.addCases_left]
      | succ j =>
        have step : ((left ++ right)[j.val]?) = left[j.val]? := by
          rw [List.getElem?_append_left]
          simp [len,j.isLt]
        change (left ++ right)[j.val]? = _
        rw [step,ha]
        simp [assignment,joinAssignment,stitch,Shape.level,Fin.addCases_left,Nat.add_assoc,Nat.add_comm 1]
    | right k =>
      have atRight : ((⟨next,mark.val,depth+1⟩ : OrdinalLabel 2) :: (left ++ right))[(k.natAdd (a.size+1)).val]? =
          right[k.val]? := by
        rw [← List.cons_append,List.getElem?_append_right]
        · congr 1
          simp only [List.length_cons,len,Fin.coe_natAdd]
          omega
        · simp [len]
      rw [atRight,hb]
      simp [assignment,joinAssignment,stitch,Shape.level,Fin.addCases_right]

/-- The conditioned leaf lookup indexes the preorder probe array directly. -/
abbrev IndexedConditionAccess (allLife : Bool) (f : Shape)
    (pins : Fin (f.size+1) → Fin 2 → Bool) (links : EdgeTests f) :=
  (f.tree allLife).OrdinalIndex (treeCondition allLife f pins links)

variable {allLife : Bool} {f : Shape} {pins : Fin (f.size+1) → Fin 2 → Bool} {links : EdgeTests f}

def prepareIndexedCondition (allLife : Bool) (f : Shape)
    (pins : Fin (f.size+1) → Fin 2 → Bool) (links : EdgeTests f) : IndexedConditionAccess allLife f pins links :=
  (f.tree allLife).prepareOrdinalIndex (treeCondition allLife f pins links)

def IndexedConditionAccess.catalog (index : IndexedConditionAccess allLife f pins links) :
    Counted {a : State allLife f // a.condition pins links} :=
  restrictedStatesUsing allLife f pins links index.chart

theorem prepareIndexedCondition_catalog (allLife : Bool) (f : Shape)
    (pins : Fin (f.size+1) → Fin 2 → Bool) (links : EdgeTests f) :
    (prepareIndexedCondition allLife f pins links).catalog = restrictedStates allLife f pins links := by
  unfold IndexedConditionAccess.catalog prepareIndexedCondition restrictedStates
  rw [NamedTreeCounts.Tree.prepareOrdinalIndex_chart]

private theorem slots_exact (allLife : Bool) (f : Shape) : (f.tree allLife).slots+1 = f.size+1 :=
  congrArg (·+1) (f.slots_model allLife)

def IndexedConditionAccess.nameCount (index : IndexedConditionAccess allLife f pins links) : Nat :=
  index.probes.toArray.size

theorem IndexedConditionAccess.nameCount_exact (index : IndexedConditionAccess allLife f pins links) :
    index.nameCount = f.size+1 :=
  index.probes.size_toArray.trans (slots_exact allLife f)

def IndexedConditionAccess.read (index : IndexedConditionAccess allLife f pins links)
    (key : Fin index.catalog.count) (i : Fin (f.size+1)) : OrdinalLabel 2 :=
  NamedTreeCounts.Tree.OrdinalIndex.read index key (Fin.cast (slots_exact allLife f).symm i)

theorem IndexedConditionAccess.read_exact (index : IndexedConditionAccess allLife f pins links)
    (key : Fin index.catalog.count) (i : Fin (f.size+1)) :
    index.read key i =
      let w := (index.catalog.code.unrank key).val
      Fin.cases ⟨w.1,0,0⟩ (fun j => ⟨w.2.values j,w.2.marks j,f.level j⟩) i := by
  unfold IndexedConditionAccess.read
  have exactRead := NamedTreeCounts.Tree.OrdinalIndex.read?_exact index key
    (Fin.cast (slots_exact allLife f).symm i)
  apply Option.some.inj
  rw [exactRead]
  let w := ((f.tree allLife).restrictedCatalogUsing (treeCondition allLife f pins links) index.chart).code.unrank key
  change ((f.tree allLife).rootedLabels w.val.1 w.val.2)[i.val]? =
    some (Fin.cases ⟨w.val.1,0,0⟩
      (fun j => ⟨(unpack allLife f w.val.1 w.val.2.2).values j,
        (unpack allLife f w.val.1 w.val.2.2).marks j,f.level j⟩) i)
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change ((f.model allLife).labels w.val.1 w.val.2.2 0)[j.val]? =
      some (Fin.cases _ _ j.succ)
    simpa only [Fin.cases_succ,Nat.zero_add] using labels_get allLife f w.val.1 w.val.2.2 0 j

def IndexedConditionAccess.bits (index : IndexedConditionAccess allLife f pins links)
    (key : Fin index.catalog.count) (i : Fin (f.size+1)) : Bool :=
  bitOf (index.read key i).state

theorem IndexedConditionAccess.bits_exact (index : IndexedConditionAccess allLife f pins links)
    (key : Fin index.catalog.count) :
    index.bits key = (index.catalog.code.unrank key).val.bits := by
  funext i
  rw [IndexedConditionAccess.bits,index.read_exact]
  cases i using Fin.cases <;> simp [State.bits]

theorem IndexedConditionAccess.mark_exact (index : IndexedConditionAccess allLife f pins links)
    (key : Fin index.catalog.count) (i : Fin f.size) :
    (index.read key i.succ).mark = (index.catalog.code.unrank key).val.2.marks i := by
  rw [index.read_exact]
  simp

theorem IndexedConditionAccess.depth_exact (index : IndexedConditionAccess allLife f pins links)
    (key : Fin index.catalog.count) (i : Fin f.size) :
    (index.read key i.succ).depth = f.level i := by
  rw [index.read_exact]
  simp

end CVLab.DelayedBlocks.Dense.Named.TreeEncoding
