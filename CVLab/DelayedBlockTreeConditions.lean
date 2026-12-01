import CVLab.NamedTreeRestrictions
import CVLab.DelayedBlockTreeShapes

namespace CVLab.DelayedBlocks.Dense.Named.TreeEncoding

open NamedTreeCounts

abbrev VertexTests (f : Shape) := Fin f.size → Fin 2 → Bool
abbrev EdgeTests (f : Shape) := Fin f.size → Fin 2 → Fin 2 → Nat → Bool

def forestCondition (allLife : Bool) : (f : Shape) →
    VertexTests f → EdgeTests f → (f.model allLife).Restriction
  | .empty,_,_ => ()
  | .branch below rest,pins,links =>
    ⟨fun s t a => links (rootIndex below rest) s t a.val,
      ⟨fun s _ => pins (rootIndex below rest) s,
        forestCondition allLife below (fun i => pins (lowerIndex below rest i)) (fun i => links (lowerIndex below rest i))⟩,
      forestCondition allLife rest (fun i => pins (restIndex below rest i)) (fun i => links (restIndex below rest i))⟩

private def forestFrom (allLife : Bool) (pins : Nat → Fin 2 → Bool)
    (links : Nat → Fin 2 → Fin 2 → Nat → Bool) :
    (f : Shape) → Nat → (f.model allLife).Restriction × Nat
  | .empty,start => ((),start)
  | .branch below rest,start =>
    let child := forestFrom allLife pins links below (start+1)
    let siblings := forestFrom allLife pins links rest child.2
    (⟨fun s t index => links start s t index.val,⟨fun s _ => pins start s,child.1⟩,siblings.1⟩,siblings.2)

private theorem forestFrom_end (allLife : Bool) (pins links) (f : Shape) (start : Nat) :
    (forestFrom allLife pins links f start).2 = start+f.size := by
  induction f generalizing start with
  | empty => rfl
  | branch below rest hb hr =>
    simp only [forestFrom,hr,hb,Shape.size]
    omega

private theorem forestFrom_exact (allLife : Bool) (pins links) (f : Shape) (start : Nat) :
    (forestFrom allLife pins links f start).1 =
      forestCondition allLife f (fun i => pins (start+i.val)) (fun i => links (start+i.val)) := by
  induction f generalizing start with
  | empty => rfl
  | branch below rest hb hr =>
    simp only [forestFrom,forestCondition,hb,hr,forestFrom_end]
    have leftOffset (i : Fin below.size) : start+1+i.val = start+(lowerIndex below rest i).val := by
      change start+1+i.val = start+(i.val+1)
      omega
    have rightOffset (i : Fin rest.size) :
        start+1+below.size+i.val = start+(restIndex below rest i).val := by
      change start+1+below.size+i.val = start+(below.size+1+i.val)
      omega
    simp only [leftOffset,rightOffset]
    rfl

private def forestByIndex (allLife : Bool) (f : Shape) (pins : VertexTests f) (links : EdgeTests f) :
    (f.model allLife).Restriction :=
  let size := f.size
  (forestFrom allLife (fun i s => if h : i < size then pins ⟨i,h⟩ s else false)
    (fun i s t m => if h : i < size then links ⟨i,h⟩ s t m else false) f 0).1

@[csimp] theorem forestCondition_compilation : forestCondition = forestByIndex := by
  funext allLife f pins links
  unfold forestByIndex
  rw [forestFrom_exact]
  congr 1 <;> funext i <;> simp [i.isLt]

def treeCondition (allLife : Bool) (f : Shape) (vertices : Fin (f.size+1) → Fin 2 → Bool)
    (links : EdgeTests f) : (f.tree allLife).Restriction :=
  ⟨fun s _ => vertices 0 s,forestCondition allLife f (fun j => vertices j.succ) links⟩

private theorem all_branch (below rest : Shape) (p : Fin (Shape.branch below rest).size → Prop) :
    (∀ i, p i) ↔ p (rootIndex below rest) ∧
      (∀ j, p (lowerIndex below rest j)) ∧ (∀ j, p (restIndex below rest j)) := by
  constructor
  · intro ok
    exact ⟨ok _,fun j => ok _,fun j => ok _⟩
  · rintro ⟨head,child,siblings⟩ i
    cases i using Fin.addCases
    case left k =>
      cases k using Fin.cases with
      | zero => exact head
      | succ k => exact child k
    case right k => exact siblings k

private theorem repeat_parent (b r : Shape) (s : Fin 2)
    (read : Fin (Shape.branch b r).size → Fin 2) :
    parentRead (.branch b r) s read (rootIndex b r) = s := by
  simp [parentRead,Shape.parent,rootIndex,Fin.addCases_left]

private theorem child_parent (b r : Shape) (s : Fin 2)
    (read : Fin (Shape.branch b r).size → Fin 2) (j : Fin b.size) :
    parentRead (.branch b r) s read (lowerIndex b r j) =
      parentRead b (read (rootIndex b r)) (fun k => read (lowerIndex b r k)) j := by
  simp only [parentRead,Shape.parent,lowerIndex,Fin.addCases_left,Fin.cases_succ,Option.elim_some]
  cases b.parent j <;> rfl

private theorem rest_parent (b r : Shape) (s : Fin 2)
    (read : Fin (Shape.branch b r).size → Fin 2) (j : Fin r.size) :
    parentRead (.branch b r) s read (restIndex b r j) =
      parentRead r s (fun k => read (restIndex b r k)) j := by
  simp only [parentRead,Shape.parent,restIndex,Fin.addCases_right]
  cases r.parent j <;> rfl

theorem forestCondition_exact (allLife : Bool) (f : Shape) (pins : VertexTests f) (links : EdgeTests f)
    (state : Fin 2) (w : (f.model allLife).Witness state) :
    (f.model allLife).accepts (forestCondition allLife f pins links) state w = true ↔
      let read := unpack allLife f state w
      (∀ i, pins i (read.values i) = true) ∧
      (∀ i, links i (parentRead f state read.values i) (read.values i) (read.marks i) = true) := by
  induction f generalizing state with
  | empty =>
    simp [Shape.model,Forest.accepts]
    exact ⟨fun i => i.elim0,fun i => i.elim0⟩
  | branch below rest hb hr =>
    rcases w with ⟨⟨next,mark,one,child⟩,siblings⟩
    let left := unpack allLife below next child
    let right := unpack allLife rest state siblings
    let combined := joinAssignment allLife below rest state next mark left right
    change
      ((((links (rootIndex below rest) state next mark.val) &&
        (pins (rootIndex below rest) next &&
          (below.model allLife).accepts
            (forestCondition allLife below (fun i => pins (lowerIndex below rest i))
              (fun i => links (lowerIndex below rest i))) next child)) &&
        (rest.model allLife).accepts
          (forestCondition allLife rest (fun i => pins (restIndex below rest i))
            (fun i => links (restIndex below rest i))) state siblings) = true) ↔
      (∀ i, pins i (combined.values i) = true) ∧
      (∀ i, links i (parentRead (.branch below rest) state combined.values i)
        (combined.values i) (combined.marks i) = true)
    simp only [Bool.and_eq_true_iff,hb,hr,all_branch below rest,repeat_parent,child_parent,rest_parent]
    simp [combined,joinAssignment,left,right]
    constructor
    · rintro ⟨⟨rootEdge,rootVertex,childVertices,childEdges⟩,siblingVertices,siblingEdges⟩
      exact ⟨⟨rootVertex,childVertices,siblingVertices⟩,rootEdge,childEdges,siblingEdges⟩
    · rintro ⟨⟨rootVertex,childVertices,siblingVertices⟩,rootEdge,childEdges,siblingEdges⟩
      exact ⟨⟨rootEdge,rootVertex,childVertices,childEdges⟩,siblingVertices,siblingEdges⟩


def State.condition (a : State allLife f) (pins : Fin (f.size+1) → Fin 2 → Bool)
    (links : EdgeTests f) : Prop :=
  pins 0 a.1 = true ∧
  (∀ j, pins j.succ (a.2.values j) = true) ∧
  ∀ j, links j (parentRead f a.1 a.2.values j) (a.2.values j) (a.2.marks j) = true

private theorem treeCondition_exact (allLife : Bool) (f : Shape)
    (pins : Fin (f.size+1) → Fin 2 → Bool) (links : EdgeTests f)
    (w : (s : Fin 2) × (f.tree allLife).Witness s) :
    (f.tree allLife).accepts (treeCondition allLife f pins links) w.1 w.2 = true ↔
      State.condition (⟨w.1,unpack allLife f w.1 w.2.2⟩ : State allLife f) pins links := by
  change (pins 0 w.1 &&
    (f.model allLife).accepts (forestCondition allLife f (fun j => pins j.succ) links) w.1 w.2.2) = true ↔ _
  rw [Bool.and_eq_true_iff,forestCondition_exact]
  rfl

def restrictedStatesUsing (allLife : Bool) (f : Shape) (pins : Fin (f.size+1) → Fin 2 → Bool)
    (links : EdgeTests f) (chart : NamedTreeCounts.Chart ((f.tree allLife).Allowed (treeCondition allLife f pins links))) :
    Counted {a : State allLife f // a.condition pins links} :=
  let code := (f.tree allLife).restrictedCatalogUsing (treeCondition allLife f pins links) chart
  code.transport
    (fun w => ⟨⟨w.val.1,unpack allLife f w.val.1 w.val.2.2⟩,
      (treeCondition_exact allLife f pins links w.val).mp w.property⟩)
    (fun a =>
      let witness : (s : Fin 2) × (f.tree allLife).Witness s := ⟨a.val.1,0,pack allLife f a.val.1 a.val.2⟩
      ⟨witness,(treeCondition_exact allLife f pins links witness).mpr (by
        dsimp only [witness]
        rw [unpack_pack]
        exact a.property)⟩)
    (fun w => by
      apply Subtype.ext
      rcases w with ⟨⟨s,one,sub⟩,ok⟩
      have unique : one = 0 := Fin.ext (by have inside : one.val < 1 := one.isLt; change one.val = 0; omega)
      subst one
      simp [pack_unpack])
    (fun a => by apply Subtype.ext; simp [unpack_pack])

def restrictedStates (allLife : Bool) (f : Shape) (pins : Fin (f.size+1) → Fin 2 → Bool)
    (links : EdgeTests f) : Counted {a : State allLife f // a.condition pins links} :=
  restrictedStatesUsing allLife f pins links ((f.tree allLife).prepareRestricted (treeCondition allLife f pins links))

theorem restrictedStates_count (allLife : Bool) (f : Shape) (pins : Fin (f.size+1) → Fin 2 → Bool)
    (links : EdgeTests f) :
    (restrictedStates allLife f pins links).count =
      ((f.tree allLife).restrict (treeCondition allLife f pins links)).card :=
  (f.tree allLife).restrictedCatalog_count _

end CVLab.DelayedBlocks.Dense.Named.TreeEncoding
