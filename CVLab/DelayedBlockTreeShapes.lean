import CVLab.NamedTreeCounts
import CVLab.DelayedBlockIndependentPath

namespace CVLab.DelayedBlocks.Dense.Named.TreeEncoding

open NamedTreeCounts (Code)
open IndependentEncoding.Path (bitOf symbolOf bit_symbol symbol_bit)

/-- A shape describes the ordered children of one implicit root. -/
inductive Shape where
  | empty
  | branch (below rest : Shape)

def Shape.size : Shape → Nat
  | .empty => 0
  | .branch below rest => (below.size+1)+rest.size

def rootIndex (below rest : Shape) : Fin ((below.size+1)+rest.size) :=
  Fin.castAdd rest.size 0

def lowerIndex (below rest : Shape) (j : Fin below.size) : Fin ((below.size+1)+rest.size) :=
  j.succ.castAdd rest.size

def restIndex (below rest : Shape) (j : Fin rest.size) : Fin ((below.size+1)+rest.size) :=
  j.natAdd (below.size+1)

def Shape.parent : (f : Shape) → Fin f.size → Option (Fin f.size)
  | .empty, i => i.elim0
  | .branch below rest, i =>
    Fin.addCases
      (Fin.cases none fun j =>
        some (((below.parent j).elim (0 : Fin (below.size+1)) Fin.succ).castAdd rest.size))
      (fun j => (rest.parent j).map (Fin.natAdd (below.size+1))) i

def Shape.edgeSource (f : Shape) (i : Fin f.size) : Fin (f.size+1) :=
  (f.parent i).elim 0 Fin.succ

def Shape.edges (f : Shape) : Array (Fin (f.size+1) × Fin (f.size+1)) :=
  Array.ofFn fun j : Fin f.size => (f.edgeSource j,j.succ)

theorem Shape.edges_size (f : Shape) : f.edges.size = f.size := Array.size_ofFn

theorem Shape.edge_read (f : Shape) (j : Fin f.size) :
    f.edges[j.val]'(f.edges_size.symm ▸ j.isLt) = (f.edgeSource j,j.succ) :=
  Array.getElem_ofFn _

def weight (allLife : Bool) (a b : Fin 2) : Nat :=
  if bitOf a && bitOf b then 0
  else if allLife && !bitOf a && !bitOf b then 2 else 1

theorem weight_positive (allLife : Bool) (a b : Fin 2) :
    0 < weight allLife a b ↔ (bitOf a && bitOf b) = false := by
  unfold weight
  cases bitOf a <;> cases bitOf b <;> cases allLife <;> decide

theorem weight_le (allLife : Bool) (a b : Fin 2) : weight allLife a b ≤ 2 := by
  unfold weight
  cases bitOf a <;> cases bitOf b <;> cases allLife <;> decide

def Shape.model (allLife : Bool) : Shape → NamedTreeCounts.Forest 2
  | .empty => .empty
  | .branch below rest => .add (weight allLife) (.node (fun _ => 1) (below.model allLife)) (rest.model allLife)

def Shape.tree (allLife : Bool) (f : Shape) : NamedTreeCounts.Tree 2 :=
  .node (fun _ => 1) (f.model allLife)

def parentRead (f : Shape) (boundary : Fin 2) (values : Fin f.size → Fin 2)
    (i : Fin f.size) : Fin 2 :=
  (f.parent i).elim boundary values

structure Assignment (allLife : Bool) (f : Shape) (boundary : Fin 2) where
  values : Fin f.size → Fin 2
  marks : Fin f.size → Nat
  fits : ∀ i, marks i < weight allLife (parentRead f boundary values i) (values i)

private def stitch (below rest : Shape) (head : α) (lower : Fin below.size → α)
    (other : Fin rest.size → α) : Fin (Shape.branch below rest).size → α :=
  Fin.addCases (Fin.cases head lower) other

@[simp] private theorem stitch_root (below rest : Shape) (head : α) (lower : Fin below.size → α)
    (other : Fin rest.size → α) :
    stitch below rest head lower other (rootIndex below rest) = head := by
  simp [stitch,rootIndex,Fin.addCases_left]

@[simp] private theorem stitch_lower (below rest : Shape) (head : α) (lower : Fin below.size → α)
    (other : Fin rest.size → α) (j : Fin below.size) :
    stitch below rest head lower other (lowerIndex below rest j) = lower j := by
  simp [stitch,lowerIndex,Fin.addCases_left]

@[simp] private theorem stitch_rest (below rest : Shape) (head : α) (lower : Fin below.size → α)
    (other : Fin rest.size → α) (j : Fin rest.size) :
    stitch below rest head lower other (restIndex below rest j) = other j := by
  simp [stitch,restIndex,Fin.addCases_right]

private def branch_cases (below rest : Shape) {motive : Fin (Shape.branch below rest).size → Sort u}
    (head : motive (rootIndex below rest))
    (lower : ∀ j, motive (lowerIndex below rest j))
    (other : ∀ j, motive (restIndex below rest j))
    (i : Fin (Shape.branch below rest).size) : motive i :=
  Fin.addCases (Fin.cases head lower) other i

@[simp] private theorem parent_root (below rest : Shape) (boundary : Fin 2)
    (values : Fin (Shape.branch below rest).size → Fin 2) :
    parentRead (.branch below rest) boundary values (rootIndex below rest) = boundary := by
  simp [parentRead,Shape.parent,rootIndex,Fin.addCases_left]

@[simp] private theorem parent_lower (below rest : Shape) (boundary : Fin 2)
    (values : Fin (Shape.branch below rest).size → Fin 2) (j : Fin below.size) :
    parentRead (.branch below rest) boundary values (lowerIndex below rest j) =
      parentRead below (values (rootIndex below rest)) (fun k => values (lowerIndex below rest k)) j := by
  simp only [parentRead,Shape.parent,lowerIndex,Fin.addCases_left,Fin.cases_succ,Option.elim_some]
  cases below.parent j <;> rfl

@[simp] private theorem parent_rest (below rest : Shape) (boundary : Fin 2)
    (values : Fin (Shape.branch below rest).size → Fin 2) (j : Fin rest.size) :
    parentRead (.branch below rest) boundary values (restIndex below rest j) =
      parentRead rest boundary (fun k => values (restIndex below rest k)) j := by
  simp only [parentRead,Shape.parent,restIndex,Fin.addCases_right]
  cases rest.parent j <;> rfl

/-- The branch call and its siblings refer to the same exposed state. -/
def joinAssignment (allLife : Bool) (below rest : Shape) (boundary next : Fin 2)
    (mark : Fin (weight allLife boundary next)) (child : Assignment allLife below next)
    (siblings : Assignment allLife rest boundary) : Assignment allLife (.branch below rest) boundary where
  values := stitch below rest next child.values siblings.values
  marks := stitch below rest mark.val child.marks siblings.marks
  fits := by
    intro j
    induction j using branch_cases below rest
    · simpa only [stitch_root,parent_root] using mark.isLt
    · rename_i i
      simpa only [stitch_lower,parent_lower,stitch_root] using child.fits i
    · rename_i i
      simpa only [stitch_rest,parent_rest] using siblings.fits i

def Assignment.lower (a : Assignment allLife (.branch below rest) boundary) :
    Assignment allLife below (a.values (rootIndex below rest)) :=
  ⟨fun j => a.values (lowerIndex below rest j), fun j => a.marks (lowerIndex below rest j),
   fun j => by simpa only [parent_lower] using a.fits (lowerIndex below rest j)⟩

def Assignment.other (a : Assignment allLife (.branch below rest) boundary) :
    Assignment allLife rest boundary :=
  ⟨fun j => a.values (restIndex below rest j), fun j => a.marks (restIndex below rest j),
   fun j => by simpa only [parent_rest] using a.fits (restIndex below rest j)⟩

def Assignment.headMark (a : Assignment allLife (.branch below rest) boundary) :
    Fin (weight allLife boundary (a.values (rootIndex below rest))) :=
  ⟨a.marks (rootIndex below rest),by simpa only [parent_root] using a.fits (rootIndex below rest)⟩

private theorem assignment_ext (a b : Assignment allLife f boundary)
    (hv : a.values = b.values) (hm : a.marks = b.marks) : a = b := by
  cases a
  cases b
  cases hv
  cases hm
  rfl

def unpack (allLife : Bool) : (f : Shape) → (boundary : Fin 2) →
    (f.model allLife).Witness boundary → Assignment allLife f boundary
  | .empty, _, _ => ⟨Fin.elim0,Fin.elim0,fun i => i.elim0⟩
  | .branch below rest, boundary, ⟨⟨next,mark,_,low⟩,other⟩ =>
    joinAssignment allLife below rest boundary next mark (unpack allLife below next low)
      (unpack allLife rest boundary other)

def pack (allLife : Bool) : (f : Shape) → (boundary : Fin 2) →
    Assignment allLife f boundary → (f.model allLife).Witness boundary
  | .empty, _, _ => ()
  | .branch below rest, boundary, a =>
    let head := a.values (rootIndex below rest)
    (⟨head,a.headMark,0,pack allLife below head a.lower⟩,pack allLife rest boundary a.other)

theorem unpack_pack (allLife : Bool) (f : Shape) (boundary : Fin 2)
    (a : Assignment allLife f boundary) : unpack allLife f boundary (pack allLife f boundary a) = a := by
  induction f generalizing boundary with
  | empty => apply assignment_ext <;> exact funext (fun i => i.elim0)
  | branch below rest hl hr =>
    simp only [pack,unpack]
    rw [hl,hr]
    apply assignment_ext <;> funext j <;>
      induction j using branch_cases below rest <;>
      simp [joinAssignment,Assignment.headMark,Assignment.lower,Assignment.other]


theorem pack_unpack (allLife : Bool) (f : Shape) (boundary : Fin 2)
    (w : (f.model allLife).Witness boundary) : pack allLife f boundary (unpack allLife f boundary w) = w := by
  induction f generalizing boundary with
  | empty => cases w; rfl
  | branch below rest hl hr =>
    rcases w with ⟨⟨next,mark,one,child⟩,siblings⟩
    have localCode : one = 0 := by
      apply Fin.ext
      have bound : one.val < 1 := one.isLt
      change one.val = 0
      omega
    subst one
    let lower := unpack allLife below next child
    let right := unpack allLife rest boundary siblings
    let a := joinAssignment allLife below rest boundary next mark lower right
    have head : a.values (rootIndex below rest) = next := stitch_root ..
    have others : a.other = right := by
      apply assignment_ext <;> funext j <;> simp [a,Assignment.other,joinAssignment]
    have normalize (s : Fin 2) (equal : a.values (rootIndex below rest) = s) :
        (⟨a.values (rootIndex below rest),a.headMark, (0 : Fin 1), pack allLife below _ a.lower⟩ :
          (z : Fin 2) × Fin (weight allLife boundary z) × Fin 1 × (below.model allLife).Witness z) =
        ⟨s,⟨a.headMark.val,by rw [← equal]; exact a.headMark.isLt⟩,0,
          pack allLife below s
            ⟨a.lower.values,a.lower.marks,by intro i; rw [← equal]; exact a.lower.fits i⟩⟩ := by
      cases equal
      rfl
    change ((⟨a.values (rootIndex below rest),a.headMark, (0 : Fin 1), pack allLife below _ a.lower⟩ :
          (z : Fin 2) × Fin (weight allLife boundary z) × Fin 1 × (below.model allLife).Witness z),
      pack allLife rest boundary a.other) = _
    rw [others,normalize next head]
    have belowEq :
        (⟨a.lower.values,a.lower.marks,by intro i; rw [← head]; exact a.lower.fits i⟩ :
          Assignment allLife below next) = lower := by
      apply assignment_ext <;> funext j <;> simp [a,Assignment.lower,joinAssignment]
    have markEq :
        (⟨a.headMark.val,by rw [← head]; exact a.headMark.isLt⟩ : Fin (weight allLife boundary next)) = mark :=
      Fin.ext (stitch_root ..)
    rw [belowEq,markEq,hl,hr]


abbrev State (allLife : Bool) (f : Shape) := (boundary : Fin 2) × Assignment allLife f boundary

abbrev Shape.Cache (allLife : Bool) (f : Shape) := (f.tree allLife).Prepared

def Shape.prepare (allLife : Bool) (f : Shape) : f.Cache allLife := (f.tree allLife).cache

def Shape.code (allLife : Bool) (f : Shape) (cache : f.Cache allLife) :
    Code (State allLife f) (f.tree allLife).card :=
  ((f.tree allLife).allCodeUsing cache).transport
    (fun w => ⟨w.1,unpack allLife f w.1 w.2.2⟩)
    (fun a => ⟨a.1,0,pack allLife f a.1 a.2⟩)
    (fun ⟨s,one,w⟩ => by
      have uniqueness : one = 0 := by
        apply Fin.ext
        have bound : one.val < 1 := one.isLt
        change one.val = 0
        omega
      subst one
      simp only [pack_unpack])
    (fun ⟨s,a⟩ => by simp only [unpack_pack])

variable {f : Shape} {allLife : Bool}

def rootBit (cache : f.Cache allLife) (code : Fin (f.tree allLife).card) : Bool :=
  decide (cache.val.row.get 0 ≤ code.val)

private theorem twoChoice_bit (mass : Fin 2 → Nat) (i : Fin (WeightedChoiceCode.total 2 mass)) :
    bitOf (WeightedChoiceCode.decode mass i).1 = decide (mass 0 ≤ i.val) := by
  by_cases before : i.val < mass 0
  · simp [WeightedChoiceCode.decode,before,show ¬ mass 0 ≤ i.val by omega,bitOf]
  · simp only [WeightedChoiceCode.decode,dif_neg before,show mass 0 ≤ i.val by omega,decide_true]
    let branch := WeightedChoiceCode.decode (fun j : Fin 1 => mass j.succ)
      ⟨i.val-mass 0,by
        have bound : i.val < mass 0 + WeightedChoiceCode.total 1 (fun j : Fin 1 => mass j.succ) := i.isLt
        omega⟩
    change bitOf branch.1.succ = true
    have zero : branch.1 = 0 := by
      apply Fin.ext
      have bound := branch.1.isLt
      omega
    rw [zero]
    decide

theorem rootBit_exact (cache : f.Cache allLife) (i : Fin (f.tree allLife).card) :
    rootBit cache i = bitOf ((f.code allLife cache).unrank i).1 := by
  change _ = bitOf (((f.tree allLife).allCodeUsing cache).unrank i).1
  rw [NamedTreeCounts.Tree.allCodeUsing_root,twoChoice_bit]
  rfl

def State.bits (a : State allLife f) : Fin (f.size+1) → Bool :=
  Fin.cases (bitOf a.1) (fun j => bitOf (a.2.values j))

def readValues (f : Shape) (bits : Fin (f.size+1) → Bool) : Fin f.size → Fin 2 :=
  fun j => symbolOf (bits j.succ)

theorem parent_from_bits (f : Shape) (bits : Fin (f.size+1) → Bool) (j : Fin f.size) :
    parentRead f (symbolOf (bits 0)) (readValues f bits) j = symbolOf (bits (f.edgeSource j)) := by
  simp only [parentRead,readValues,Shape.edgeSource]
  cases f.parent j <;> rfl

theorem bits_read_parent (a : State allLife f) (i : Fin f.size) :
    a.bits (f.edgeSource i) = bitOf (parentRead f a.1 a.2.values i) := by
  simp only [State.bits,parentRead,Shape.edgeSource]
  cases f.parent i <;> simp

@[simp] theorem bits_read_child (a : State allLife f) (i : Fin f.size) :
    a.bits i.succ = bitOf (a.2.values i) := Fin.cases_succ i

theorem State.independent (a : State allLife f) :
    IndependentEncoding.Independent f.edges.toList a.bits := by
  intro e member
  obtain ⟨i,valid,eq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList.mp member)
  let j : Fin f.size := ⟨i,by simpa [f.edges_size] using valid⟩
  rw [f.edge_read j] at eq
  rw [← eq,bits_read_parent,bits_read_child]
  exact (weight_positive ..).mp (Nat.zero_lt_of_lt (a.2.fits j))

theorem independent_edge (f : Shape) (bits : Fin (f.size+1) → Bool)
    (valid : IndependentEncoding.Independent f.edges.toList bits) (j : Fin f.size) :
    (bits (f.edgeSource j) && bits j.succ) = false := by
  have bound : j.val < f.edges.size := f.edges_size.symm ▸ j.isLt
  have mem := Array.getElem_mem_toList bound
  rw [f.edge_read j] at mem
  exact valid _ mem

def fromBits (allLife : Bool) (f : Shape) (bits : Fin (f.size+1) → Bool)
    (marks : Fin f.size → Nat)
    (fits : ∀ j, marks j < weight allLife (symbolOf (bits (f.edgeSource j))) (symbolOf (bits j.succ))) :
    State allLife f :=
  ⟨symbolOf (bits 0),readValues f bits,marks,fun j => by simpa [parent_from_bits,readValues] using fits j⟩

@[simp] theorem fromBits_read (allLife : Bool) (f : Shape) (bits : Fin (f.size+1) → Bool)
    (marks : Fin f.size → Nat) (fits) : (fromBits allLife f bits marks fits).bits = bits := by
  funext j
  induction j using Fin.cases <;> simp [fromBits,State.bits,readValues]

theorem reconstruct (a : State allLife f) (marks : Fin f.size → Nat) (fits)
    (same : marks = a.2.marks) : fromBits allLife f a.bits marks fits = a := by
  rcases a with ⟨head,body⟩
  have h : symbolOf ((State.bits (⟨head,body⟩ : State allLife f)) 0) = head := by
    simpa only [State.bits,Fin.cases_zero] using symbol_bit head
  have lift (s : Fin 2) (sameHead : symbolOf ((State.bits (⟨head,body⟩ : State allLife f)) 0) = s) :
      fromBits allLife f (State.bits (⟨head,body⟩ : State allLife f)) marks fits =
        (⟨s,readValues f (State.bits (⟨head,body⟩ : State allLife f)),marks,
          fun j => by rw [← sameHead]; exact (fromBits allLife f (State.bits (⟨head,body⟩ : State allLife f)) marks fits).2.fits j⟩ :
          State allLife f) := by
    cases sameHead
    rfl
  rw [lift head h]
  congr 1
  apply assignment_ext
  · funext i
    simp [readValues,symbol_bit]
  · exact same


def Shape.star : Nat → Shape
  | 0 => .empty
  | n+1 => .branch .empty (Shape.star n)

private theorem leaf_message (allLife : Bool) (s : Fin 2) :
    NamedTreeCounts.pass (weight allLife) (Shape.empty.tree allLife).compile s =
      if s = 0 then (if allLife then 3 else 2) else 1 := by
  have states : s = 0 ∨ s = 1 := (by decide : ∀ s : Fin 2, s = 0 ∨ s = 1) s
  rcases states with rfl|rfl <;> cases allLife <;> decide

private theorem branch_count (allLife : Bool) (below rest : Shape) (s : Fin 2) :
    (((Shape.branch below rest).model allLife).compile.get s) =
    NamedTreeCounts.pass (weight allLife) (below.tree allLife).compile s *
      ((rest.model allLife).compile.get s) :=
  Vector.getElem_ofFn s.isLt

private theorem star_off (allLife : Bool) (n : Nat) :
    ((Shape.star n).model allLife).compile.get 0 = (if allLife then 3 else 2)^n := by
  induction n with
  | zero => rfl
  | succ n h => rw [Shape.star,branch_count,leaf_message,h,Nat.pow_succ,Nat.mul_comm]; rfl

private theorem star_on (allLife : Bool) (n : Nat) :
    ((Shape.star n).model allLife).compile.get 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n h => rw [Shape.star,branch_count,leaf_message,h]; rfl

theorem star_card (allLife : Bool) (n : Nat) :
    ((Shape.star n).tree allLife).card = (if allLife then 3 else 2)^n+1 := by
  simp only [Shape.tree,NamedTreeCounts.Tree.card,NamedTreeCounts.Tree.compile,
    WeightedChoiceCode.total,Fin.zero_eta,Fin.succ_zero_eq_one,Nat.add_zero,
    show ∀ (g : Fin 2 → Nat) (i : Fin 2), (Vector.ofFn g).get i = g i from
      fun _ i => Vector.getElem_ofFn i.isLt,
    Nat.one_mul,star_off,star_on]

end CVLab.DelayedBlocks.Dense.Named.TreeEncoding
