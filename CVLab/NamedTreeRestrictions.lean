import CVLab.NamedTreeCounts

namespace CVLab.NamedTreeCounts

abbrev Passing (A : Type) (test : A → Bool) := {a : A // test a = true}

structure Counted (A : Type) where
  count : Nat
  code : Code A count

def Counted.empty (contradiction : A → False) : Counted A :=
  ⟨0,⟨fun a => (contradiction a).elim,Fin.elim0,fun a => (contradiction a).elim,fun i => i.elim0⟩⟩

def Counted.transport (catalog : Counted A) (embed : A → B) (recover : B → A)
    (left : ∀ a, recover (embed a) = a) (right : ∀ b, embed (recover b) = b) : Counted B :=
  ⟨catalog.count,catalog.code.transport embed recover left right⟩

def Counted.transportWhere {A B : Type} {test : A → Prop} {target : B → Prop} (catalog : Counted {a // test a})
    (embed : A → B) (recover : B → A)
    (left : ∀ a, recover (embed a) = a) (right : ∀ b, embed (recover b) = b)
    (equivalent : ∀ a, test a ↔ target (embed a)) : Counted {b // target b} :=
  catalog.transport
    (fun a => ⟨embed a.val,(equivalent _).mp a.property⟩)
    (fun b => ⟨recover b.val,(equivalent _).mpr (by rw [right]; exact b.property)⟩)
    (fun a => Subtype.ext (left a.val)) (fun b => Subtype.ext (right b.val))

theorem Counted.nonempty (catalog : Counted A) : 0 < catalog.count ↔ Nonempty A := by
  constructor
  · intro positive
    exact ⟨catalog.code.unrank ⟨0,positive⟩⟩
  · rintro ⟨a⟩
    exact Nat.zero_lt_of_lt (catalog.code.rank a).isLt

def Counted.first? (catalog : Counted A) : Option A :=
  if available : 0 < catalog.count then some (catalog.code.unrank ⟨0,available⟩) else none

theorem Counted.first?_some (catalog : Counted A) :
    (∃ a, catalog.first? = some a) ↔ Nonempty A := by
  rw [← catalog.nonempty]
  unfold Counted.first?
  split <;> simp_all

def indicator (b : Bool) : Nat := if b then 1 else 0

def acceptCount {n : Nat} (test : Fin n → Bool) : Nat :=
  WeightedChoiceCode.total n fun j => indicator (test j)

/-- Enumerate only the local choice range of a vertex or edge. -/
def localCode {n : Nat} (test : Fin n → Bool) : Code (Passing (Fin n) test) (acceptCount test) :=
  let weighted := Code.choice (fun j => Code.identity (indicator (test j)))
  weighted.transport
    (fun ⟨j,i⟩ => ⟨j,by
      cases h : test j with
      | true => rfl
      | false =>
        have bound := i.isLt
        simp [indicator,h] at bound⟩)
    (fun j => ⟨j.val,⟨0,by simp [indicator,j.property]⟩⟩)
    (fun ⟨j,i⟩ => by
      dsimp only
      congr 1
      apply Fin.ext
      have bound := i.isLt
      change 0 = i.val
      have cap (b : Bool) : indicator b ≤ 1 := by cases b <;> decide
      have := cap (test j)
      omega)
    (fun j => Subtype.ext rfl)

def Code.filteredPair {testA : A → Bool} {testB : B → Bool}
    (a : Code (Passing A testA) n) (b : Code (Passing B testB) m) :
    Code (Passing (A × B) (fun p => testA p.1 && testB p.2)) (n*m) :=
  (a.product b).transport
    (fun ⟨x,y⟩ => ⟨(x.val,y.val),Bool.and_eq_true_iff.mpr ⟨x.property,y.property⟩⟩)
    (fun p => ⟨⟨p.val.1,(Bool.and_eq_true_iff.mp p.property).1⟩,⟨p.val.2,(Bool.and_eq_true_iff.mp p.property).2⟩⟩)
    (fun _ => rfl) (fun _ => rfl)

def Code.filteredChoice {W : Fin d → Type} {count : Fin d → Nat}
    {test : (s : Fin d) → W s → Bool}
    (choices : ∀ i, Code (Passing (W i) (test i)) (count i)) :
    Code (Passing ((i : Fin d) × W i) (fun w => test w.1 w.2))
      (WeightedChoiceCode.total d count) :=
  (Code.choice choices).transport
    (fun ⟨s,w⟩ => ⟨⟨s,w.val⟩,w.property⟩)
    (fun ⟨⟨s,w⟩,ok⟩ => ⟨s,⟨w,ok⟩⟩)
    (fun _ => rfl) (fun _ => rfl)

mutual
  def Tree.Restriction : Tree d → Type
    | .node weight children => ((s : Fin d) → Fin (weight s) → Bool) × children.Restriction

  def Forest.Restriction : Forest d → Type
    | .empty => Unit
    | .add e a b => ((s t : Fin d) → Fin (e s t) → Bool) × a.Restriction × b.Restriction
end

mutual
  def Tree.accepts : (t : Tree d) → t.Restriction → (s : Fin d) → t.Witness s → Bool
    | .node _ children,⟨test,rest⟩,s,⟨value,body⟩ => test s value && children.accepts rest s body

  def Forest.accepts : (f : Forest d) → f.Restriction → (s : Fin d) → f.Witness s → Bool
    | .empty,_,_,_ => true
    | .add _ a b,⟨test,branch,rest⟩,s,⟨⟨k,ticket,descendant⟩,neighbors⟩ =>
      (test s k ticket && a.accepts branch k descendant) && b.accepts rest s neighbors
end

mutual
  def Tree.restrict : (t : Tree d) → t.Restriction → Tree d
    | .node _ children,⟨test,rest⟩ =>
      .node (fun s => acceptCount (test s)) (children.restrict rest)

  def Forest.restrict : (f : Forest d) → f.Restriction → Forest d
    | .empty,_ => .empty
    | .add _ a b,⟨test,branch,rest⟩ =>
      .add (fun s k => acceptCount (test s k)) (a.restrict branch) (b.restrict rest)
end

private theorem get_ofFn (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn i.isLt

abbrev Tree.Allowed (t : Tree d) (r : t.Restriction) (s : Fin d) :=
  Passing (t.Witness s) (t.accepts r s)

abbrev Forest.Allowed (f : Forest d) (r : f.Restriction) (s : Fin d) :=
  Passing (f.Witness s) (f.accepts r s)

def filteredNodeChart (weight : Fin d → Nat) (below : Forest d)
    (test : (s : Fin d) → Fin (weight s) → Bool) (r : below.Restriction)
    (child : Chart (below.Allowed r)) : Chart ((Tree.node weight below).Allowed ⟨test,r⟩) :=
  let row := Vector.ofFn fun s => acceptCount (test s) * child.row.get s
  ⟨row,fun s => (get_ofFn _ s) ▸ (localCode (test s)).filteredPair (child.code s)⟩

def filteredBranchChart (weight : Fin d → Fin d → Nat) (a : Tree d) (b : Forest d)
    (test : (s t : Fin d) → Fin (weight s t) → Bool) (r : a.Restriction) (v : b.Restriction)
    (child : Chart (a.Allowed r)) (siblings : Chart (b.Allowed v)) :
    Chart ((Forest.add weight a b).Allowed ⟨test,r,v⟩) :=
  let edges := fun s k => acceptCount (test s k)
  let row := Vector.ofFn fun s => pass edges child.row s * siblings.row.get s
  ⟨row,fun s =>
    let choice := Code.filteredChoice fun k => (localCode (test s k)).filteredPair (child.code k)
    (get_ofFn _ s) ▸ choice.filteredPair (siblings.code s)⟩

private theorem unrankCast {n m : Nat} (codec : Code A n) (same : n = m) (i : Fin m) :
    (same ▸ codec : Code A m).unrank i = codec.unrank (Fin.cast same.symm i) := by cases same; rfl

theorem filteredNodeChart_row (weight : Fin d → Nat) (below : Forest d)
    (test : (s : Fin d) → Fin (weight s) → Bool) (r : below.Restriction)
    (child : Chart (below.Allowed r)) (s : Fin d) :
    (filteredNodeChart weight below test r child).row.get s = acceptCount (test s) * child.row.get s :=
  get_ofFn _ s

theorem filteredNodeChart_children (weight : Fin d → Nat) (below : Forest d)
    (test : (s : Fin d) → Fin (weight s) → Bool) (r : below.Restriction)
    (child : Chart (below.Allowed r)) (s : Fin d)
    (key : Fin ((filteredNodeChart weight below test r child).row.get s)) :
    (((filteredNodeChart weight below test r child).code s).unrank key).val.2 =
      ((child.code s).unrank (unrankPair (Fin.cast (filteredNodeChart_row weight below test r child s) key)).2).val := by
  let whole := (localCode (test s)).filteredPair (child.code s)
  change (((filteredNodeChart_row weight below test r child s).symm ▸ whole).unrank key).val.2 = _
  rw [unrankCast]
  rfl

theorem filteredBranchChart_row (weight : Fin d → Fin d → Nat) (a : Tree d) (b : Forest d)
    (test : (s t : Fin d) → Fin (weight s t) → Bool) (r : a.Restriction) (v : b.Restriction)
    (child : Chart (a.Allowed r)) (siblings : Chart (b.Allowed v)) (s : Fin d) :
    (filteredBranchChart weight a b test r v child siblings).row.get s =
      pass (fun parent k => acceptCount (test parent k)) child.row s * siblings.row.get s :=
  get_ofFn _ s

/-- Read the child state and the two local ranks from the left factor of a sibling product. -/
def filteredBranchChoice {weight : Fin d → Fin d → Nat}
    (test : (s t : Fin d) → Fin (weight s t) → Bool) (below : Row d)
    (s : Fin d) (key : Fin (pass (fun p k => acceptCount (test p k)) below s)) :
    (k : Fin d) × (Fin (acceptCount (test s k)) × Fin (below.get k)) :=
  let branch := WeightedChoiceCode.decode (fun k => acceptCount (test s k) * below.get k) key
  ⟨branch.1,unrankPair branch.2⟩

theorem filteredBranchChart_unrank (weight : Fin d → Fin d → Nat) (a : Tree d) (b : Forest d)
    (test : (s t : Fin d) → Fin (weight s t) → Bool) (r : a.Restriction) (v : b.Restriction)
    (child : Chart (a.Allowed r)) (siblings : Chart (b.Allowed v)) (s : Fin d)
    (key : Fin ((filteredBranchChart weight a b test r v child siblings).row.get s)) :
    (((filteredBranchChart weight a b test r v child siblings).code s).unrank key).val =
      let split := unrankPair (Fin.cast (filteredBranchChart_row weight a b test r v child siblings s) key)
      let branch := filteredBranchChoice test child.row s split.1
      (⟨branch.1,((localCode (test s branch.1)).unrank branch.2.1).val,
        ((child.code branch.1).unrank branch.2.2).val⟩,((siblings.code s).unrank split.2).val) := by
  let first := Code.filteredChoice fun k => (localCode (test s k)).filteredPair (child.code k)
  let whole := first.filteredPair (siblings.code s)
  change (((filteredBranchChart_row weight a b test r v child siblings s).symm ▸ whole).unrank key).val = _
  rw [unrankCast]
  rfl

mutual
  def Tree.prepareRestricted : (t : Tree d) → (r : t.Restriction) →
      Chart (fun s => Passing (t.Witness s) (t.accepts r s))
    | .node weight kids,⟨test,rest⟩ =>
      filteredNodeChart weight kids test rest (kids.prepareRestricted rest)

  def Forest.prepareRestricted : (f : Forest d) → (r : f.Restriction) →
      Chart (fun s => Passing (f.Witness s) (f.accepts r s))
    | .empty,_ =>
      let row := Vector.replicate d 1
      ⟨row,fun s =>
        have count : row.get s = 1 := Vector.getElem_replicate s.isLt
        count ▸ Code.single.transport (fun i => ⟨i,rfl⟩) Subtype.val (fun _ => rfl) (fun _ => rfl)⟩
    | .add weight a b,⟨test,branch,rest⟩ =>
      filteredBranchChart weight a b test branch rest (a.prepareRestricted branch) (b.prepareRestricted rest)
end

mutual
  theorem Tree.prepareRestricted_row : (t : Tree d) → (r : t.Restriction) →
      (t.prepareRestricted r).row = (t.restrict r).compile
    | .node _ kids,⟨test,rest⟩ => by
      simp only [Tree.prepareRestricted,Tree.restrict,Tree.compile,filteredNodeChart,Forest.prepareRestricted_row kids rest]

  theorem Forest.prepareRestricted_row : (f : Forest d) → (r : f.Restriction) →
      (f.prepareRestricted r).row = (f.restrict r).compile
    | .empty,_ => rfl
    | .add _ a b,⟨test,branch,rest⟩ => by
      simp only [Forest.prepareRestricted,Forest.restrict,Forest.compile,filteredBranchChart,Tree.prepareRestricted_row a branch,
        Forest.prepareRestricted_row b rest]
end

def Tree.restrictedCatalogUsing (t : Tree d) (r : t.Restriction) (chart : Chart (t.Allowed r)) :
    Counted (Passing ((s : Fin d) × t.Witness s) (fun w => t.accepts r w.1 w.2)) :=
  ⟨WeightedChoiceCode.total d chart.row.get,Code.filteredChoice chart.code⟩

def Tree.restrictedCatalog (t : Tree d) (r : t.Restriction) :
    Counted (Passing ((s : Fin d) × t.Witness s) (fun w => t.accepts r w.1 w.2)) :=
  t.restrictedCatalogUsing r (t.prepareRestricted r)

theorem Tree.restrictedCatalog_count (t : Tree d) (r : t.Restriction) :
    (t.restrictedCatalog r).count = (t.restrict r).card := by
  change WeightedChoiceCode.total d (t.prepareRestricted r).row.get =
    WeightedChoiceCode.total d (t.restrict r).compile.get
  rw [t.prepareRestricted_row]

end CVLab.NamedTreeCounts
