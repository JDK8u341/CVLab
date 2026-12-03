import CVLab.WeightedChoiceCode

namespace CVLab.NamedTreeCounts

mutual
  inductive Tree (d : Nat) where
    | node (weight : Fin d → Nat) (children : Forest d)

  inductive Forest (d : Nat) where
    | empty
    | add (edge : Fin d → Fin d → Nat) (child : Tree d) (siblings : Forest d)
end

abbrev Row (d : Nat) := Vector Nat d

def pass (edge : Fin d → Fin d → Nat) (child : Row d) (state : Fin d) : Nat :=
  WeightedChoiceCode.total d fun next => edge state next * child.get next

mutual
  def Tree.compile : Tree d → Row d
    | .node localWeight children =>
      let under := children.compile
      Vector.ofFn fun state => localWeight state * under.get state

  def Forest.compile : Forest d → Row d
    | .empty => Vector.replicate d 1
    | .add edge child siblings =>
      let below := child.compile
      let other := siblings.compile
      Vector.ofFn fun state => pass edge below state * other.get state
end

def Tree.card (tree : Tree d) : Nat :=
  let row := tree.compile
  WeightedChoiceCode.total d row.get

mutual
  /-- Named vertices are the tree positions; every arc carries local
      choices whose number is given by the two endpoint states. -/
  def Tree.Witness : Tree d → Fin d → Type
    | .node weight children,state => Fin (weight state) × children.Witness state

  def Forest.Witness : Forest d → Fin d → Type
    | .empty,_ => Unit
    | .add edge child siblings,state =>
      ((next : Fin d) × Fin (edge state next) × child.Witness next) × siblings.Witness state
end

private theorem get_ofFn (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn i.isLt

structure Code (α : Type) (n : Nat) where
  rank : α → Fin n
  unrank : Fin n → α
  left_inv : ∀ a, unrank (rank a) = a
  right_inv : ∀ i, rank (unrank i) = i

def Code.transport (code : Code α n) (embed : α → β) (recover : β → α)
    (left : ∀ a, recover (embed a) = a) (right : ∀ b, embed (recover b) = b) : Code β n where
  rank := fun b => code.rank (recover b)
  unrank := fun i => embed (code.unrank i)
  left_inv := fun b => by rw [code.left_inv,right]
  right_inv := fun i => by rw [left,code.right_inv]

/-- Reserve the last label for an impossible history. The tag check is a single
    integer comparison, including for catalogs with very large capacity. -/
def Code.withNone (code : Code α k) : Code (Option α) (k+1) where
  rank
    | none => Fin.last k
    | some p => (code.rank p).castSucc
  unrank := fun key => if h : key.val < k then some (code.unrank ⟨key.val,h⟩) else none
  left_inv := fun a => by
    cases a with
    | none => simp [Fin.last]
    | some p => simp [Fin.coe_castSucc,(code.rank p).isLt,code.left_inv]
  right_inv := fun key => by
    by_cases h : key.val < k
    · simp only [dif_pos h]
      change (code.rank (code.unrank ⟨key.val,h⟩)).castSucc = key
      rw [code.right_inv]
      rfl
    · simp only [dif_neg h]
      apply Fin.ext
      have bound := key.isLt
      change k = key.val
      omega

def rankPair {n m : Nat} (a : Fin n) (b : Fin m) : Fin (n*m) :=
  ⟨a.val*m+b.val,by
    have after : (a.val+1)*m ≤ n*m := Nat.mul_le_mul_right m a.isLt
    rw [Nat.add_mul,Nat.one_mul] at after
    have := b.isLt
    omega⟩

def unrankPair {n m : Nat} (i : Fin (n*m)) : Fin n × Fin m :=
  have positive : 0 < m := by
    by_cases zero : m = 0
    · have bound := i.isLt
      simp [zero] at bound
    · omega
  (⟨i.val/m,(Nat.div_lt_iff_lt_mul positive).mpr i.isLt⟩,⟨i.val%m,Nat.mod_lt _ positive⟩)

theorem unrankPair_rankPair (a : Fin n) (b : Fin m) :
    unrankPair (rankPair a b) = (a,b) := by
  have positive : 0 < m := Nat.zero_lt_of_lt b.isLt
  apply Prod.ext <;> apply Fin.ext
  · change (a.val*m+b.val)/m = a.val
    rw [Nat.add_comm,Nat.mul_comm a.val m,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt b.isLt,Nat.zero_add]
  · change (a.val*m+b.val)%m = b.val
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b.isLt]

theorem rankPair_unrankPair (i : Fin (n*m)) :
    rankPair (unrankPair i).1 (unrankPair i).2 = i := by
  apply Fin.ext
  simpa [rankPair,unrankPair,Nat.mul_comm,Nat.add_comm] using Nat.div_add_mod i.val m

def Code.identity (n : Nat) : Code (Fin n) n := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def Code.single : Code Unit 1 :=
  ⟨fun _ => 0,fun _ => (),fun _ => rfl,fun i => Fin.ext (by have := i.isLt; omega)⟩

def Code.product (a : Code α n) (b : Code β m) : Code (α × β) (n*m) where
  rank := fun p => rankPair (a.rank p.1) (b.rank p.2)
  unrank := fun k => let p := unrankPair k; (a.unrank p.1,b.unrank p.2)
  left_inv := fun p => by
    rw [unrankPair_rankPair]
    exact Prod.ext (a.left_inv p.1) (b.left_inv p.2)
  right_inv := fun k => by
    change rankPair (a.rank (a.unrank (unrankPair k).1)) (b.rank (b.unrank (unrankPair k).2)) = k
    rw [a.right_inv,b.right_inv,rankPair_unrankPair]

def Code.choice {α : Fin d → Type} {weights : Fin d → Nat}
    (codes : ∀ i, Code (α i) (weights i)) :
    Code ((i : Fin d) × α i) (WeightedChoiceCode.total d weights) where
  rank := fun p => WeightedChoiceCode.encode weights p.1 ((codes p.1).rank p.2)
  unrank := fun k =>
    let split := WeightedChoiceCode.decode weights k
    ⟨split.1,(codes split.1).unrank split.2⟩
  left_inv := fun ⟨i,w⟩ => by
    let out (part : (j : Fin d) × Fin (weights j)) : (j : Fin d) × α j :=
      ⟨part.1,(codes part.1).unrank part.2⟩
    have h := congrArg out (WeightedChoiceCode.decode_encode weights i ((codes i).rank w))
    apply h.trans
    simp [out,(codes i).left_inv]
  right_inv := fun k => by
    simp only [(codes (WeightedChoiceCode.decode weights k).1).right_inv,WeightedChoiceCode.encode_decode]

structure Chart (W : Fin d → Type) where
  row : Row d
  code : (state : Fin d) → Code (W state) (row.get state)

mutual
  /-- Build the counting row and share it with all later code queries. -/
  def Tree.prepare : (tree : Tree d) → Chart tree.Witness
    | .node weight children =>
      let lower := children.prepare
      let row := Vector.ofFn fun state => weight state * lower.row.get state
      ⟨row,fun state =>
        have exactRow : row.get state = weight state * lower.row.get state := get_ofFn _ _
        exactRow ▸ (Code.identity (weight state)).product (lower.code state)⟩

  def Forest.prepare : (forest : Forest d) → Chart forest.Witness
    | .empty =>
      let row := Vector.replicate d 1
      ⟨row,fun state =>
        have exactRow : row.get state = 1 := Vector.getElem_replicate state.isLt
        exactRow ▸ Code.single⟩
    | .add edge child siblings =>
      let lower := child.prepare
      let other := siblings.prepare
      let row := Vector.ofFn fun state => pass edge lower.row state * other.row.get state
      ⟨row,fun state =>
        have exactRow : row.get state = pass edge lower.row state * other.row.get state := get_ofFn _ _
        let choices := Code.choice fun next => (Code.identity (edge state next)).product (lower.code next)
        exactRow ▸ choices.product (other.code state)⟩
end

mutual
  theorem Tree.prepare_exact : (tree : Tree d) → tree.prepare.row = tree.compile
    | .node weight children => by simp only [Tree.prepare,Tree.compile,Forest.prepare_exact children]

  theorem Forest.prepare_exact : (forest : Forest d) → forest.prepare.row = forest.compile
    | .empty => rfl
    | .add edge child siblings => by
      simp only [Forest.prepare,Forest.compile,Tree.prepare_exact child,Forest.prepare_exact siblings]
end

abbrev Tree.Prepared (tree : Tree d) := {chart : Chart tree.Witness // chart.row = tree.compile}

def Tree.cache (tree : Tree d) : tree.Prepared := ⟨tree.prepare,tree.prepare_exact⟩

def Tree.allCodeUsing (tree : Tree d) (cache : tree.Prepared) :
    Code ((state : Fin d) × tree.Witness state) tree.card :=
  let chart := cache.val
  have same : WeightedChoiceCode.total d chart.row.get = tree.card := by
    rw [Tree.card]
    exact congrArg (fun row : Row d => WeightedChoiceCode.total d row.get) cache.property
  same ▸ Code.choice chart.code

theorem Tree.allCodeUsing_root (tree : Tree d) (cache : tree.Prepared) (i : Fin tree.card) :
    ((tree.allCodeUsing cache).unrank i).1 =
    (WeightedChoiceCode.decode cache.val.row.get
      ⟨i.val,by simpa only [cache.property] using i.isLt⟩).1 := by
  have same : WeightedChoiceCode.total d cache.val.row.get = tree.card := by
    unfold Tree.card
    rw [cache.property]
  let row := cache.val.row.get
  let code := Code.choice cache.val.code
  change (((same ▸ code : Code ((state : Fin d) × tree.Witness state) tree.card)).unrank i).1 =
    (WeightedChoiceCode.decode row ⟨i.val,same.symm ▸ i.isLt⟩).1
  revert i
  generalize tree.card = k at same ⊢
  cases same
  intro i
  rfl

/-- Replacing a subtree by any other with the same boundary counts
    preserves the count in an enclosing node. -/
theorem replace_child (edge : Fin d → Fin d → Nat) (a b : Tree d) (siblings : Forest d)
    (same : a.compile = b.compile) : (Forest.add edge a siblings).compile = (Forest.add edge b siblings).compile := by
  simp only [Forest.compile,same]

mutual
  inductive TreeContext (d : Nat) where
    | hole
    | node (weight : Fin d → Nat) (children : ForestContext d)

  inductive ForestContext (d : Nat) where
    | child (edge : Fin d → Fin d → Nat) (below : TreeContext d) (rest : Forest d)
    | sibling (edge : Fin d → Fin d → Nat) (below : Tree d) (rest : ForestContext d)
end

mutual
  def TreeContext.plug : TreeContext d → Tree d → Tree d
    | .hole, t => t
    | .node w children, t => .node w (children.plug t)

  def ForestContext.plug : ForestContext d → Tree d → Forest d
    | .child edge below rest, t => .add edge (below.plug t) rest
    | .sibling edge below rest, t => .add edge below (rest.plug t)
end

mutual
  theorem TreeContext.plug_counts (a b : Tree d) (same : a.compile = b.compile) :
      (context : TreeContext d) → (context.plug a).compile = (context.plug b).compile
    | .hole => same
    | .node w children => by
      simp only [TreeContext.plug,Tree.compile,ForestContext.plug_counts a b same children]

  theorem ForestContext.plug_counts (a b : Tree d) (same : a.compile = b.compile) :
      (context : ForestContext d) → (context.plug a).compile = (context.plug b).compile
    | .child edge below rest =>
      replace_child edge _ _ rest (TreeContext.plug_counts a b same below)
    | .sibling edge below rest => by
      simp only [ForestContext.plug,Forest.compile,ForestContext.plug_counts a b same rest]
end

end CVLab.NamedTreeCounts
