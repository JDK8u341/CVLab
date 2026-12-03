import Init

namespace CVLab.NamedBalancedFold

inductive Tree (A : Type) where
  | leaf (item : A)
  | fork (left right : Tree A)

def Tree.flat : Tree A → List A
  | .leaf x => [x]
  | .fork a b => a.flat ++ b.flat

def Tree.height : Tree A → Nat
  | .leaf _ => 0
  | .fork a b => max a.height b.height + 1

def pair : List (Tree A) → List (Tree A)
  | a :: b :: rest => .fork a b :: pair rest
  | tail => tail

def pairInto (finished : List (Tree A)) : List (Tree A) → List (Tree A)
  | a :: b :: rest => pairInto (.fork a b :: finished) rest
  | tail => finished.reverse ++ tail

theorem pairInto_exact (finished items : List (Tree A)) :
    pairInto finished items = finished.reverse ++ pair items := by
  match items with
  | [] | [_] => rfl
  | a :: b :: rest =>
    rw [pairInto,pairInto_exact]
    simp only [pair,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]

theorem pair_tail (items : List (Tree A)) : pairInto [] items = pair items := by
  simp only [pairInto_exact,List.reverse_nil,List.nil_append]

theorem pair_length (items : List (Tree A)) : (pair items).length = (items.length+1)/2 := by
  match items with
  | [] => simp [pair]
  | [a] => simp [pair]
  | a :: b :: rest =>
    have prior := pair_length rest
    simp only [pair,List.length_cons,prior]
    omega

theorem pair_flat (items : List (Tree A)) : (pair items).flatMap Tree.flat = items.flatMap Tree.flat := by
  match items with
  | [] | [_] => rfl
  | a :: b :: rest =>
    simp only [pair,List.flatMap_cons,Tree.flat,pair_flat rest,List.append_assoc]

theorem pair_height (items : List (Tree A)) (h : Nat) (bound : ∀ t ∈ items, t.height ≤ h) :
    ∀ t ∈ pair items, t.height ≤ h+1 := by
  match items with
  | [] => intro t impossible; cases impossible
  | [a] => exact fun t seen => Nat.le_succ_of_le (bound t seen)
  | a :: b :: rest =>
    intro t seen
    rcases List.mem_cons.mp seen with same|later
    · subst t
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨bound a (by simp),bound b (by simp)⟩)
    · exact pair_height rest h (fun r seen => bound r (by simp [seen])) t later

def layers : Nat → List (Tree A) → List (Tree A)
  | 0,items => items
  | fuel+1,items => layers fuel (pairInto [] items)

theorem layers_flat (fuel : Nat) (items : List (Tree A)) :
    (layers fuel items).flatMap Tree.flat = items.flatMap Tree.flat := by
  induction fuel generalizing items with
  | zero => rfl
  | succ fuel prior => simp only [layers,pair_tail,prior,pair_flat]

theorem layers_length (fuel : Nat) (items : List (Tree A)) (bound : items.length ≤ 2^fuel) :
    (layers fuel items).length ≤ 1 := by
  induction fuel generalizing items with
  | zero => exact bound
  | succ fuel prior =>
    apply prior
    rw [pair_tail]
    rw [pair_length]
    have powered : items.length ≤ 2^fuel*2 := by simpa only [Nat.pow_succ] using bound
    omega

theorem layers_height (fuel h : Nat) (items : List (Tree A)) (bound : ∀ t ∈ items, t.height ≤ h) :
    ∀ t ∈ layers fuel items, t.height ≤ h+fuel := by
  induction fuel generalizing items h with
  | zero => exact bound
  | succ fuel prior =>
    intro t listed
    apply Nat.le_trans (prior (h+1) (pairInto [] items) (pair_tail items ▸ pair_height items h bound) t listed)
    omega

def levels (length : Nat) : Nat := if length ≤ 1 then 0 else (length-1).log2+1

theorem levels_bound (length : Nat) : length ≤ 2^(levels length) := by
  unfold levels
  split
  · simpa
  · have bound := Nat.lt_log2_self (n := length-1)
    omega

def balanced (items : List A) : Option (Tree A) :=
  (layers (levels items.length) (items.map Tree.leaf)).head?

private theorem leaf_flat (items : List A) : (items.map Tree.leaf).flatMap Tree.flat = items := by
  induction items with
  | nil => rfl
  | cons x rest prior => simp [Tree.flat,prior]

private theorem head_flat (items : List (Tree A)) (short : items.length ≤ 1) :
    items.head?.toList.flatMap Tree.flat = items.flatMap Tree.flat := by
  cases items with
  | nil => rfl
  | cons t rest =>
    cases rest with
    | nil => rfl
    | cons x rest => simp at short

theorem balanced_flat (items : List A) :
    (balanced items).toList.flatMap Tree.flat = items := by
  unfold balanced
  rw [head_flat, layers_flat, leaf_flat]
  exact layers_length _ _ (by simpa only [List.length_map] using levels_bound items.length)

theorem balanced_height (items : List A) (tree : Tree A) (found : balanced items = some tree) :
    tree.height ≤ levels items.length := by
  have atStart : ∀ t ∈ items.map Tree.leaf, t.height ≤ 0 := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact Nat.zero_le 0
  have listed : tree ∈ layers (levels items.length) (items.map Tree.leaf) :=
    List.mem_of_mem_head? (show tree ∈ balanced items by simp [found])
  simpa only [Nat.zero_add] using layers_height _ 0 _ atStart tree listed

def Tree.fold (join : B → B → B) (onLeaf : A → B) : Tree A → B
  | .leaf x => onLeaf x
  | .fork a b => join (a.fold join onLeaf) (b.fold join onLeaf)

theorem Tree.fold_map (tree : Tree A) (join : B → B → B) (onLeaf : A → B)
    (project : B → C) (merge : C → C → C) (compatible : ∀ a b, project (join a b) = merge (project a) (project b)) :
    project (tree.fold join onLeaf) = tree.fold merge (project ∘ onLeaf) := by
  induction tree with
  | leaf x => rfl
  | fork left right hl hr => simp only [Tree.fold,compatible,hl,hr]

/-- A parenthesization evaluates to the right fold of its ordered leaves. -/
theorem Tree.fold_ordered (tree : Tree A) (op : B → B → B) (value : A → B) (unit : B)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (rightId : ∀ a, op a unit = a) (leftId : ∀ a, op unit a = a) :
    tree.fold op value = tree.flat.foldr (fun a r => op (value a) r) unit := by
  have collect (items : List A) (rest : B) :
      op (items.foldr (fun a r => op (value a) r) unit) rest =
        items.foldr (fun a r => op (value a) r) rest := by
    induction items with
    | nil => exact leftId rest
    | cons a items prior => rw [List.foldr_cons,assoc,prior,List.foldr_cons]
  induction tree with
  | leaf item => simp [Tree.fold,Tree.flat,rightId]
  | fork left right hl hr =>
    simp only [Tree.fold,Tree.flat,hl,hr,List.foldr_append]
    exact collect _ _

theorem Tree.fold_append (tree : Tree A) (value : A → List B) :
    tree.fold List.append value = tree.flat.flatMap value := by
  induction tree with
  | leaf x => simp [Tree.fold,Tree.flat]
  | fork l r hl hr => simp [Tree.fold,Tree.flat,hl,hr,List.flatMap_append]

theorem Tree.fold_height_bound (tree : Tree A) (join : B → B → B) (onLeaf : A → B)
    (depth : B → Nat) (joinDepth : ∀ a b, depth (join a b) = max (depth a) (depth b)+1)
    (limit : Nat) (leafDepth : ∀ a ∈ tree.flat, depth (onLeaf a) ≤ limit) :
    depth (tree.fold join onLeaf) ≤ limit + tree.height := by
  induction tree with
  | leaf x => simpa [Tree.fold,Tree.height] using leafDepth x (by simp [Tree.flat])
  | fork left right hl hr =>
    have leftBound := hl (fun x seen => leafDepth x (List.mem_append_left _ seen))
    have rightBound := hr (fun x seen => leafDepth x (List.mem_append_right _ seen))
    simp only [Tree.fold,Tree.height,joinDepth]
    have leftMax := Nat.le_max_left left.height right.height
    have rightMax := Nat.le_max_right left.height right.height
    have bound : max (depth (left.fold join onLeaf)) (depth (right.fold join onLeaf)) ≤
        limit+max left.height right.height := Nat.max_le.mpr ⟨by omega,by omega⟩
    omega

/-- Ordered mixed-radix accumulation of capacities and numeric ranks. -/
structure Radix where
  capacity : Nat
  rank : Nat

def Radix.unit : Radix := ⟨1,0⟩

def Radix.join (a b : Radix) : Radix :=
  ⟨a.capacity*b.capacity,a.rank*b.capacity+b.rank⟩

theorem Radix.join_assoc (a b c : Radix) : (a.join b).join c = a.join (b.join c) := by
  cases a
  cases b
  cases c
  simp [Radix.join,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

@[simp] theorem Radix.join_unit (a : Radix) : a.join Radix.unit = a := by
  cases a
  simp [Radix.join,Radix.unit]

@[simp] theorem Radix.unit_join (a : Radix) : Radix.unit.join a = a := by
  cases a
  simp [Radix.join,Radix.unit]

def summarize (value : A → Radix) (items : List A) : Radix :=
  items.foldr (fun x acc => (value x).join acc) Radix.unit

theorem summarize_append (value : A → Radix) (a b : List A) :
    summarize value (a ++ b) = (summarize value a).join (summarize value b) := by
  induction a with
  | nil => simp [summarize]
  | cons x rest prior =>
    simp only [List.cons_append,summarize,List.foldr_cons] at prior ⊢
    rw [prior,Radix.join_assoc]

theorem Tree.fold_radix (value : A → Radix) (tree : Tree A) :
    tree.fold Radix.join value = summarize value tree.flat := by
  induction tree with
  | leaf x => simp [Tree.fold,Tree.flat,summarize]
  | fork a b ha hb => simp only [Tree.fold,Tree.flat,ha,hb,summarize_append]

theorem balanced_radix (value : A → Radix) (items : List A) (tree : Tree A)
    (found : balanced items = some tree) : tree.fold Radix.join value = summarize value items := by
  have ordered := balanced_flat items
  rw [found] at ordered
  have leaves : tree.flat = items := by simpa using ordered
  rw [tree.fold_radix,leaves]

end CVLab.NamedBalancedFold
