import Std

namespace CVLab.PersistentRangeMaximum

/-- A complete binary index of depth `d`, with unallocated all-zero
subtrees. The second index records the maximum. -/
inductive Tree : Nat → Nat → Type where
  | empty (depth : Nat) : Tree depth 0
  | leaf (value : Nat) : Tree 0 value
  | join {d a b : Nat} : Tree d a → Tree d b → Tree (d+1) (max a b)

abbrev Root (d : Nat) := Sigma (Tree d)

def Root.empty (d : Nat) : Root d := ⟨0,.empty d⟩

def Tree.get : {d top : Nat} → Tree d top → Nat → Nat
  | _, _, .empty _, _ => 0
  | _, _, .leaf n, _ => n
  | d+1, _, .join left right, i =>
    if i < 2^d then left.get i else right.get (i-2^d)

private theorem length_succ (d : Nat) : 2^(d+1) = 2^d+2^d := by rw [Nat.pow_succ,Nat.mul_two]

theorem Tree.peak_le (tree : Tree d top) (bound : Nat) :
    top ≤ bound ↔ ∀ i, i < 2^d → tree.get i ≤ bound := by
  induction tree with
  | empty => simp [Tree.get]
  | leaf =>
    exact ⟨fun h _ _ => h,fun h => h 0 (by decide)⟩
  | @join d a b left right ihL ihR =>
    rw [Nat.max_le,ihL,ihR]
    simp only [Tree.get,length_succ]
    constructor
    · rintro ⟨first,last⟩ i fits
      split
      · next within => exact first i within
      · exact last (i-2^d) (by omega)
    · intro every
      refine ⟨fun i fits => ?_,fun i fits => ?_⟩
      · simpa only [fits,if_true] using every i (by omega)
      · have beyond : ¬ 2^d+i < 2^d := by omega
        have same : 2^d+i-2^d = i := by omega
        simpa only [beyond,if_false,same] using every (2^d+i) (by omega)

def Root.get (root : Root d) (i : Nat) : Nat := root.2.get i

private def Root.children (root : Root (d+1)) : Root d × Root d :=
  match root with
  | ⟨_,.empty _⟩ => (.empty d,.empty d)
  | ⟨_,.join a b⟩ => (⟨_,a⟩,⟨_,b⟩)

private theorem Root.get_children (root : Root (d+1)) (i : Nat) :
    root.get i = if i < 2^d then root.children.1.get i else root.children.2.get (i-2^d) := by
  rcases root with ⟨_,tree⟩
  cases tree with
  | empty => simp [Root.get,Root.children,Root.empty,Tree.get]
  | join => rfl

private def Root.join (left right : Root d) : Root (d+1) := ⟨_,.join left.2 right.2⟩

private theorem Root.get_join (left right : Root d) (i : Nat) :
    (left.join right).get i = if i < 2^d then left.get i else right.get (i-2^d) := rfl

private theorem Root.get_leaf (root : Root 0) (i : Nat) : root.get i = root.1 := by
  rcases root with ⟨_,tree⟩
  cases tree <;> rfl

/-- Raise one slot to at least `value`, sharing the untouched branches. -/
def Root.raise : {d : Nat} → Root d → Nat → Nat → Root d
  | 0, root, _, value => ⟨_,.leaf (max root.1 value)⟩
  | d+1, root, i, value =>
    let (left,right) := root.children
    if i < 2^d then (left.raise i value).join right
    else left.join (right.raise (i-2^d) value)

theorem Root.get_raise {d : Nat} (root : Root d) (i j value : Nat) (placed : i < 2^d) (read : j < 2^d) :
    (root.raise i value).get j = if i = j then max (root.get j) value else root.get j := by
  induction d generalizing i j with
  | zero =>
    have eqI : i = 0 := by simpa using placed
    have eqJ : j = 0 := by simpa using read
    simp [Root.raise,Root.get_leaf,eqI,eqJ]
  | succ d ih =>
    rw [length_succ] at placed read
    simp only [Root.raise,Root.get_children root]
    by_cases goesLeft : i < 2^d
    · rw [if_pos goesLeft,Root.get_join]
      by_cases readLeft : j < 2^d
      · rw [if_pos readLeft,ih root.children.1 i j goesLeft readLeft]
        simp only [readLeft,if_true]
      · have distinct : i ≠ j := by omega
        simp only [readLeft,distinct,if_false]
    · rw [if_neg goesLeft,Root.get_join]
      by_cases readLeft : j < 2^d
      · have distinct : i ≠ j := by omega
        simp only [readLeft,distinct,if_true,if_false]
      · rw [if_neg readLeft,ih root.children.2 (i-2^d) (j-2^d) (by omega) (by omega)]
        have same : (i-2^d = j-2^d) ↔ i = j := by omega
        simp only [readLeft,if_false,same]

/-- Maximum over the half-open range, returning at once for a covered,
disjoint or zero subtree. -/
def Root.query : {d : Nat} → Root d → Nat → Nat → Nat
  | d, root, s, e =>
    if e ≤ s ∨ 2^d ≤ s then 0
    else if root.1 = 0 then 0
    else if s = 0 ∧ 2^d ≤ e then root.1
    else match d with
      | 0 => root.1
      | child+1 =>
        let (left,right) := root.children
        let half := 2^child
        max (left.query s e) (right.query (s-half) (e-half))

theorem Root.query_le {d : Nat} (root : Root d) (s e bound : Nat) :
    root.query s e ≤ bound ↔ ∀ i, i < 2^d → s ≤ i → i < e → root.get i ≤ bound := by
  induction d generalizing s e with
  | zero =>
    simp only [Root.query,Nat.pow_zero]
    by_cases disjoint : e ≤ s ∨ 1 ≤ s
    · rw [if_pos disjoint]
      exact ⟨fun _ _ _ _ _ => by omega,fun _ => Nat.zero_le _⟩
    · rw [if_neg disjoint]
      have all : s = 0 ∧ 1 ≤ e := by omega
      have p : (if root.1 = 0 then 0 else if s = 0 ∧ 1 ≤ e then root.1 else root.1) = root.1 := by
        split <;> simp [*]
      rw [p]
      exact ⟨fun h i _ _ _ => root.get_leaf i ▸ h,fun h => by
        simpa only [Root.get_leaf] using h 0 (by decide) (by omega) (by omega)⟩
  | succ d ih =>
    simp only [Root.query,length_succ]
    by_cases disjoint : e ≤ s ∨ 2^d+2^d ≤ s
    · rw [if_pos disjoint]
      exact ⟨fun _ _ _ _ _ => by omega,fun _ => Nat.zero_le _⟩
    · rw [if_neg disjoint]
      by_cases empty : root.1 = 0
      · rw [if_pos empty]
        exact ⟨fun _ i hi _ _ => (root.2.peak_le bound).mp (by omega) i (by rw [length_succ]; omega),
          fun _ => Nat.zero_le _⟩
      · rw [if_neg empty]
        by_cases full : s = 0 ∧ 2^d+2^d ≤ e
        · rw [if_pos full]
          have peak := root.2.peak_le bound
          rw [length_succ] at peak
          exact ⟨fun h i hi _ _ => peak.mp h i hi,fun h => peak.mpr (fun i hi => h i hi (by omega) (by omega))⟩
        · rw [if_neg full,Nat.max_le,ih,ih]
          constructor
          · rintro ⟨left,right⟩ i hi lo beforeStop
            rw [Root.get_children]
            split
            · next side => exact left i side lo beforeStop
            · exact right (i-2^d) (by omega) (by omega) (by omega)
          · intro every
            constructor
            · intro i side lo beforeStop
              have all := every i (by omega) lo beforeStop
              rw [Root.get_children,if_pos side] at all
              exact all
            · intro i side lo beforeStop
              have all := every (2^d+i) (by omega) (by omega) (by omega)
              have beyond : ¬ 2^d+i < 2^d := by omega
              have same : 2^d+i-2^d = i := by omega
              simpa only [Root.get_children,beyond,if_false,same] using all

end CVLab.PersistentRangeMaximum
