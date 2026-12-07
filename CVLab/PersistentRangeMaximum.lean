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

/-- Change one slot and share the untouched branches. -/
def Root.modify : {d : Nat} → Root d → Nat → (Nat → Nat) → Root d
  | 0, root, _, f => ⟨_,.leaf (f root.1)⟩
  | d+1, root, i, f =>
    let (left,right) := root.children
    if i < 2^d then (left.modify i f).join right
    else left.join (right.modify (i-2^d) f)

theorem Root.get_modify {d : Nat} (root : Root d) (i j : Nat) (f : Nat → Nat) (placed : i < 2^d) (read : j < 2^d) :
    (root.modify i f).get j = if i = j then f (root.get j) else root.get j := by
  induction d generalizing i j with
  | zero =>
    have eqI : i = 0 := by simpa using placed
    have eqJ : j = 0 := by simpa using read
    simp [Root.modify,Root.get_leaf,eqI,eqJ]
  | succ d ih =>
    rw [length_succ] at placed read
    simp only [Root.modify,Root.get_children root]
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

/-- Raise one slot to at least `value`, sharing the untouched branches. -/
def Root.raise (root : Root d) (i value : Nat) : Root d := root.modify i (fun old => max old value)

theorem Root.get_raise {d : Nat} (root : Root d) (i j value : Nat) (placed : i < 2^d) (read : j < 2^d) :
    (root.raise i value).get j = if i = j then max (root.get j) value else root.get j :=
  root.get_modify i j _ placed read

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

private def Root.directedGet (root : Root d) (reverse : Bool) (i : Nat) : Nat :=
  root.get (if reverse then 2^d-1-i else i)

private def Root.directedChildren (root : Root (d+1)) (reverse : Bool) : Root d × Root d :=
  let (left,right) := root.children
  if reverse then (right,left) else (left,right)

private theorem Root.get_directedChildren (root : Root (d+1)) (reverse : Bool)
    (i : Nat) (fits : i < 2^(d+1)) :
    root.directedGet reverse i =
      if i < 2^d then (root.directedChildren reverse).1.directedGet reverse i
      else (root.directedChildren reverse).2.directedGet reverse (i-2^d) := by
  cases reverse
  · exact root.get_children i
  · simp only [Root.directedGet,Root.directedChildren,Bool.true_eq,if_true,length_succ]
    rw [length_succ] at fits
    rw [Root.get_children]
    by_cases left : i < 2^d
    · rw [if_pos left,if_neg (by omega)]
      congr 1
      omega
    · rw [if_neg left,if_pos (by omega)]
      congr 1
      omega

private structure DirectedLastPositive (root : Root d) (cap : Nat) (reverse : Bool) where
  index : Option Nat
  sound : ∀ i, index = some i → i < 2^d ∧ i ≤ cap ∧ 0 < root.directedGet reverse i
  ceiling : ∀ i, i < 2^d → i ≤ cap → 0 < root.directedGet reverse i → ∃ j, index = some j ∧ i ≤ j

private def Root.lastPositiveIn (reverse : Bool) :
    {d : Nat} → (root : Root d) → (cap : Nat) → DirectedLastPositive root cap reverse
  | d, root, cap =>
    if empty : root.1 = 0 then
      ⟨none,fun _ no => by contradiction,fun i fits _ positive => by
        unfold Root.directedGet at positive
        have within : (if reverse then 2^d-1-i else i) < 2^d := by split <;> omega
        exact False.elim (Nat.not_lt_of_ge ((root.2.peak_le 0).mp (by omega) _ within) positive)⟩
    else match d with
      | 0 =>
        ⟨some 0,fun i eq => by
          have zero : i = 0 := (Option.some.inj eq).symm
          subst i
          simp [Root.directedGet,Root.get_leaf]
          omega,
          fun i fits _ _ => ⟨0,rfl,by simpa using fits⟩⟩
      | child+1 =>
        let branches := root.directedChildren reverse
        let half := 2^child
        if prefixOnly : cap < half then
          let left := branches.1.lastPositiveIn reverse cap
          ⟨left.index,fun i eq => by
            obtain ⟨fits,limit,positive⟩ := left.sound i eq
            have within : i < 2^(child+1) := by rw [length_succ]; omega
            have leftPos : root.directedGet reverse i = branches.1.directedGet reverse i := by
              rw [Root.get_directedChildren root reverse i within,if_pos fits]
            exact ⟨within,limit,leftPos.symm ▸ positive⟩,
            fun i within limit positive => by
              have fits : i < half := by omega
              rw [Root.get_directedChildren root reverse i within,if_pos fits] at positive
              exact left.ceiling i fits limit positive⟩
        else
          let right := branches.2.lastPositiveIn reverse (cap-half)
          match seen : right.index with
          | some j =>
            let atRoot := half+j
            have point := right.sound j seen
            ⟨some atRoot,fun i hit => by
              have same := Option.some.inj hit
              subst i
              have bounds : atRoot < 2^(child+1) ∧ atRoot ≤ cap := by
                rw [length_succ]
                dsimp [atRoot,half] at *
                omega
              have inRight : ¬ atRoot < half := by dsimp [atRoot]; omega
              have offset : atRoot-2^child = j := by dsimp [atRoot,half]; omega
              exact ⟨bounds.1,bounds.2,by
                rw [Root.get_directedChildren root reverse _ bounds.1,if_neg inRight,offset]
                exact point.2.2⟩,
              fun i within limit positive => by
                refine ⟨atRoot,rfl,?_⟩
                by_cases early : i < half
                · dsimp [atRoot]; omega
                · rw [Root.get_directedChildren root reverse i within,if_neg early] at positive
                  obtain ⟨last,eq,bound⟩ := right.ceiling (i-half) (by
                    rw [length_succ] at within
                    dsimp [half] at *
                    omega) (by omega) positive
                  have same := Option.some.inj (seen.symm.trans eq)
                  dsimp [atRoot]
                  omega⟩
          | none =>
            let left := branches.1.lastPositiveIn reverse (half-1)
            ⟨left.index,fun i eq => by
              obtain ⟨fits,_,positive⟩ := left.sound i eq
              have within : i < 2^(child+1) := by rw [length_succ]; omega
              have leftPos : root.directedGet reverse i = branches.1.directedGet reverse i := by
                rw [Root.get_directedChildren root reverse i within,if_pos fits]
              exact ⟨within,by omega,leftPos.symm ▸ positive⟩,
              fun i within limit positive => by
                by_cases early : i < half
                · rw [Root.get_directedChildren root reverse i within,if_pos early] at positive
                  exact left.ceiling i early (by omega) positive
                · rw [Root.get_directedChildren root reverse i within,if_neg early] at positive
                  obtain ⟨j,eq,_⟩ := right.ceiling (i-half) (by
                    rw [length_succ] at within
                    dsimp [half] at *
                    omega) (by omega) positive
                  rw [seen] at eq
                  contradiction⟩

structure LastPositive (root : Root d) (cap : Nat) where
  index : Option Nat
  sound : ∀ i, index = some i → i < 2^d ∧ i ≤ cap ∧ 0 < root.get i
  ceiling : ∀ i, i < 2^d → i ≤ cap → 0 < root.get i → ∃ j, index = some j ∧ i ≤ j

/-- Search the upper child first. The maximum stored at a node certifies
that a zero subtree can be skipped. -/
def Root.lastPositive (root : Root d) (cap : Nat) : LastPositive root cap :=
  let result := root.lastPositiveIn false cap
  ⟨result.index,result.sound,result.ceiling⟩

structure FirstPositive (root : Root d) (start : Nat) where
  index : Option Nat
  sound : ∀ i, index = some i → i < 2^d ∧ start ≤ i ∧ 0 < root.get i
  floor : ∀ i, i < 2^d → start ≤ i → 0 < root.get i → ∃ j, index = some j ∧ j ≤ i

/-- Search in reverse address order using the same tree. A reversed
address is converted at the boundary of the search. -/
def Root.firstPositive (root : Root d) (start : Nat) : FirstPositive root start :=
  if fits : start < 2^d then
    let result := root.lastPositiveIn true (2^d-1-start)
    ⟨result.index.map (fun j => 2^d-1-j),fun i hit => by
      obtain ⟨j,someJ,rfl⟩ := Option.map_eq_some'.mp hit
      obtain ⟨within,bound,positive⟩ := result.sound j someJ
      exact ⟨by omega,by omega,positive⟩,
    fun i within begins positive => by
      let j := 2^d-1-i
      have roundTrip : 2^d-1-j = i := by dsimp [j]; omega
      have reversed : 0 < root.directedGet true j := by
        simpa only [Root.directedGet,Bool.true_eq,if_true,roundTrip] using positive
      obtain ⟨k,hit,near⟩ := result.ceiling j (by dsimp [j]; omega) (by dsimp [j]; omega) reversed
      exact ⟨2^d-1-k,by rw [hit]; rfl,by dsimp [j] at near; omega⟩⟩
  else
    ⟨none,fun _ hit => by contradiction,fun i within begins _ => by omega⟩

def Root.endAtMost (root : Root d) (cap : Nat) : Nat := (root.lastPositive cap).index.getD 0

theorem Root.endAtMost_le (root : Root d) (cap bound : Nat) :
    root.endAtMost cap ≤ bound ↔ ∀ i, i < 2^d → i ≤ cap → 0 < root.get i → i ≤ bound := by
  let result := root.lastPositive cap
  change result.index.getD 0 ≤ bound ↔ _
  constructor
  · intro maxBound i fits limit positive
    obtain ⟨j,eq,below⟩ := result.ceiling i fits limit positive
    rw [eq,Option.getD_some] at maxBound
    exact Nat.le_trans below maxBound
  · intro limits
    cases eq : result.index with
    | none => simp
    | some i =>
      obtain ⟨fits,limit,positive⟩ := result.sound i eq
      exact limits i fits limit positive

end CVLab.PersistentRangeMaximum
