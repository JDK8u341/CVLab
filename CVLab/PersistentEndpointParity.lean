import Std

namespace CVLab.PersistentEndpointParity

/-- A sparse dyadic parity tree. An empty node represents an entire
empty interval. Cached totals are part of the constructor's type. -/
inductive Tree : Nat → Bool → Type where
  | empty (depth : Nat) : Tree depth false
  | leaf : Tree 0 true
  | fork {depth : Nat} {a b : Bool} (left : Tree depth a) (right : Tree depth b) :
      Tree (depth+1) (Bool.xor a b)

abbrev Root (depth : Nat) := Sigma (Tree depth)

def Root.empty (depth : Nat) : Root depth := ⟨false,.empty depth⟩

private def Root.children (root : Root (depth+1)) : Root depth × Root depth :=
  match root with
  | ⟨_,.empty _⟩ => (.empty depth,.empty depth)
  | ⟨_,.fork left right⟩ => (⟨_,left⟩,⟨_,right⟩)

private def Root.join (left right : Root depth) : Root (depth+1) :=
  match left,right with
  | ⟨_,.empty _⟩,⟨_,.empty _⟩ => .empty (depth+1)
  | _,_ => ⟨_,.fork left.2 right.2⟩

private theorem Root.total_join (left right : Root depth) :
    (left.join right).1 = Bool.xor left.1 right.1 := by
  obtain ⟨a,left⟩ := left
  obtain ⟨b,right⟩ := right
  cases left <;> cases right <;> rfl

private theorem Root.children_join (left right : Root depth) : (left.join right).children = (left,right) := by
  obtain ⟨a,left⟩ := left
  obtain ⟨b,right⟩ := right
  cases left <;> cases right <;> rfl

private theorem Root.children_total (root : Root (depth+1)) :
    root.1 = Bool.xor root.children.1.1 root.children.2.1 := by
  obtain ⟨bit,tree⟩ := root
  cases tree <;> rfl

private theorem span_succ (depth : Nat) : (2 : Nat)^(depth+1) = 2^depth+2^depth := by
  rw [Nat.pow_succ,Nat.mul_two]

/-- Toggle one address, returning the number of path nodes visited.
The sibling is shared, and a pair of empty children is reclaimed. -/
def Root.toggle : {depth : Nat} → Root depth → Nat → Root depth × Nat
  | 0, root, _ => (if root.1 then .empty 0 else ⟨true,.leaf⟩,1)
  | depth+1, root, i =>
    let (left,right) := root.children
    let half := 2^depth
    if i < half then
      let next := left.toggle i
      (next.1.join right,next.2+1)
    else
      let next := right.toggle (i-half)
      (left.join next.1,next.2+1)

theorem Root.toggle_work (root : Root depth) (i : Nat) : (root.toggle i).2 = depth+1 := by
  induction depth generalizing i with
  | zero => rfl
  | succ depth ih =>
    simp only [toggle]
    split <;> simp only [ih]

private theorem xor_swap (a b c : Bool) : Bool.xor (Bool.xor a c) b = Bool.xor (Bool.xor a b) c := by
  revert a b c
  decide +kernel

theorem Root.toggle_total (root : Root depth) (i : Nat) : (root.toggle i).1.1 = !root.1 := by
  induction depth generalizing i with
  | zero => cases h : root.1 <;> simp [toggle,h,empty]
  | succ depth ih =>
    rw [root.children_total]
    simp only [toggle]
    split <;> simp only [total_join,ih] <;>
      cases root.children.1.1 <;> cases root.children.2.1 <;> rfl

/-- Parity of addresses strictly below the cut. Once a subtree lies
entirely before the cut, the reader returns its cached total. -/
def Root.before : {depth : Nat} → Root depth → Nat → Bool
  | _, ⟨_,.empty _⟩, _ => false
  | _, ⟨_,.leaf⟩, stop => decide (0 < stop)
  | _, ⟨_,@Tree.fork child a b left right⟩, stop =>
    if 2^(child+1) ≤ stop then Bool.xor a b
    else if stop ≤ 2^child then before ⟨a,left⟩ stop
    else Bool.xor a (before ⟨b,right⟩ (stop-2^child))

private theorem Root.before_zero (root : Root depth) : root.before 0 = false := by
  obtain ⟨bit,tree⟩ := root
  induction tree with
  | empty => simp [before]
  | leaf => rfl
  | @fork depth a b left right ihL ihR =>
    simp [before,Nat.ne_of_gt (Nat.two_pow_pos (depth+1)),ihL]

private theorem Root.before_full (root : Root depth) (stop : Nat) (full : 2^depth ≤ stop) :
    root.before stop = root.1 := by
  obtain ⟨bit,tree⟩ := root
  cases tree with
  | empty => simp [before]
  | leaf => change decide (0 < stop) = true; exact decide_eq_true (by simp at full; omega)
  | fork => simp [before,full]

private theorem Root.before_split (root : Root (depth+1)) (stop : Nat) (small : stop < 2^(depth+1)) :
    root.before stop = if stop ≤ 2^depth then root.children.1.before stop
      else Bool.xor root.children.1.1 (root.children.2.before (stop-2^depth)) := by
  obtain ⟨bit,tree⟩ := root
  cases tree <;> simp [before,children,empty,Nat.not_le_of_gt small]

theorem Root.before_toggle (root : Root depth) (i stop : Nat) (fits : i < 2^depth) :
    (root.toggle i).1.before stop = Bool.xor (root.before stop) (decide (i < stop)) := by
  induction depth generalizing i stop with
  | zero =>
    have iZero : i = 0 := by simp at fits; omega
    subst i
    cases stop with
    | zero => simp [before_zero]
    | succ stop =>
      rw [before_full _ _ (by simp),before_full _ _ (by simp),toggle_total]
      cases root.1 <;> simp
  | succ depth ih =>
    by_cases full : 2^(depth+1) ≤ stop
    · rw [before_full _ _ full,before_full _ _ full,toggle_total,decide_eq_true (by omega)]
      cases root.1 <;> rfl
    · have small : stop < 2^(depth+1) := by omega
      rw [before_split _ _ small,before_split _ _ small]
      simp only [toggle]
      rw [span_succ] at fits
      by_cases goesLeft : i < 2^depth <;> by_cases staysLeft : stop ≤ 2^depth
      · simp only [goesLeft,staysLeft,if_true,children_join]
        exact ih _ i stop goesLeft
      · simp only [goesLeft,staysLeft,if_true,if_false,children_join,toggle_total,
          decide_eq_true (by omega : i < stop)]
        cases root.children.1.1 <;> cases root.children.2.before (stop-2^depth) <;> rfl
      · simp [goesLeft,staysLeft,children_join,show ¬ i < stop by omega]
      · simp only [goesLeft,staysLeft,if_false,children_join,ih _ (i-2^depth) (stop-2^depth) (by omega)]
        rw [Bool.xor_assoc]
        have same : (i-2^depth < stop-2^depth) ↔ i < stop := by omega
        simp only [same]

/-- Read against an arbitrary point predicate. This is the fallback
for structured clocks whose interval plan would be too large. -/
def Root.fold : {depth : Nat} → Root depth → Nat → (Nat → Bool) → Bool
  | _, ⟨_,.empty _⟩, _, _ => false
  | _, ⟨_,.leaf⟩, start, select => select start
  | _, ⟨_,.fork (depth := child) left right⟩, start, select =>
    Bool.xor (fold ⟨_,left⟩ start select) (fold ⟨_,right⟩ (start+2^child) select)

private theorem Root.fold_split (root : Root (depth+1)) (start : Nat) (select : Nat → Bool) :
    root.fold start select =
      Bool.xor (root.children.1.fold start select) (root.children.2.fold (start+2^depth) select) := by
  obtain ⟨bit,tree⟩ := root
  cases tree <;> simp [fold,children,empty]

theorem Root.fold_toggle (root : Root depth) (i start : Nat) (select : Nat → Bool) (fits : i < 2^depth) :
    (root.toggle i).1.fold start select = Bool.xor (root.fold start select) (select (start+i)) := by
  induction depth generalizing i start with
  | zero =>
    have iZero : i = 0 := by simp at fits; omega
    subst i
    obtain ⟨bit,tree⟩ := root
    cases tree <;> simp [toggle,empty,fold,Bool.xor_self]
  | succ depth ih =>
    rw [fold_split,fold_split,span_succ] at *
    simp only [toggle]
    by_cases goesLeft : i < 2^depth
    · simp only [goesLeft,if_true,children_join,ih _ _ _ goesLeft]
      exact xor_swap _ _ _
    · simp only [goesLeft,if_false,children_join,ih _ (i-2^depth) (start+2^depth) (by omega)]
      rw [Bool.xor_assoc,show start+2^depth+(i-2^depth) = start+i by omega]

/-- Add empty space above the existing addresses. Each new level shares
the old root as its left subtree. -/
def Root.extend (root : Root depth) : (extra : Nat) → Root (depth+extra)
  | 0 => root
  | n+1 => (root.extend n).join (.empty (depth+n))

theorem Root.extend_total (root : Root depth) (extra : Nat) : (root.extend extra).1 = root.1 := by
  induction extra with
  | zero => rfl
  | succ n ih => simp [extend,total_join,empty,ih]

private theorem Root.before_join_empty (root : Root depth) (stop : Nat) :
    (root.join (.empty depth)).before stop = root.before stop := by
  by_cases full : 2^(depth+1) ≤ stop
  · rw [before_full _ _ full,total_join,before_full root stop (by rw [span_succ] at full; omega)]
    simp [empty]
  · rw [before_split _ _ (by omega),children_join]
    by_cases left : stop ≤ 2^depth
    · simp [left]
    · rw [if_neg left,before_full root _ (by omega)]
      simp [before,empty]

theorem Root.extend_before (root : Root depth) (extra stop : Nat) :
    (root.extend extra).before stop = root.before stop := by
  induction extra with
  | zero => rfl
  | succ n ih => rw [extend,before_join_empty,ih]

theorem Root.extend_fold (root : Root depth) (extra start : Nat) (select : Nat → Bool) :
    (root.extend extra).fold start select = root.fold start select := by
  induction extra with
  | zero => rfl
  | succ n ih => simp [extend,fold_split,children_join,empty,fold,ih]

private def Root.isEmpty : Root depth → Bool
  | ⟨_,.empty _⟩ => true
  | _ => false

private theorem Root.isEmpty_exact (root : Root depth) : root.isEmpty = true ↔ root = .empty depth := by
  obtain ⟨bit,tree⟩ := root
  cases tree with
  | empty => simp [isEmpty,empty]
  | leaf => simp [isEmpty,empty]
  | fork left right =>
    constructor
    · simp [isEmpty]
    · intro same
      have mismatch := congrArg (fun x => Root.isEmpty x) same
      simp [isEmpty,empty] at mismatch

/-- Empty roots can change width directly. For a nonempty root the
work counter charges one new link per added level. -/
def Root.grow (root : Root depth) (extra : Nat) : Root (depth+extra) × Nat :=
  if root.isEmpty then (.empty _,0) else (root.extend extra,extra)

theorem Root.grow_bound (root : Root depth) (extra : Nat) : (root.grow extra).2 ≤ extra := by
  unfold grow
  split <;> simp

theorem Root.grow_total (root : Root depth) (extra : Nat) : (root.grow extra).1.1 = root.1 := by
  unfold grow
  split
  · rename_i absent
    rw [root.isEmpty_exact.mp absent]
    rfl
  · exact root.extend_total extra

theorem Root.grow_before (root : Root depth) (extra stop : Nat) :
    (root.grow extra).1.before stop = root.before stop := by
  unfold grow
  split
  · rename_i absent
    simp [root.isEmpty_exact.mp absent,empty,before]
  · exact root.extend_before extra stop

theorem Root.grow_fold (root : Root depth) (extra start : Nat) (select : Nat → Bool) :
    (root.grow extra).1.fold start select = root.fold start select := by
  unfold grow
  split
  · rename_i absent
    simp [root.isEmpty_exact.mp absent,empty,fold]
  · exact root.extend_fold extra start select

/-- Two coordinate trees, one for nonnegative addresses and one for
negative addresses in reverse order. -/
structure Signed (width : Nat) where
  positive : Root width
  negative : Root width

def Signed.empty (width : Nat) : Signed width := ⟨Root.empty width,Root.empty width⟩

def Fits (width : Nat) (e : Int) : Prop := -((2^width : Nat) : Int) ≤ e ∧ e < (2^width : Nat)

instance (width : Nat) (e : Int) : Decidable (Fits width e) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem fits_half (fits : Fits width e) : Fits width (e/2) := by
  have positive : (0 : Int) < ((2^width : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos width
  unfold Fits at *
  omega

def Signed.toggle (root : Signed width) (e : Int) : Signed width × Nat :=
  if 0 ≤ e then
    let next := root.positive.toggle e.toNat
    (⟨next.1,root.negative⟩,next.2)
  else
    let next := root.negative.toggle (-e-1).toNat
    (⟨root.positive,next.1⟩,next.2)

theorem Signed.toggle_work (root : Signed width) (e : Int) : (root.toggle e).2 = width+1 := by
  unfold toggle
  split <;> exact Root.toggle_work _ _

def Signed.before (root : Signed width) (stop : Int) : Bool :=
  Bool.xor root.negative.1 (if 0 ≤ stop then root.positive.before stop.toNat
    else root.negative.before (-stop).toNat)

/-- Parity in an inclusive interval, using two signed prefixes. -/
def Signed.readRange (root : Signed width) (lo hi : Int) : Bool :=
  Bool.xor (root.before (hi+1)) (root.before lo)

theorem Signed.before_toggle (root : Signed width) (e stop : Int) (fits : Fits width e) :
    (root.toggle e).1.before stop = Bool.xor (root.before stop) (decide (e < stop)) := by
  unfold Fits at fits
  by_cases posEdge : 0 ≤ e <;> by_cases posCut : 0 ≤ stop
  · have proper : e.toNat < 2^width := by omega
    have matchCut : (e.toNat < stop.toNat) = (e < stop) := propext (by omega)
    simp only [before,toggle,if_pos posEdge,if_pos posCut,Root.before_toggle _ _ _ proper,matchCut,Bool.xor_assoc]
  · simp only [before,toggle,if_pos posEdge,if_neg posCut,decide_eq_false (by omega : ¬ e < stop),Bool.xor_false]
  · simp only [before,toggle,if_neg posEdge,if_pos posCut,Root.toggle_total,
      decide_eq_true (by omega : e < stop),Bool.xor_true]
    cases root.negative.1 <;> cases root.positive.before stop.toNat <;> rfl
  · have proper : (-e-1).toNat < 2^width := by omega
    have matchCut : decide ((-e-1).toNat < (-stop).toNat) = !(decide (e < stop)) := by
      by_cases before : e < stop
      · rw [decide_eq_true before,decide_eq_false (show ¬ (-e-1).toNat < (-stop).toNat by omega)]
        rfl
      · rw [decide_eq_false before,decide_eq_true (show (-e-1).toNat < (-stop).toNat by omega)]
        rfl
    simp only [before,toggle,if_neg posEdge,if_neg posCut,Root.toggle_total,
      Root.before_toggle _ _ _ proper,matchCut]
    cases root.negative.1 <;> cases root.negative.before (-stop).toNat <;> cases decide (e < stop) <;> rfl

def Signed.fold (root : Signed width) (select : Int → Bool) : Bool :=
  Bool.xor (root.positive.fold 0 (fun x => select x)) (root.negative.fold 0 (fun x => select (-1-x)))

theorem Signed.fold_toggle (root : Signed width) (e : Int) (select : Int → Bool) (fits : Fits width e) :
    (root.toggle e).1.fold select = Bool.xor (root.fold select) (select e) := by
  unfold Fits at fits
  by_cases pos : 0 ≤ e
  · have proper : e.toNat < 2^width := by omega
    simp only [fold,toggle,if_pos pos,Root.fold_toggle _ _ _ _ proper,Nat.zero_add,Int.toNat_of_nonneg pos]
    exact xor_swap _ _ _
  · have proper : (-e-1).toNat < 2^width := by omega
    simp only [fold,toggle,if_neg pos,Root.fold_toggle _ _ _ _ proper,Nat.zero_add,Bool.xor_assoc]
    rw [show (-1-(((-e-1).toNat : Nat) : Int)) = e by omega]

end CVLab.PersistentEndpointParity
