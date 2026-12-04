import CVLab.BinaryCutObjective
import CVLab.NamedBalancedFold

namespace CVLab.FiniteCapacityFlow.BinaryCut

def Table.fromFn (cost : Bool → Bool → Nat) : Table :=
  ⟨cost false false,cost false true,cost true false,cost true true⟩

@[simp] theorem Table.eval_fromFn (cost : Bool → Bool → Nat) (a b : Bool) :
    (fromFn cost).eval a b = cost a b := by cases a <;> cases b <;> rfl

theorem Table.ext_eval {a b : Table} (same : ∀ x y, a.eval x y = b.eval x y) : a = b := by
  have ff := same false false
  have ft := same false true
  have tf := same true false
  have tt := same true true
  cases a
  cases b
  simp_all [Table.eval]

/-- Compose adjacent losses by minimizing over their single shared Boolean letter. -/
def Table.mul (left right : Table) : Table :=
  fromFn fun a b => min (left.eval a false+right.eval false b) (left.eval a true+right.eval true b)

@[simp] theorem Table.mul_eval (left right : Table) (a b : Bool) :
    (left.mul right).eval a b = min (left.eval a false+right.eval false b) (left.eval a true+right.eval true b) :=
  eval_fromFn _ _ _

def Table.middle (left right : Table) (a b : Bool) : Bool :=
  decide (left.eval a true+right.eval true b < left.eval a false+right.eval false b)

theorem Table.mul_lower (left right : Table) (a b m : Bool) :
    (left.mul right).eval a b ≤ left.eval a m+right.eval m b := by
  rw [mul_eval]
  cases m
  · exact Nat.min_le_left ..
  · exact Nat.min_le_right ..

theorem Table.mul_attained (left right : Table) (a b : Bool) :
    (left.mul right).eval a b =
      left.eval a (left.middle right a b)+right.eval (left.middle right a b) b := by
  rw [mul_eval]
  unfold middle
  by_cases better : left.eval a true+right.eval true b < left.eval a false+right.eval false b
  · rw [decide_eq_true better]
    exact Nat.min_eq_right (by omega)
  · rw [decide_eq_false better]
    exact Nat.min_eq_left (by omega)

theorem Table.mul_assoc (a b c : Table) : (a.mul b).mul c = a.mul (b.mul c) := by
  apply Table.ext_eval
  intro x y
  simp only [mul_eval]
  omega

namespace CostPath

private inductive Tree where
  | edge (table : Table)
  | branch (left right : Tree) (width : Nat) (summary : Table) (order : Bool × Bool)

private def Tree.width : Tree → Nat
  | .edge _ => 1
  | .branch _ _ width _ _ => width

private def Tree.summary : Tree → Table
  | .edge f => f
  | .branch _ _ _ summary _ => summary

/-- Whether the least witness ending in true precedes the least one ending in false,
    separately for each fixed starting letter. -/
private def Tree.trueFirst : Tree → Bool → Bool
  | .edge _,_ => false
  | .branch _ _ _ _ order,a => if a then order.2 else order.1

private def Tree.canonicalMiddle (left right : Tree) (a b : Bool) : Bool :=
  let falseCost := left.summary.eval a false+right.summary.eval false b
  let one := left.summary.eval a true+right.summary.eval true b
  decide (one < falseCost) || (decide (one = falseCost) && left.trueFirst a)

private theorem Tree.canonicalMiddle_attains (left right : Tree) (a b : Bool) :
    (left.summary.mul right.summary).eval a b =
      left.summary.eval a (left.canonicalMiddle right a b)+right.summary.eval (left.canonicalMiddle right a b) b := by
  rw [Table.mul_eval]
  unfold Tree.canonicalMiddle
  dsimp only
  by_cases better : left.summary.eval a true+right.summary.eval true b <
      left.summary.eval a false+right.summary.eval false b
  · simp [better,Nat.min_eq_right (Nat.le_of_lt better)]
  · by_cases same : left.summary.eval a true+right.summary.eval true b =
        left.summary.eval a false+right.summary.eval false b
    · cases h : left.trueFirst a <;> simp [better,same,h]
    · have le : left.summary.eval a false+right.summary.eval false b ≤
          left.summary.eval a true+right.summary.eval true b := by omega
      simp [better,same,Nat.min_eq_left le]

private def Tree.joinRank (left right : Tree) (a : Bool) : Bool :=
  let lastFalse := left.canonicalMiddle right a false
  let lastTrue := left.canonicalMiddle right a true
  if lastTrue = lastFalse then right.trueFirst lastTrue else lastTrue == left.trueFirst a

private def Tree.link (l r : Tree) : Tree :=
  .branch l r (l.width+r.width) (l.summary.mul r.summary) (l.joinRank r false,l.joinRank r true)

private def Tree.Good : Tree → Prop
  | .edge _ => True
  | .branch l r width summary order =>
    Good l ∧ Good r ∧ width = l.width+r.width ∧ summary = l.summary.mul r.summary ∧
      order = (l.joinRank r false,l.joinRank r true)

private theorem Tree.link_good (l r : Tree) (left : l.Good) (right : r.Good) : (l.link r).Good :=
  ⟨left,right,rfl,rfl,rfl⟩

/-- A nonempty path of binary factors with cached length and minimum conditional costs. -/
structure Program where
  private tree : Tree
  private certified : tree.Good

def Program.width (p : Program) : Nat := p.tree.width

def Program.summary (p : Program) : Table := p.tree.summary

def Program.edge (f : Table) : Program := ⟨.edge f,trivial⟩

def Program.join (left right : Program) : Program :=
  ⟨left.tree.link right.tree,Tree.link_good _ _ left.certified right.certified⟩

@[simp] theorem Program.width_edge (f : Table) : (edge f).width = 1 := rfl
@[simp] theorem Program.width_join (l r : Program) : (l.join r).width = l.width+r.width := rfl
@[simp] theorem Program.summary_edge (f : Table) : (edge f).summary = f := rfl
@[simp] theorem Program.summary_join (l r : Program) : (l.join r).summary = l.summary.mul r.summary := rfl

private theorem Tree.width_pos (tree : Tree) (ok : tree.Good) : 0 < tree.width := by
  induction tree with
  | edge => exact Nat.zero_lt_one
  | branch l r w f order ihl ihr =>
    obtain ⟨left,right,h,_⟩ := ok
    change 0 < w
    rw [h]
    exact Nat.add_pos_left (ihl left) _

theorem Program.width_pos (p : Program) : 0 < p.width := p.tree.width_pos p.certified

private def Tree.flatten : Tree → List Table
  | .edge f => [f]
  | .branch l r _ _ _ => flatten l++flatten r

def Program.flatten (p : Program) : List Table := p.tree.flatten

@[simp] theorem Program.flatten_edge (f : Table) : (edge f).flatten = [f] := rfl
@[simp] theorem Program.flatten_join (l r : Program) : (l.join r).flatten = l.flatten++r.flatten := rfl

private theorem Tree.flatten_length (tree : Tree) (ok : tree.Good) : tree.flatten.length = tree.width := by
  induction tree with
  | edge => rfl
  | branch l r w f order ihl ihr =>
    obtain ⟨left,right,h,_⟩ := ok
    simp [Tree.flatten,Tree.width,h,ihl left,ihr right]

@[simp] theorem Program.flatten_length (p : Program) : p.flatten.length = p.width :=
  p.tree.flatten_length p.certified

/-- Reference energy of an ordered list of factors on one assignment of all its letters. -/
def energy : List Table → (Nat → Bool) → Nat
  | [],_ => 0
  | f::rest,word => f.eval (word 0) (word 1)+energy rest (fun i => word (i+1))

theorem energy_congr (tables : List Table) (x y : Nat → Bool) (same : ∀ i, i ≤ tables.length → x i = y i) :
    energy tables x = energy tables y := by
  induction tables generalizing x y with
  | nil => rfl
  | cons f rest ih =>
    rw [energy,energy,same 0 (by simp),same 1 (by simp)]
    rw [ih _ _ (fun i bound => same (i+1) (by simp; omega))]

theorem energy_append (left right : List Table) (word : Nat → Bool) :
    energy (left++right) word = energy left word + energy right (fun i => word (left.length+i)) := by
  induction left generalizing word with
  | nil => simp [energy]
  | cons f rest ih =>
    simp only [List.cons_append,energy,ih,List.length_cons,Nat.add_assoc]
    simp only [Nat.add_comm 1]

private abbrev Selector := Tree → Tree → Bool → Bool → Bool

private def Tree.letter (choose : Selector) : Tree → Bool → Bool → Nat → Bool
  | .edge _,a,b,i => if i = 0 then a else b
  | .branch left right _ _ _,a,b,i =>
    let mid := choose left right a b
    if i ≤ left.width then letter choose left a mid i else letter choose right mid b (i-left.width)

private def localMiddle (left right : Tree) (a b : Bool) : Bool :=
  left.summary.middle right.summary a b

/-- Original local tie rule. Use `canonicalLetter` for a witness invariant under reparenting. -/
def Program.letter (p : Program) (a b : Bool) (i : Nat) : Bool :=
  p.tree.letter localMiddle a b i

def Program.canonicalLetter (p : Program) (a b : Bool) (i : Nat) : Bool :=
  p.tree.letter Tree.canonicalMiddle a b i

private theorem Tree.letter_first (choose : Selector) (tree : Tree) (a b : Bool) :
    tree.letter choose a b 0 = a := by
  induction tree generalizing a b with
  | edge => rfl
  | branch l r w f order ihl _ => simp [Tree.letter,Nat.zero_le,ihl]

private theorem Tree.letter_last (choose : Selector) (tree : Tree) (ok : tree.Good) (a b : Bool) :
    tree.letter choose a b tree.width = b := by
  induction tree generalizing a b with
  | edge => rfl
  | branch l r w f order _ ihr =>
    obtain ⟨_,right,h,_⟩ := ok
    have q := r.width_pos right
    have beyond : ¬ w ≤ l.width := by omega
    change (if w ≤ l.width then l.letter choose a (choose l r a b) w
      else r.letter choose (choose l r a b) b (w-l.width)) = b
    rw [if_neg beyond,show w-l.width = r.width by omega,ihr right]

@[simp] theorem Program.letter_first (p : Program) (a b : Bool) : p.letter a b 0 = a := p.tree.letter_first _ a b
@[simp] theorem Program.letter_last (p : Program) (a b : Bool) : p.letter a b p.width = b :=
  p.tree.letter_last _ p.certified a b

@[simp] theorem Program.canonicalLetter_first (p : Program) (a b : Bool) : p.canonicalLetter a b 0 = a :=
  p.tree.letter_first _ a b

@[simp] theorem Program.canonicalLetter_last (p : Program) (a b : Bool) :
    p.canonicalLetter a b p.width = b := p.tree.letter_last _ p.certified a b

private theorem Tree.energy_lower (tree : Tree) (ok : tree.Good) (word : Nat → Bool) :
    tree.summary.eval (word 0) (word tree.width) ≤ energy tree.flatten word := by
  induction tree generalizing word with
  | edge => simp [Tree.flatten,Tree.summary,Tree.width,energy]
  | branch l r w f order ihl ihr =>
    obtain ⟨left,right,h,model,_⟩ := ok
    have a := ihl left word
    have b := ihr right (fun i => word (l.width+i))
    simp only [Tree.summary,Tree.width,h,model,Tree.flatten,energy_append,l.flatten_length left,Nat.add_zero]
    exact Nat.le_trans (Table.mul_lower _ _ _ _ (word l.width)) (Nat.add_le_add a b)

theorem Program.energy_lower (p : Program) (word : Nat → Bool) :
    p.summary.eval (word 0) (word p.width) ≤ energy p.flatten word := p.tree.energy_lower p.certified word

private theorem Tree.letter_prefix (choose : Selector) (l r : Tree) (w : Nat) (table : Table)
    (order : Bool × Bool) (a b : Bool) (i : Nat) (within : i ≤ l.width) :
    (Tree.branch l r w table order).letter choose a b i = l.letter choose a (choose l r a b) i := by
  simp [Tree.letter,within]

private theorem Tree.letter_suffix (choose : Selector) (l r : Tree) (w : Nat) (table : Table)
    (order : Bool × Bool) (left : l.Good) (a b : Bool) (i : Nat) :
    (Tree.branch l r w table order).letter choose a b (l.width+i) = r.letter choose (choose l r a b) b i := by
  by_cases zero : i = 0
  · subst i
    simp [Tree.letter,Tree.letter_first,l.letter_last choose left]
  · have after : ¬ l.width+i ≤ l.width := by omega
    simp [Tree.letter,after,Nat.add_sub_cancel_left]

private theorem Tree.energy_letter (choose : Selector)
    (attains : ∀ (l r : Tree) (a b : Bool), (l.summary.mul r.summary).eval a b =
      l.summary.eval a (choose l r a b)+r.summary.eval (choose l r a b) b)
    (tree : Tree) (ok : tree.Good) (a b : Bool) :
    energy tree.flatten (tree.letter choose a b) = tree.summary.eval a b := by
  induction tree generalizing a b with
  | edge => simp [Tree.flatten,Tree.letter,Tree.summary,energy]
  | branch l r w table order ihl ihr =>
    obtain ⟨left,right,_,model,_⟩ := ok
    let mid := choose l r a b
    let full : Nat → Bool := (Tree.branch l r w table order).letter choose a b
    have first : energy l.flatten full = energy l.flatten (l.letter choose a mid) :=
      energy_congr _ _ _ (fun i within => Tree.letter_prefix _ _ _ _ _ _ _ _ _
        (l.flatten_length left ▸ within))
    have last : (fun i => full (l.width+i)) = r.letter choose mid b :=
      funext (Tree.letter_suffix _ _ _ _ _ _ left a b)
    change energy (l.flatten++r.flatten) full = table.eval a b
    rw [energy_append,l.flatten_length left,first,last,ihl left,ihr right,model]
    exact (attains l r a b).symm

theorem Program.energy_letter (p : Program) (a b : Bool) :
    energy p.flatten (p.letter a b) = p.summary.eval a b :=
  p.tree.energy_letter _ (fun l r => Table.mul_attained l.summary r.summary) p.certified a b

theorem Program.energy_canonicalLetter (p : Program) (a b : Bool) :
    energy p.flatten (p.canonicalLetter a b) = p.summary.eval a b :=
  p.tree.energy_letter _ Tree.canonicalMiddle_attains p.certified a b

/-- The first unequal letter is false in the earlier word and true in the later word. -/
def Earlier (width : Nat) (x y : Nat → Bool) : Prop :=
  ∃ i, i ≤ width ∧ x i = false ∧ y i = true ∧ ∀ j, j < i → x j = y j

def LexLE (width : Nat) (x y : Nat → Bool) : Prop :=
  (∀ i, i ≤ width → x i = y i) ∨ Earlier width x y

private theorem Earlier.within {n m : Nat} {x y : Nat → Bool} (h : Earlier n x y) (bound : n ≤ m) :
    Earlier m x y := by
  obtain ⟨i,atMost,zero,one,same⟩ := h
  exact ⟨i,Nat.le_trans atMost bound,zero,one,same⟩

private theorem Earlier.copy {n : Nat} {x y x' y' : Nat → Bool} (h : Earlier n x y)
    (left : ∀ i, i ≤ n → x' i = x i) (right : ∀ i, i ≤ n → y' i = y i) : Earlier n x' y' := by
  obtain ⟨i,inside,zero,one,initial⟩ := h
  refine ⟨i,inside,(left i inside).trans zero,(right i inside).trans one,?_⟩
  intro j before
  have bound : j ≤ n := by omega
  exact (left j bound).trans ((initial j before).trans (right j bound).symm)

private theorem LexLE.copy {n : Nat} {x y x' y' : Nat → Bool} (h : LexLE n x y)
    (left : ∀ i, i ≤ n → x' i = x i) (right : ∀ i, i ≤ n → y' i = y i) : LexLE n x' y' := by
  rcases h with tied | strictly
  · exact .inl (fun i bound => (left i bound).trans ((tied i bound).trans (right i bound).symm))
  · exact .inr (strictly.copy left right)

private theorem Earlier.trans_le {n : Nat} {x y z : Nat → Bool} (first : Earlier n x y) (second : LexLE n y z) :
    Earlier n x z := by
  rcases second with same | earlier
  · exact first.copy (fun _ _ => rfl) (fun i bound => (same i bound).symm)
  · obtain ⟨i,ibound,xi,yi,head⟩ := first
    obtain ⟨j,jbound,yj,zj,tail⟩ := earlier
    rcases Nat.lt_trichotomy i j with before | equal | after
    · exact ⟨i,ibound,xi,(tail i before).symm.trans yi,fun k h => (head k h).trans (tail k (by omega))⟩
    · subst j
      rw [yi] at yj
      contradiction
    · exact ⟨j,jbound,(head j after).trans yj,zj,fun k h => (head k (by omega)).trans (tail k h)⟩

private theorem Earlier.not_reverse {n : Nat} {x y : Nat → Bool} (first : Earlier n x y) (back : LexLE n y x) :
    False := by
  obtain ⟨i,_,zero,one,_⟩ := first.trans_le back
  rw [zero] at one
  contradiction

private theorem Earlier.shift {left right : Nat} {x y : Nat → Bool}
    (initial : ∀ i, i ≤ left → x i = y i)
    (later : Earlier right (fun i => x (left+i)) (fun i => y (left+i))) : Earlier (left+right) x y := by
  obtain ⟨i,inside,zero,one,head⟩ := later
  refine ⟨left+i,by omega,zero,one,?_⟩
  intro j prev
  by_cases early : j ≤ left
  · exact initial j early
  · have lifted := head (j-left) (by omega)
    dsimp only at lifted
    rwa [show left+(j-left) = j by omega] at lifted

private theorem LexLE.combine {left right : Nat} {x y : Nat → Bool} (initial : LexLE left x y)
    (suffix : LexLE right (fun i => x (left+i)) (fun i => y (left+i))) : LexLE (left+right) x y := by
  rcases initial with same | seen
  · rcases suffix with equal | later
    · left
      intro j inside
      by_cases early : j ≤ left
      · exact same j early
      · have matched := equal (j-left) (by omega)
        dsimp only at matched
        rwa [show left+(j-left) = j by omega] at matched
    · exact .inr (later.shift same)
  · exact .inr (seen.within (by omega))

private abbrev Tree.canonical (tree : Tree) := tree.letter Tree.canonicalMiddle

private def Tree.Ranked (tree : Tree) : Prop :=
  ∀ a, Earlier tree.width (tree.canonical a (tree.trueFirst a)) (tree.canonical a (!tree.trueFirst a))

private theorem Tree.ranked (tree : Tree) (good : tree.Good) : tree.Ranked := by
  induction tree with
  | edge table =>
    intro a
    refine ⟨1,Nat.le_refl 1,rfl,rfl,?_⟩
    intro j before
    have zero : j = 0 := by omega
    subst j
    rfl
  | branch l r w table order ihl ihr =>
    obtain ⟨lg,rg,length,_,stored⟩ := good
    intro a
    let tree := Tree.branch l r w table order
    let leftEnd := l.canonicalMiddle r a false
    let rightEnd := l.canonicalMiddle r a true
    let prefer := tree.trueFirst a
    let x := tree.canonical a prefer
    let y := tree.canonical a (!prefer)
    have width : tree.width = l.width+r.width := length
    have computed : prefer = if rightEnd = leftEnd then r.trueFirst rightEnd else rightEnd == l.trueFirst a := by
      cases a <;> simp [prefer,tree,Tree.trueFirst,stored,Tree.joinRank,leftEnd,rightEnd]
    have selected (b : Bool) : l.canonicalMiddle r a b = if b then rightEnd else leftEnd := by cases b <;> rfl
    have xPre (i : Nat) (inside : i ≤ l.width) :
        x i = l.canonical a (l.canonicalMiddle r a prefer) i :=
      Tree.letter_prefix _ _ _ _ _ _ _ _ _ inside
    have yPre (i : Nat) (inside : i ≤ l.width) :
        y i = l.canonical a (l.canonicalMiddle r a (!prefer)) i :=
      Tree.letter_prefix _ _ _ _ _ _ _ _ _ inside
    have xSuf (i : Nat) :
        x (l.width+i) = r.canonical (l.canonicalMiddle r a prefer) prefer i :=
      Tree.letter_suffix _ _ _ _ _ _ lg a prefer i
    have ySuf (i : Nat) :
        y (l.width+i) = r.canonical (l.canonicalMiddle r a (!prefer)) (!prefer) i :=
      Tree.letter_suffix _ _ _ _ _ _ lg a (!prefer) i
    change Earlier tree.width x y
    rw [width]
    by_cases same : rightEnd = leftEnd
    · have pickEq : prefer = r.trueFirst rightEnd := by simpa only [if_pos same] using computed
      have always (b : Bool) : l.canonicalMiddle r a b = rightEnd := by cases b <;> simp [selected,same]
      have initial (i : Nat) (inside : i ≤ l.width) : x i = y i := by
        rw [xPre i inside,yPre i inside,always,always]
      have better := ihr rg rightEnd
      have shifted : Earlier r.width (fun i => x (l.width+i)) (fun i => y (l.width+i)) := by
        apply better.copy
        · intro i _
          rw [xSuf,always,pickEq]
        · intro i _
          rw [ySuf,always,pickEq]
      exact shifted.shift initial
    · have pickEq : prefer = (rightEnd == l.trueFirst a) := by simpa only [if_neg same] using computed
      have pos : ∀ (f t a : Bool), t ≠ f → (if t == a then t else f) = a := by decide
      have neg : ∀ (f t a : Bool), t ≠ f → (if !(t == a) then t else f) = !a := by decide
      have first : l.canonicalMiddle r a prefer = l.trueFirst a := by
        rw [selected,pickEq]
        exact pos _ _ _ same
      have second : l.canonicalMiddle r a (!prefer) = !l.trueFirst a := by
        rw [selected,pickEq]
        exact neg _ _ _ same
      have better := ihl lg a
      have earlier : Earlier l.width x y := by
        apply better.copy
        · intro i inside
          rw [xPre i inside,first]
        · intro i inside
          rw [yPre i inside,second]
      exact earlier.within (by omega)

private theorem Tree.middle_on_tie (l r : Tree) (a b k : Bool)
    (different : k ≠ l.canonicalMiddle r a b)
    (tied : (l.summary.mul r.summary).eval a b = l.summary.eval a k+r.summary.eval k b) :
    l.canonicalMiddle r a b = l.trueFirst a := by
  have best := l.canonicalMiddle_attains r a b
  have equal : l.summary.eval a true+r.summary.eval true b = l.summary.eval a false+r.summary.eval false b := by
    cases chosen : l.canonicalMiddle r a b <;> cases k <;> simp [chosen] at different best tied <;> omega
  simp [Tree.canonicalMiddle,equal]

private theorem Tree.canonical_minimal (tree : Tree) (good : tree.Good) (a b : Bool) (word : Nat → Bool)
    (first : word 0 = a) (last : word tree.width = b)
    (optimum : energy tree.flatten word = tree.summary.eval a b) :
    LexLE tree.width (tree.canonical a b) word := by
  induction tree generalizing a b word with
  | edge table =>
    left
    intro i bound
    change i ≤ 1 at bound
    change word 1 = b at last
    have index : i = 0 ∨ i = 1 := by omega
    rcases index with rfl | rfl
    · exact first.symm
    · exact last.symm
  | branch l r w table order ihl ihr =>
    obtain ⟨lg,rg,width,model,_⟩ := good
    let mid := l.canonicalMiddle r a b
    let cut := word l.width
    let result := (Tree.branch l r w table order).canonical a b
    let shifted := fun i => word (l.width+i)
    have rightLast : shifted r.width = b := by
      change word w = b at last
      simpa only [shifted,← width] using last
    have exactSum : energy l.flatten word+energy r.flatten shifted = (l.summary.mul r.summary).eval a b := by
      simpa only [Tree.flatten,energy_append,l.flatten_length lg,Tree.summary,model] using optimum
    have lowerLeft := l.energy_lower lg word
    have lowerRight := r.energy_lower rg shifted
    rw [first] at lowerLeft
    change l.summary.eval a cut ≤ energy l.flatten word at lowerLeft
    have startRight : shifted 0 = cut := by simp [shifted,cut]
    rw [startRight,rightLast] at lowerRight
    have lowerRoot := Table.mul_lower l.summary r.summary a b cut
    have optLeft : energy l.flatten word = l.summary.eval a cut := by omega
    have optRight : energy r.flatten shifted = r.summary.eval cut b := by omega
    have minLeft := ihl lg a cut word first rfl optLeft
    have minRight := ihr rg cut b shifted startRight rightLast optRight
    have resultLeft (i : Nat) (bound : i ≤ l.width) : result i = l.canonical a mid i :=
      Tree.letter_prefix _ _ _ _ _ _ _ _ _ bound
    have resultRight (i : Nat) : result (l.width+i) = r.canonical mid b i :=
      Tree.letter_suffix _ _ _ _ _ _ lg a b i
    change LexLE w result word
    rw [width]
    by_cases same : mid = cut
    · have earlierLeft : LexLE l.width result word :=
        minLeft.copy (fun i bound => by rw [resultLeft i bound,same]) (fun _ _ => rfl)
      have earlierRight : LexLE r.width (fun i => result (l.width+i)) shifted :=
        minRight.copy (fun i _ => by rw [resultRight,same]) (fun _ _ => rfl)
      exact earlierLeft.combine earlierRight
    · have tied : (l.summary.mul r.summary).eval a b = l.summary.eval a cut+r.summary.eval cut b := by omega
      have chosen : mid = l.trueFirst a := l.middle_on_tie r a b cut (Ne.symm same) tied
      have other : cut = !l.trueFirst a := by
        have diff : cut ≠ l.trueFirst a := by rw [← chosen]; exact Ne.symm same
        exact (by decide : ∀ x y : Bool, x ≠ y → x = !y) _ _ diff
      have ranked := l.ranked lg a
      have earlier : Earlier l.width result (l.canonical a cut) := by
        apply ranked.copy
        · intro i bound
          rw [resultLeft i bound,chosen]
        · intro i _
          rw [other]
      exact .inr ((earlier.trans_le minLeft).within (by omega))

theorem Program.canonical_minimal (p : Program) (a b : Bool) (word : Nat → Bool)
    (first : word 0 = a) (last : word p.width = b) (optimum : energy p.flatten word = p.summary.eval a b) :
    LexLE p.width (p.canonicalLetter a b) word :=
  p.tree.canonical_minimal p.certified _ _ _ first last optimum

theorem Program.summary_of_flatten (p q : Program) (same : p.flatten = q.flatten) : p.summary = q.summary := by
  have width : p.width = q.width := by simpa using congrArg List.length same
  apply Table.ext_eval
  intro a b
  apply Nat.le_antisymm
  · have lower := p.energy_lower (q.canonicalLetter a b)
    simpa only [width,canonicalLetter_first,canonicalLetter_last,same,energy_canonicalLetter] using lower
  · have lower := q.energy_lower (p.canonicalLetter a b)
    simpa only [← width,canonicalLetter_first,canonicalLetter_last,← same,energy_canonicalLetter] using lower

/-- Ordered factor equality gives letter-for-letter equality of the canonical optimum. -/
theorem Program.canonicalLetter_of_flatten (p q : Program) (same : p.flatten = q.flatten) (a b : Bool) :
    ∀ i, i ≤ p.width → p.canonicalLetter a b i = q.canonicalLetter a b i := by
  have width : p.width = q.width := by simpa using congrArg List.length same
  have summary := p.summary_of_flatten q same
  have pBefore := p.canonical_minimal a b (q.canonicalLetter a b)
    (q.canonicalLetter_first _ _) (by rw [width,canonicalLetter_last])
    (by rw [same,summary,energy_canonicalLetter])
  have qBefore := q.canonical_minimal a b (p.canonicalLetter a b)
    (p.canonicalLetter_first _ _) (by rw [← width,canonicalLetter_last])
    (by rw [← same,← summary,energy_canonicalLetter])
  rw [← width] at qBefore
  exact pBefore.elim id (fun earlier => False.elim (earlier.not_reverse qBefore))

private def Tree.height : Tree → Nat
  | .edge _ => 1
  | .branch l r _ _ _ => max (height l) (height r)+1

def Program.height (p : Program) : Nat := p.tree.height

@[simp] theorem Program.height_edge (f : Table) : (edge f).height = 1 := rfl
@[simp] theorem Program.height_join (l r : Program) : (l.join r).height = max l.height r.height+1 := rfl

private def Tree.visits : Tree → Nat → Nat
  | .edge _,_ => 1
  | .branch l r _ _ _,i =>
    1 + if i ≤ l.width then visits l i else visits r (i-l.width)

def Program.letterVisits (p : Program) (i : Nat) : Nat := p.tree.visits i

private theorem Tree.visits_le (tree : Tree) (i : Nat) : tree.visits i ≤ tree.height := by
  induction tree generalizing i with
  | edge => exact Nat.le_refl _
  | branch l r w table order ihl ihr =>
    by_cases left : i ≤ l.width
    · have bound := Nat.le_trans (ihl i) (Nat.le_max_left l.height r.height)
      simp only [Tree.visits,Tree.height,if_pos left]
      omega
    · have bound := Nat.le_trans (ihr (i-l.width)) (Nat.le_max_right l.height r.height)
      simp only [Tree.visits,Tree.height,if_neg left]
      omega

theorem Program.letterVisits_le (p : Program) (i : Nat) : p.letterVisits i ≤ p.height := p.tree.visits_le i

private def Tree.replace (table : Table) : Tree → Nat → Tree
  | .edge old,i => .edge (if i = 0 then table else old)
  | .branch l r _ _ _,i =>
    if i < l.width then (replace table l i).link r else l.link (replace table r (i-l.width))

private theorem Tree.replace_spec (tree : Tree) (ok : tree.Good) (i : Nat) (table : Table) :
    (tree.replace table i).Good ∧ (tree.replace table i).width = tree.width ∧
      (tree.replace table i).height = tree.height ∧ (tree.replace table i).flatten = tree.flatten.set i table := by
  induction tree generalizing i with
  | edge old =>
    cases i <;> simp [Tree.replace,Tree.Good,Tree.width,Tree.height,Tree.flatten,List.set]
  | branch l r w f order ihl ihr =>
    obtain ⟨left,right,width,_,_⟩ := ok
    by_cases inside : i < l.width
    · obtain ⟨good,span,depth,flat⟩ := ihl left i
      have bound : i < l.flatten.length := (l.flatten_length left).symm ▸ inside
      rw [Tree.replace,if_pos inside]
      refine ⟨Tree.link_good _ _ good right,?_,?_,?_⟩
      · change (l.replace table i).width+r.width = w
        rw [span,width]
      · change max (l.replace table i).height r.height+1 = max l.height r.height+1
        rw [depth]
      · change (l.replace table i).flatten++r.flatten = (l.flatten++r.flatten).set i table
        rw [flat,List.set_append_left _ _ bound]
    · obtain ⟨good,span,depth,flat⟩ := ihr right (i-l.width)
      have bound : l.flatten.length ≤ i := by rw [l.flatten_length left]; omega
      rw [Tree.replace,if_neg inside]
      refine ⟨Tree.link_good _ _ left good,?_,?_,?_⟩
      · change l.width+(r.replace table (i-l.width)).width = w
        rw [span,width]
      · change max l.height (r.replace table (i-l.width)).height+1 = max l.height r.height+1
        rw [depth]
      · change l.flatten++(r.replace table (i-l.width)).flatten = (l.flatten++r.flatten).set i table
        rw [flat,List.set_append_right _ _ bound,l.flatten_length left]

/-- Replace one factor by its original ordinal. The untouched siblings remain shared. -/
def Program.replace (p : Program) (i : Nat) (table : Table) : Option Program :=
  if i < p.width then some ⟨p.tree.replace table i,(p.tree.replace_spec p.certified i table).1⟩ else none

theorem Program.replace_isSome (p : Program) (i : Nat) (table : Table) :
    (p.replace i table).isSome = true ↔ i < p.width := by
  by_cases inside : i < p.width <;> simp [Program.replace,inside]

theorem Program.replace_exact (p next : Program) (i : Nat) (table : Table)
    (found : p.replace i table = some next) :
    next.width = p.width ∧ next.height = p.height ∧ next.flatten = p.flatten.set i table := by
  unfold Program.replace at found
  split at found
  · obtain rfl := Option.some.inj found
    exact (p.tree.replace_spec p.certified i table).2
  · contradiction

private def Tree.replaceVisits : Tree → Nat → Nat
  | .edge _,_ => 1
  | .branch l r _ _ _,i =>
    1 + if i < l.width then replaceVisits l i else replaceVisits r (i-l.width)

def Program.replaceVisits (p : Program) (i : Nat) : Nat :=
  if i < p.width then p.tree.replaceVisits i else 0

theorem Program.replaceVisits_le (p : Program) (i : Nat) : p.replaceVisits i ≤ p.height := by
  have bound (t : Tree) (i : Nat) : t.replaceVisits i ≤ t.height := by
    induction t generalizing i with
    | edge => exact Nat.le_refl _
    | branch l r w table order ihl ihr =>
      simp only [Tree.replaceVisits,Tree.height]
      split
      · have edge := Nat.le_trans (ihl i) (Nat.le_max_left l.height r.height)
        omega
      · have edge := Nat.le_trans (ihr (i-l.width)) (Nat.le_max_right l.height r.height)
        omega
  unfold Program.replaceVisits
  split
  · exact bound _ _
  · exact Nat.zero_le _

/-- Ordered list semantics for an ordinal batch. The last write to a position wins. -/
def replay {A : Type} (original : List A) (edits : List (Nat × A)) : List A :=
  edits.foldl (fun state (i,value) => state.set i value) original

@[simp] theorem replay_nil {A : Type} (original : List A) : replay original [] = original := rfl

@[simp] theorem replay_cons {A : Type} (original : List A) (edit : Nat × A) (rest : List (Nat × A)) :
    replay original (edit::rest) = replay (original.set edit.1 edit.2) rest := rfl

theorem replay_map {A B : Type} (f : A → B) (original : List A) (edits : List (Nat × A)) :
    (replay original edits).map f = replay (original.map f) (edits.map fun (i,x) => (i,f x)) := by
  induction edits generalizing original with
  | nil => rfl
  | cons e rest ih => simp [ih]

private def before {A : Type} (width : Nat) (edits : List (Nat × A)) : List (Nat × A) :=
  edits.filter fun edit => edit.1 < width

private def after {A : Type} (width : Nat) (edits : List (Nat × A)) : List (Nat × A) :=
  edits.filterMap fun (i,x) => if i < width then none else some (i-width,x)

private theorem partition_length {A : Type} (width : Nat) (edits : List (Nat × A)) :
    (before width edits).length+(after width edits).length = edits.length := by
  induction edits with
  | nil => rfl
  | cons edit rest ih =>
    obtain ⟨i,x⟩ := edit
    by_cases near : i < width
    · simp [before,after,near] at ih ⊢
      omega
    · simp [before,after,near] at ih ⊢
      omega

private theorem replay_append {A : Type} (edits : List (Nat × A)) (left right : List A) :
    replay (left++right) edits = replay left (before left.length edits) ++ replay right (after left.length edits) := by
  induction edits generalizing left right with
  | nil => rfl
  | cons edit rest ih =>
    obtain ⟨i,x⟩ := edit
    by_cases near : i < left.length
    · rw [replay_cons,List.set_append_left _ _ near,ih]
      simp [before,after,near]
    · have far : left.length ≤ i := by omega
      rw [replay_cons,List.set_append_right _ _ far,ih]
      simp [before,after,near]

private def editLeaf (old : Table) (edits : List (Nat × Table)) : Table :=
  edits.foldl (fun prior (i,x) => if i = 0 then x else prior) old

private theorem editLeaf_exact (old : Table) (edits : List (Nat × Table)) :
    [editLeaf old edits] = replay [old] edits := by
  induction edits generalizing old with
  | nil => rfl
  | cons edit rest ih =>
    obtain ⟨i,x⟩ := edit
    cases i <;> simp [editLeaf,List.set] at ih ⊢ <;> exact ih _

/-- An edit trace records changed branches and uses a single marker for an unchanged subtree. -/
private inductive Cover where
  | keep
  | leaf
  | fork (left right : Cover)

private def Cover.Align : Cover → Tree → Tree → Prop
  | .keep,x,y => x = y
  | .leaf,.edge _,.edge _ => True
  | .fork l r,.branch x y _ _ _,.branch x' y' _ _ _ => Align l x x' ∧ Align r y y'
  | _,_,_ => False

private def Cover.rebuilt : Cover → Nat
  | .keep => 0
  | .leaf => 1
  | .fork l r => 1+rebuilt l+rebuilt r

private def Tree.patch : Tree → List (Nat × Table) → Tree × Cover
  | tree,[] => (tree,.keep)
  | .edge old,edits@(_::_) => (.edge (editLeaf old edits),.leaf)
  | .branch l r _ _ _,edits@(_::_) =>
    let left := patch l (before l.width edits)
    let right := patch r (after l.width edits)
    (left.1.link right.1,.fork left.2 right.2)

private theorem Tree.patch_spec (tree : Tree) (ok : tree.Good) (edits : List (Nat × Table)) :
    let result := tree.patch edits
    result.1.Good ∧ result.1.width = tree.width ∧ result.1.height = tree.height ∧
      result.1.flatten = replay tree.flatten edits ∧ result.2.Align tree result.1 ∧
      result.2.rebuilt ≤ edits.length*tree.height := by
  induction tree generalizing edits with
  | edge old =>
    cases edits
    · exact ⟨ok,rfl,rfl,rfl,rfl,Nat.le_refl _⟩
    · exact ⟨trivial,rfl,rfl,editLeaf_exact _ _,trivial,Nat.succ_le_succ (Nat.zero_le _)⟩
  | branch l r w table order ihl ihr =>
    cases edits with
    | nil => exact ⟨ok,rfl,rfl,rfl,rfl,Nat.zero_le _⟩
    | cons e rest =>
      obtain ⟨lg,rg,width,_,_⟩ := ok
      let edits := e::rest
      let ls := before l.width edits
      let rs := after l.width edits
      let left := l.patch ls
      let right := r.patch rs
      obtain ⟨lGood,lWidth,lHeight,lFlat,lAlign,lCount⟩ := ihl lg ls
      obtain ⟨rGood,rWidth,rHeight,rFlat,rAlign,rCount⟩ := ihr rg rs
      change (left.1.link right.1).Good ∧ left.1.width+right.1.width = w ∧
        max left.1.height right.1.height+1 = max l.height r.height+1 ∧
        left.1.flatten++right.1.flatten = replay (l.flatten++r.flatten) edits ∧
        (left.2.Align l left.1 ∧ right.2.Align r right.1) ∧
        1+left.2.rebuilt+right.2.rebuilt ≤ edits.length*(max l.height r.height+1)
      refine ⟨Tree.link_good _ _ lGood rGood,by rw [lWidth,rWidth,width],by rw [lHeight,rHeight],?_,
        ⟨lAlign,rAlign⟩,?_⟩
      · rw [lFlat,rFlat,replay_append,l.flatten_length lg]
      · let h := max l.height r.height
        have enum : ls.length+rs.length = edits.length := partition_length l.width edits
        have lBound := Nat.le_trans lCount (Nat.mul_le_mul_left ls.length (Nat.le_max_left l.height r.height))
        have rBound := Nat.le_trans rCount (Nat.mul_le_mul_left rs.length (Nat.le_max_right l.height r.height))
        have rebuilt : left.2.rebuilt+right.2.rebuilt ≤ edits.length*h := by
          rw [← enum,Nat.add_mul]
          exact Nat.add_le_add lBound rBound
        change 1+left.2.rebuilt+right.2.rebuilt ≤ edits.length*(h+1)
        have positive : 0 < edits.length := by simp [edits]
        rw [Nat.mul_add,Nat.mul_one]
        omega

/-- A persistent batch carries a verified correspondence with its input tree. -/
structure Revision (base : Program) where
  next : Program
  private cover : Cover
  private aligned : cover.Align base.tree next.tree

def Revision.rebuilt {base : Program} (r : Revision base) : Nat := r.cover.rebuilt

/-- Check all original ordinals before applying the batch. Duplicate writes keep their input order. -/
def Program.patch (base : Program) (edits : List (Nat × Table)) : Option (Revision base) :=
  if edits.all (fun e => e.1 < base.width) then
    let result := base.tree.patch edits
    have spec := base.tree.patch_spec base.certified edits
    some ⟨⟨result.1,spec.1⟩,result.2,spec.2.2.2.2.1⟩
  else none

theorem Program.patch_isSome (base : Program) (edits : List (Nat × Table)) :
    (base.patch edits).isSome = true ↔ ∀ edit ∈ edits, edit.1 < base.width := by
  simp [Program.patch]

theorem Program.patch_exact (base : Program) (edits : List (Nat × Table)) (revision : Revision base)
    (found : base.patch edits = some revision) :
    revision.next.width = base.width ∧ revision.next.height = base.height ∧
      revision.next.flatten = replay base.flatten edits ∧ revision.rebuilt ≤ edits.length*base.height := by
  unfold Program.patch at found
  split at found
  · obtain rfl := Option.some.inj found
    obtain ⟨_,width,height,flat,_,work⟩ := base.tree.patch_spec base.certified edits
    exact ⟨width,height,flat,work⟩
  · contradiction

/-- The first difference in `[lo, hi)` among the `width` owned letters. -/
def FirstDifference (x y : Nat → Bool) (width lo hi : Nat) : Option Nat → Prop
  | none => ∀ i, lo ≤ i → i < hi → i < width → x i = y i
  | some i => lo ≤ i ∧ i < hi ∧ i < width ∧ x i ≠ y i ∧ ∀ j, lo ≤ j → j < i → x j = y j

theorem FirstDifference.congr {x y x' y' : Nat → Bool} {width lo hi : Nat} {hit : Option Nat}
    (found : FirstDifference x y width lo hi hit) (left : ∀ i, i < width → x i = x' i)
    (right : ∀ i, i < width → y i = y' i) : FirstDifference x' y' width lo hi hit := by
  cases hit with
  | none => exact fun i hlo hhi inside => (left i inside).symm.trans ((found i hlo hhi inside).trans (right i inside))
  | some i =>
    obtain ⟨hlo,hhi,inside,diff,prev⟩ := found
    refine ⟨hlo,hhi,inside,?_,?_⟩
    · rwa [← left i inside,← right i inside]
    · intro j hj early
      have within : j < width := by omega
      rw [← left j within,← right j within,prev j hj early]

private structure WindowSearch (x y : Nat → Bool) (width lo hi : Nat) where
  hit : Option Nat
  visits : Nat
  exactHit : FirstDifference x y width lo hi hit

private def WindowSearch.empty {x y : Nat → Bool} {width lo hi : Nat}
    (same : FirstDifference x y width lo hi none) : WindowSearch x y width lo hi := ⟨none,1,same⟩

private def WindowSearch.join {x y : Nat → Bool} {l r lo hi : Nat}
    (left : WindowSearch x y l lo hi)
    (right : Unit → WindowSearch (fun i => x (l+i)) (fun i => y (l+i)) r (lo-l) (hi-l)) :
    WindowSearch x y (l+r) lo hi :=
  match found : left.hit with
  | some i => ⟨some i,left.visits+1,by
      have first := left.exactHit
      rw [found] at first
      obtain ⟨a,b,c,d,e⟩ := first
      exact ⟨a,b,by omega,d,e⟩⟩
  | none =>
    let tail := right ()
    ⟨tail.hit.map (l+·),left.visits+tail.visits+1,by
      have skip := left.exactHit
      rw [found] at skip
      have rest := tail.exactHit
      cases h : tail.hit with
      | none =>
        rw [h] at rest
        change FirstDifference x y (l+r) lo hi none
        intro i a b c
        by_cases near : i < l
        · exact skip i a b near
        · simpa only [show l+(i-l) = i by omega] using rest (i-l) (by omega) (by omega) (by omega)
      | some i =>
        rw [h] at rest
        obtain ⟨a,b,c,d,e⟩ := rest
        change FirstDifference x y (l+r) lo hi (some (l+i))
        refine ⟨by omega,by omega,by omega,d,?_⟩
        intro j hlo early
        by_cases near : j < l
        · exact skip j hlo (by omega) near
        · simpa only [show l+(j-l) = j by omega] using e (j-l) (by omega) (by omega)⟩

private def WindowSearch.relabel {x y x' y' : Nat → Bool} {w w' lo hi : Nat}
    (search : WindowSearch x y w lo hi) (sameWidth : w = w')
    (left : ∀ i, i < w → x i = x' i) (right : ∀ i, i < w → y i = y' i) :
    WindowSearch x' y' w' lo hi :=
  ⟨search.hit,search.visits,sameWidth ▸ search.exactHit.congr left right⟩

private theorem Cover.width_eq (cover : Cover) {old next : Tree}
    (align : cover.Align old next) (og : old.Good) (ng : next.Good) : old.width = next.width := by
  induction cover generalizing old next with
  | keep => exact congrArg Tree.width align
  | leaf => cases old <;> cases next <;> first | rfl | contradiction
  | fork left right il ir =>
    cases old <;> cases next <;> try contradiction
    rename_i l r w t o l' r' w' t' o'
    obtain ⟨lg,rg,ow,_,_⟩ := og
    obtain ⟨lg',rg',nw,_,_⟩ := ng
    obtain ⟨ll,rr⟩ := align
    change w = w'
    rw [ow,nw,il ll lg lg',ir rr rg rg']

private def Cover.unchanged : Cover → Bool
  | .keep => true
  | _ => false

private theorem Cover.same_tree {cover : Cover} {old next : Tree}
    (align : cover.Align old next) (unchanged : cover.unchanged = true) : old = next := by
  cases cover <;> first | exact align | contradiction

private def Cover.children : Cover → Cover × Cover
  | .fork l r => (l,r)
  | _ => (.keep,.keep)

private theorem Cover.children_align {cover : Cover} {l r l' r' : Tree} {w w' : Nat} {t t' : Table}
    {o o' : Bool × Bool} (align : cover.Align (.branch l r w t o) (.branch l' r' w' t' o')) :
    cover.children.1.Align l l' ∧ cover.children.2.Align r r' := by
  cases cover with
  | keep => cases (show Tree.branch l r w t o = .branch l' r' w' t' o' from align); exact ⟨rfl,rfl⟩
  | leaf => contradiction
  | fork => exact align

private theorem Cover.edge_branch {cover : Cover} {x : Table} {l r : Tree} {w : Nat} {t : Table}
    {o : Bool × Bool} : ¬ cover.Align (.edge x) (.branch l r w t o) := by
  cases cover <;> simp [Cover.Align]

private theorem Cover.branch_edge {cover : Cover} {x : Table} {l r : Tree} {w : Nat} {t : Table}
    {o : Bool × Bool} : ¬ cover.Align (.branch l r w t o) (.edge x) := by
  cases cover <;> simp [Cover.Align]

private def Tree.difference (old next : Tree) (og : old.Good) (ng : next.Good)
    (cover : Cover) (align : cover.Align old next) (a b c d : Bool) (lo hi : Nat) :
    WindowSearch (fun i => old.canonical a b (i+1)) (fun i => next.canonical c d (i+1)) old.width lo hi :=
  if disjoint : hi ≤ lo ∨ old.width ≤ lo then
    .empty (fun _ _ _ _ => by omega)
  else if skip : cover.unchanged && (a == c) && (b == d) then
    .empty (by
      have hs : cover.unchanged = true ∧ a = c ∧ b = d := by simpa [and_assoc] using skip
      obtain ⟨kept,rfl,rfl⟩ := hs
      rw [cover.same_tree align kept]
      exact fun _ _ _ _ => rfl)
  else match old,next with
  | .edge x,.edge y =>
    if same : b = d then .empty (fun _ _ _ _ => by simp [Tree.letter,same])
    else ⟨some 0,1,by
      change ¬ (hi ≤ lo ∨ 1 ≤ lo) at disjoint
      exact ⟨by omega,by omega,show 0 < 1 from by decide,same,fun j _ early => (Nat.not_lt_zero j early).elim⟩⟩
  | .edge _,.branch .. => (Cover.edge_branch align).elim
  | .branch ..,.edge _ => (Cover.branch_edge align).elim
  | .branch l r w t o,.branch l' r' w' t' o' =>
    let cl := cover.children.1
    let cr := cover.children.2
    have ca := Cover.children_align align
    have lg : l.Good := og.1
    have rg : r.Good := og.2.1
    have ow : w = l.width+r.width := og.2.2.1
    have lg' : l'.Good := ng.1
    have rg' : r'.Good := ng.2.1
    have lw := cl.width_eq ca.1 lg lg'
    let mid := l.canonicalMiddle r a b
    let mid' := l'.canonicalMiddle r' c d
    let left := Tree.difference l l' lg lg' cl ca.1 a mid c mid' lo hi
    let first := left.relabel (w' := l.width) rfl
      (x' := fun i => (Tree.branch l r w t o).canonical a b (i+1))
      (y' := fun i => (Tree.branch l' r' w' t' o').canonical c d (i+1))
      (fun i valid => (Tree.letter_prefix _ _ _ _ _ _ _ _ _ (by omega)).symm)
      (fun i valid => (Tree.letter_prefix _ _ _ _ _ _ _ _ _ (by omega)).symm)
    let total := first.join (r := r.width) (fun () =>
      let right := Tree.difference r r' rg rg' cr ca.2 mid b mid' d (lo-l.width) (hi-l.width)
      right.relabel rfl
        (fun i _ => by
          rw [show l.width+i+1 = l.width+(i+1) by omega]
          exact (Tree.letter_suffix _ _ _ _ _ _ lg a b (i+1)).symm)
        (fun i _ => by
          rw [show l.width+i+1 = l'.width+(i+1) by omega]
          exact (Tree.letter_suffix _ _ _ _ _ _ lg' c d (i+1)).symm))
    total.relabel ow.symm (fun _ _ => rfl) (fun _ _ => rfl)
termination_by structural old

/-- Each ordinal owns its right endpoint. The initial letter is fixed by the caller. -/
def Revision.firstDifference {base : Program} (rev : Revision base) (a b c d : Bool) (lo hi : Nat) : Option Nat :=
  (base.tree.difference rev.next.tree base.certified rev.next.certified rev.cover rev.aligned a b c d lo hi).hit

def Revision.differenceVisits {base : Program} (rev : Revision base) (a b c d : Bool) (lo hi : Nat) : Nat :=
  (base.tree.difference rev.next.tree base.certified rev.next.certified rev.cover rev.aligned a b c d lo hi).visits

theorem Revision.firstDifference_exact {base : Program} (rev : Revision base) (a b c d : Bool) (lo hi : Nat) :
    FirstDifference (fun i => base.canonicalLetter a b (i+1)) (fun i => rev.next.canonicalLetter c d (i+1))
      base.width lo hi (rev.firstDifference a b c d lo hi) :=
  (base.tree.difference rev.next.tree base.certified rev.next.certified rev.cover rev.aligned a b c d lo hi).exactHit

theorem Revision.width_eq {base : Program} (rev : Revision base) : rev.next.width = base.width :=
  (rev.cover.width_eq rev.aligned base.certified rev.next.certified).symm

/-- Build an ordered path using the existing balanced fold. -/
def balance (tables : List Table) : Option Program :=
  (NamedBalancedFold.balanced tables).map (fun tree => tree.fold Program.join Program.edge)

theorem balance_flatten (tables : List Table) :
    (balance tables).toList.flatMap Program.flatten = tables := by
  have ordered := NamedBalancedFold.balanced_flat tables
  cases shaped : NamedBalancedFold.balanced tables with
  | none => simpa [balance,shaped] using ordered
  | some tree =>
    simp only [shaped,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil] at ordered
    simp only [balance,shaped,Option.map_some',Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [tree.fold_map Program.join Program.edge Program.flatten List.append (fun _ _ => rfl),tree.fold_append]
    change tree.flat.flatMap (fun f => [f]) = tables
    rw [List.flatMap_singleton',ordered]

theorem balance_height (tables : List Table) (p : Program) (found : balance tables = some p) :
    p.height ≤ NamedBalancedFold.levels tables.length+1 := by
  cases shaped : NamedBalancedFold.balanced tables with
  | none => simp [balance,shaped] at found
  | some tree =>
    have same : tree.fold Program.join Program.edge = p := by simpa [balance,shaped] using found
    rw [← same]
    have localBound := tree.fold_height_bound Program.join Program.edge Program.height (fun _ _ => rfl) 1
      (fun _ _ => Nat.le_refl 1)
    have bound := NamedBalancedFold.balanced_height tables tree shaped
    exact Nat.le_trans localBound (by omega)

/-- The positive binary numeral with a leading 1 and the given remaining bits. -/
def copies (bits : List Bool) : Nat :=
  bits.foldl (fun k bit => k+k+if bit then 1 else 0) 1

private def doubleAdd (unit : Program) (current : Program) (one : Bool) : Program :=
  let twice := current.join current
  if one then twice.join unit else twice

/-- Binary repetition. A doubling uses the same child twice, keeping the order of its occurrences. -/
def Program.repeatBits (unit : Program) (bits : List Bool) : Program :=
  bits.foldl (doubleAdd unit) unit

private theorem width_fold (unit : Program) (bits : List Bool) (p : Program) (k : Nat)
    (width : p.width = k*unit.width) :
    (bits.foldl (doubleAdd unit) p).width =
      (bits.foldl (fun j bit => j+j+if bit then 1 else 0) k)*unit.width := by
  induction bits generalizing p k with
  | nil => exact width
  | cons bit rest ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    cases bit <;> simp [doubleAdd,width,Nat.add_mul,Nat.add_assoc]

theorem Program.repeatBits_width (unit : Program) (bits : List Bool) :
    (unit.repeatBits bits).width = copies bits*unit.width := width_fold unit bits unit 1 (by simp)

private theorem replicate_sum {A : Type} (x : A) (a b : Nat) :
    List.replicate (a+b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih => simp only [Nat.succ_add,List.replicate_succ,List.cons_append,ih]

private theorem flatten_fold (unit : Program) (bits : List Bool) (p : Program) (k : Nat)
    (flat : p.flatten = (List.replicate k unit.flatten).flatten) :
    (bits.foldl (doubleAdd unit) p).flatten =
      (List.replicate (bits.foldl (fun j bit => j+j+if bit then 1 else 0) k) unit.flatten).flatten := by
  induction bits generalizing p k with
  | nil => exact flat
  | cons bit rest ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    cases bit
    · simp only [doubleAdd,if_false,Bool.false_eq_true,Nat.add_zero,Program.flatten_join,flat]
      rw [replicate_sum unit.flatten k k,List.flatten_append]
    · have twice : (p.join p).flatten = (List.replicate (k+k) unit.flatten).flatten := by
        rw [Program.flatten_join,flat,replicate_sum unit.flatten k k,List.flatten_append]
      change ((p.join p).join unit).flatten = (List.replicate (k+k+1) unit.flatten).flatten
      rw [Program.flatten_join,twice,List.replicate_succ',List.flatten_append]
      simp

theorem Program.repeatBits_flatten (unit : Program) (bits : List Bool) :
    (unit.repeatBits bits).flatten = (List.replicate (copies bits) unit.flatten).flatten :=
  flatten_fold unit bits unit 1 (by simp)

private theorem height_fold (unit : Program) (bits : List Bool) (p : Program) (covers : unit.height ≤ p.height) :
    (bits.foldl (doubleAdd unit) p).height ≤ p.height+2*bits.length := by
  induction bits generalizing p with
  | nil => simp
  | cons bit rest ih =>
    rw [List.foldl_cons]
    have twice : (p.join p).height = p.height+1 := by simp
    have high : unit.height ≤ p.height+1 := by omega
    cases bit
    · have coverTwice : unit.height ≤ (p.join p).height := by rw [twice]; exact high
      have bound := ih (p.join p) coverTwice
      rw [twice] at bound
      change (rest.foldl (doubleAdd unit) (p.join p)).height ≤ _
      simp only [List.length_cons]
      omega
    · have extra : ((p.join p).join unit).height = p.height+1+1 := by
        rw [Program.height_join,twice,Nat.max_eq_left high]
      have bound := ih ((p.join p).join unit) (by rw [extra]; omega)
      rw [extra] at bound
      change (rest.foldl (doubleAdd unit) ((p.join p).join unit)).height ≤ _
      simp only [List.length_cons]
      omega

theorem Program.repeatBits_height (unit : Program) (bits : List Bool) :
    (unit.repeatBits bits).height ≤ unit.height+2*bits.length := height_fold unit bits unit (Nat.le_refl _)

theorem Program.repeatBits_visits (unit : Program) (bits : List Bool) (i : Nat) :
    (unit.repeatBits bits).letterVisits i ≤ unit.height+2*bits.length :=
  Nat.le_trans ((unit.repeatBits bits).letterVisits_le i) (unit.repeatBits_height bits)

/-- Sharing a summary preserves occurrence identity, even when adjacent copies need opposite inputs. -/
theorem shared_occurrences :
    let factor := Program.edge ⟨1,0,0,1⟩
    let p := factor.join factor
    p.summary.eval false false = 0 ∧ p.letter false false 0 = false ∧
      p.letter false false 1 = true ∧ p.letter false false 2 = false := by
  decide +kernel

/-- Min-plus reassociation preserves all conditional optima. A fixed local tie rule can select
    different optimal words under the two tree shapes. -/
theorem reassociation_changes_letter :
    let zero := Program.edge ⟨0,0,0,0⟩
    let cross := Program.edge ⟨1,0,0,1⟩
    let left := (zero.join cross).join zero
    let right := zero.join (cross.join zero)
    left.flatten = right.flatten ∧ left.summary = right.summary ∧
      left.letter false false 1 = true ∧ right.letter false false 1 = false := by
  dsimp only
  refine ⟨by simp [List.append_assoc],Table.mul_assoc ..,?_⟩
  decide +kernel

end CostPath
end CVLab.FiniteCapacityFlow.BinaryCut
