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
  | branch (left right : Tree) (width : Nat) (summary : Table)

private def Tree.width : Tree → Nat
  | .edge _ => 1
  | .branch _ _ width _ => width

private def Tree.summary : Tree → Table
  | .edge f => f
  | .branch _ _ _ summary => summary

private def Tree.Good : Tree → Prop
  | .edge _ => True
  | .branch l r width summary =>
    Good l ∧ Good r ∧ width = l.width+r.width ∧ summary = l.summary.mul r.summary

/-- A nonempty path of binary factors with cached length and minimum conditional costs. -/
structure Program where
  private tree : Tree
  private certified : tree.Good

def Program.width (p : Program) : Nat := p.tree.width

def Program.summary (p : Program) : Table := p.tree.summary

def Program.edge (f : Table) : Program := ⟨.edge f,trivial⟩

def Program.join (left right : Program) : Program :=
  ⟨.branch left.tree right.tree (left.width+right.width) (left.summary.mul right.summary),
    ⟨left.certified,right.certified,rfl,rfl⟩⟩

@[simp] theorem Program.width_edge (f : Table) : (edge f).width = 1 := rfl
@[simp] theorem Program.width_join (l r : Program) : (l.join r).width = l.width+r.width := rfl
@[simp] theorem Program.summary_edge (f : Table) : (edge f).summary = f := rfl
@[simp] theorem Program.summary_join (l r : Program) : (l.join r).summary = l.summary.mul r.summary := rfl

private theorem Tree.width_pos (tree : Tree) (ok : tree.Good) : 0 < tree.width := by
  induction tree with
  | edge => exact Nat.zero_lt_one
  | branch l r w f ihl ihr =>
    obtain ⟨left,right,h,_⟩ := ok
    change 0 < w
    rw [h]
    exact Nat.add_pos_left (ihl left) _

theorem Program.width_pos (p : Program) : 0 < p.width := p.tree.width_pos p.certified

private def Tree.flatten : Tree → List Table
  | .edge f => [f]
  | .branch l r _ _ => flatten l++flatten r

def Program.flatten (p : Program) : List Table := p.tree.flatten

@[simp] theorem Program.flatten_edge (f : Table) : (edge f).flatten = [f] := rfl
@[simp] theorem Program.flatten_join (l r : Program) : (l.join r).flatten = l.flatten++r.flatten := rfl

private theorem Tree.flatten_length (tree : Tree) (ok : tree.Good) : tree.flatten.length = tree.width := by
  induction tree with
  | edge => rfl
  | branch l r w f ihl ihr =>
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

/-- Ties select false. Reading a letter descends only into the child containing it. -/
private def Tree.letter : Tree → Bool → Bool → Nat → Bool
  | .edge _,a,b,i => if i = 0 then a else b
  | .branch left right _ _,a,b,i =>
    let mid := left.summary.middle right.summary a b
    if i ≤ left.width then letter left a mid i else letter right mid b (i-left.width)

def Program.letter (p : Program) (a b : Bool) (i : Nat) : Bool := p.tree.letter a b i

private theorem Tree.letter_first (tree : Tree) (a b : Bool) : tree.letter a b 0 = a := by
  induction tree generalizing a b with
  | edge => rfl
  | branch l r w f ihl _ => simp [Tree.letter,Nat.zero_le,ihl]

private theorem Tree.letter_last (tree : Tree) (ok : tree.Good) (a b : Bool) : tree.letter a b tree.width = b := by
  induction tree generalizing a b with
  | edge => rfl
  | branch l r w f _ ihr =>
    obtain ⟨_,right,h,_⟩ := ok
    have q := r.width_pos right
    have beyond : ¬ w ≤ l.width := by omega
    change (if w ≤ l.width then l.letter a (l.summary.middle r.summary a b) w
      else r.letter (l.summary.middle r.summary a b) b (w-l.width)) = b
    rw [if_neg beyond,show w-l.width = r.width by omega,ihr right]

@[simp] theorem Program.letter_first (p : Program) (a b : Bool) : p.letter a b 0 = a := p.tree.letter_first a b
@[simp] theorem Program.letter_last (p : Program) (a b : Bool) : p.letter a b p.width = b :=
  p.tree.letter_last p.certified a b

private theorem Tree.energy_lower (tree : Tree) (ok : tree.Good) (word : Nat → Bool) :
    tree.summary.eval (word 0) (word tree.width) ≤ energy tree.flatten word := by
  induction tree generalizing word with
  | edge => simp [Tree.flatten,Tree.summary,Tree.width,energy]
  | branch l r w f ihl ihr =>
    obtain ⟨left,right,h,model⟩ := ok
    have a := ihl left word
    have b := ihr right (fun i => word (l.width+i))
    simp only [Tree.summary,Tree.width,h,model,Tree.flatten,energy_append,l.flatten_length left,Nat.add_zero]
    exact Nat.le_trans (Table.mul_lower _ _ _ _ (word l.width)) (Nat.add_le_add a b)

theorem Program.energy_lower (p : Program) (word : Nat → Bool) :
    p.summary.eval (word 0) (word p.width) ≤ energy p.flatten word := p.tree.energy_lower p.certified word

private theorem Tree.energy_letter (tree : Tree) (ok : tree.Good) (a b : Bool) :
    energy tree.flatten (tree.letter a b) = tree.summary.eval a b := by
  induction tree generalizing a b with
  | edge => simp [Tree.flatten,Tree.letter,Tree.summary,energy]
  | branch l r w table ihl ihr =>
    obtain ⟨left,right,_,model⟩ := ok
    let mid := l.summary.middle r.summary a b
    let full : Nat → Bool := (Tree.branch l r w table).letter a b
    have first : energy l.flatten full = energy l.flatten (l.letter a mid) := by
      apply energy_congr
      intro i bound
      rw [l.flatten_length left] at bound
      simp [full,mid,Tree.letter,bound]
    have last : energy r.flatten (fun i => full (l.width+i)) = energy r.flatten (r.letter mid b) := by
      apply energy_congr
      intro i _
      by_cases zero : i = 0
      · subst i
        simp [full,Tree.letter,Tree.letter_first,l.letter_last left,mid]
      · have after : ¬ l.width+i ≤ l.width := by omega
        simp [full,Tree.letter,after,Nat.add_sub_cancel_left,mid]
    change energy (l.flatten++r.flatten) full = table.eval a b
    rw [energy_append,l.flatten_length left,first,last,ihl left,ihr right,model,Table.mul_attained]

theorem Program.energy_letter (p : Program) (a b : Bool) :
    energy p.flatten (p.letter a b) = p.summary.eval a b := p.tree.energy_letter p.certified a b

private def Tree.height : Tree → Nat
  | .edge _ => 1
  | .branch l r _ _ => max (height l) (height r)+1

def Program.height (p : Program) : Nat := p.tree.height

@[simp] theorem Program.height_edge (f : Table) : (edge f).height = 1 := rfl
@[simp] theorem Program.height_join (l r : Program) : (l.join r).height = max l.height r.height+1 := rfl

private def Tree.visits : Tree → Nat → Nat
  | .edge _,_ => 1
  | .branch l r _ _,i =>
    1 + if i ≤ l.width then visits l i else visits r (i-l.width)

def Program.letterVisits (p : Program) (i : Nat) : Nat := p.tree.visits i

private theorem Tree.visits_le (tree : Tree) (i : Nat) : tree.visits i ≤ tree.height := by
  induction tree generalizing i with
  | edge => exact Nat.le_refl _
  | branch l r w table ihl ihr =>
    by_cases left : i ≤ l.width
    · have bound := Nat.le_trans (ihl i) (Nat.le_max_left l.height r.height)
      simp only [Tree.visits,Tree.height,if_pos left]
      omega
    · have bound := Nat.le_trans (ihr (i-l.width)) (Nat.le_max_right l.height r.height)
      simp only [Tree.visits,Tree.height,if_neg left]
      omega

theorem Program.letterVisits_le (p : Program) (i : Nat) : p.letterVisits i ≤ p.height := p.tree.visits_le i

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
