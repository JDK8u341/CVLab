import Std

namespace CVLab

/-- An order-preserving binary tree on a nonempty interval of slots. -/
inductive IntervalBracketing : Nat → Nat → Type where
  | leaf (start : Nat) : IntervalBracketing start 1
  | join {start left right : Nat} : IntervalBracketing start left →
      IntervalBracketing (start+left) right → IntervalBracketing start (left+right)

namespace IntervalBracketing

variable {start length total : Nat}

theorem positive (tree : IntervalBracketing start length) : 0 < length := by
  induction tree with
  | leaf => decide
  | join _ _ ihLeft ihRight => omega

/-- Local costs are indexed by starting position and the lengths of the two children. -/
def cost (price : Nat → Nat → Nat → Nat) : {start length : Nat} → IntervalBracketing start length → Nat
  | _, _, .leaf _ => 0
  | start, _, .join (left := l) (right := r) a b => a.cost price+b.cost price+price start l r

theorem cost_one (price : Nat → Nat → Nat → Nat) (tree : IntervalBracketing start length)
    (size : length = 1) : tree.cost price = 0 := by
  cases tree with
  | leaf => rfl
  | join left right =>
    have lp := left.positive
    have rp := right.positive
    omega

theorem cost_two (price : Nat → Nat → Nat → Nat) (tree : IntervalBracketing start length)
    (size : length = 2) : tree.cost price = price start 1 1 := by
  cases tree with
  | leaf => omega
  | @join start a b left right =>
    have lp := left.positive
    have rp := right.positive
    have smallA : a = 1 := by omega
    have smallB : b = 1 := by omega
    simp only [cost,cost_one price left smallA,cost_one price right smallB,Nat.zero_add,smallA,smallB]

end IntervalBracketing

/-- An order-preserving tree with optional zero-cost leaves for available spans. -/
inductive IntervalCover (allowed : Nat → Nat → Prop) : Nat → Nat → Type where
  | leaf (start : Nat) : IntervalCover allowed start 1
  | cached {start length : Nat} (positive : 0 < length) (available : allowed start length) :
      IntervalCover allowed start length
  | join {start left right : Nat} : IntervalCover allowed start left →
      IntervalCover allowed (start+left) right → IntervalCover allowed start (left+right)

namespace IntervalCover

theorem positive (tree : IntervalCover allowed start length) : 0 < length := by
  induction tree with
  | leaf => decide
  | cached positive _ => exact positive
  | join _ _ ihLeft ihRight => omega

def cost (price : Nat → Nat → Nat → Nat) : {start length : Nat} → IntervalCover allowed start length → Nat
  | _, _, .leaf _ => 0
  | _, _, .cached _ _ => 0
  | start, _, .join (left := l) (right := r) a b => a.cost price+b.cost price+price start l r

theorem cost_mono (tree : IntervalCover allowed start length) (a b : Nat → Nat → Nat → Nat)
    (fits : start+length ≤ total) (pointwise : ∀ s l r, s+l+r ≤ total → a s l r ≤ b s l r) :
    tree.cost a ≤ tree.cost b := by
  induction tree with
  | leaf => exact Nat.le_refl _
  | cached => exact Nat.le_refl _
  | @join start l r left right ihLeft ihRight =>
    exact Nat.add_le_add (Nat.add_le_add (ihLeft (by omega)) (ihRight (by omega))) (pointwise start l r (by omega))

variable {allowed : Nat → Nat → Prop} {start length total : Nat}

private def retag {a b c d : Nat} (tree : IntervalCover allowed a b) (ha : a = c) (hb : b = d) :
    IntervalCover allowed c d := ha ▸ hb ▸ tree

@[simp] private theorem cost_retag {a b c d : Nat} (tree : IntervalCover allowed a b) (ha : a = c) (hb : b = d)
    (price : Nat → Nat → Nat → Nat) : (tree.retag ha hb).cost price = tree.cost price := by
  cases ha
  cases hb
  rfl

structure Priced (allowed : Nat → Nat → Prop) (price : Nat → Nat → Nat → Nat) (start length : Nat) where
  tree : IntervalCover allowed start length
  value : Nat
  exactCost : value = tree.cost price

structure Minimum (allowed : Nat → Nat → Prop) (price : Nat → Nat → Nat → Nat) (start length : Nat) extends Priced allowed price start length where
  minimal : ∀ other : IntervalCover allowed start length, value ≤ other.cost price

theorem Minimum.value_eq (first second : Minimum allowed price start length) : first.value = second.value :=
  Nat.le_antisymm (second.exactCost ▸ first.minimal second.tree) (first.exactCost ▸ second.minimal first.tree)

variable {price : Nat → Nat → Nat → Nat}

private def Priced.prefer (a b : Priced allowed price start length) : Priced allowed price start length :=
  if b.value < a.value then b else a

private theorem Priced.prefer_value (a b : Priced allowed price start length) :
    (a.prefer b).value = min a.value b.value := by
  unfold prefer
  split
  · next less => exact (Nat.min_eq_right (Nat.le_of_lt less)).symm
  · next noLess => exact (Nat.min_eq_left (Nat.le_of_not_gt noLess)).symm

private theorem Priced.fold_le_initial {α : Type} (xs : List α) (f : α → Priced allowed price start length)
    (initial : Priced allowed price start length) :
    (xs.foldl (fun best i => best.prefer (f i)) initial).value ≤ initial.value := by
  induction xs generalizing initial with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.le_trans (ih (initial.prefer (f a))) (by rw [prefer_value]; exact Nat.min_le_left ..)

private theorem Priced.fold_le_member {α : Type} (xs : List α) (f : α → Priced allowed price start length)
    (initial : Priced allowed price start length) {i : α} (member : i ∈ xs) :
    (xs.foldl (fun best j => best.prefer (f j)) initial).value ≤ (f i).value := by
  induction xs generalizing initial with
  | nil => simp at member
  | cons a xs ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.le_trans (fold_le_initial xs f _) (by rw [prefer_value]; exact Nat.min_le_right ..)
    · exact ih _ member

private def Priced.retag (item : Priced allowed price start length) (same : length = total) : Priced allowed price start total :=
  same ▸ item

private structure Row (total : Nat) (allowed : Nat → Nat → Prop) (price : Nat → Nat → Nat → Nat) (depth : Nat) where
  cells : Vector (Σ start, Minimum allowed price start (depth+1)) (total-depth)
  indexed : ∀ i : Fin (total-depth), (cells.get i).1 = i.val

private def Row.ofFn (entry : (i : Fin (total-depth)) → Minimum allowed price i.val (depth+1)) : Row total allowed price depth :=
  ⟨Vector.ofFn (fun i => ⟨i.val,entry i⟩),fun i => by
    change (Vector.ofFn (fun j => (⟨j.val,entry j⟩ : Σ s, Minimum allowed price s (depth+1))))[i.val].1 = i.val
    rw [Vector.getElem_ofFn]⟩

private structure Table (total : Nat) (allowed : Nat → Nat → Prop) (price : Nat → Nat → Nat → Nat) (filled : Nat) where
  rows : Vector (Σ depth, Row total allowed price depth) filled
  indexed : ∀ i : Fin filled, (rows.get i).1 = i.val

private def Table.get (table : Table total allowed price filled) (depth : Fin filled) (start : Fin (total-depth.val)) :
    Minimum allowed price start.val (depth.val+1) :=
  let row : Row total allowed price depth.val := table.indexed depth ▸ (table.rows.get depth).2
  row.indexed start ▸ (row.cells.get start).2

private def Table.empty : Table total allowed price 0 := ⟨#v[],fun i => i.elim0⟩

private def Table.push (table : Table total allowed price filled) (row : Row total allowed price filled) :
    Table total allowed price (filled+1) :=
  ⟨table.rows.push ⟨filled,row⟩,fun i => by
    change ((table.rows.push ⟨filled,row⟩)[i.val]).1 = i.val
    by_cases old : i.val < filled
    · rw [Vector.getElem_push_lt old]
      exact table.indexed ⟨i.val,old⟩
    · have last : i.val = filled := by have bound := i.isLt; omega
      simp only [last,Vector.getElem_push_eq]⟩

private def baseRow : Row total allowed price 0 := .ofFn fun i =>
  ⟨⟨.leaf i.val,0,rfl⟩,fun other => Nat.zero_le (other.cost price)⟩

private def splitCell (table : Table total allowed price (depth+1))
    (start : Fin (total-(depth+1))) (absent : ¬ allowed start.val (depth+2)) : Minimum allowed price start.val (depth+2) :=
  let option (i : Fin (depth+1)) : Priced allowed price start.val (depth+2) :=
    have valid := start.isLt
    have cut := i.isLt
    let left := table.get i ⟨start.val,by omega⟩
    let rightDepth : Fin (depth+1) := ⟨depth-i.val,by omega⟩
    let right := table.get rightDepth ⟨start.val+(i.val+1),by dsimp [rightDepth]; omega⟩
    let combined : Priced allowed price start.val ((i.val+1)+(depth-i.val+1)) :=
      ⟨.join left.tree right.tree,left.value+right.value+price start.val (i.val+1) (depth-i.val+1),by
        change left.value+right.value+_ = left.tree.cost price+right.tree.cost price+_
        rw [left.exactCost,right.exactCost]⟩
    combined.retag (by omega)
  let first : Fin (depth+1) := ⟨0,by omega⟩
  let others := (List.finRange depth).map Fin.succ
  let best := others.foldl (fun result i => result.prefer (option i)) (option first)
  ⟨best,fun other => by
    have totalHere : start.val + (depth+2) ≤ total := by have := start.isLt; omega
    -- Describe the root split without changing the fixed vector access proofs.
    have all (l r : Nat) (proper : l+r = depth+2)
        (left : IntervalCover allowed start.val l) (right : IntervalCover allowed (start.val+l) r) :
        best.value ≤ left.cost price+right.cost price+price start.val l r := by
      have lp := left.positive
      have rp := right.positive
      have spanLeft : l-1+1 = l := by omega
      have spanRight : depth-(l-1)+1 = r := by omega
      let i : Fin (depth+1) := ⟨l-1,by omega⟩
      have chosen : best.value ≤ (option i).value := by
        by_cases zero : i.val = 0
        · rw [show i = first from Fin.ext zero]
          exact Priced.fold_le_initial others option (option first)
        · have listed : i ∈ others := by
            apply List.mem_map.mpr
            let j : Fin depth := ⟨i.val-1,by have := i.isLt; omega⟩
            refine ⟨j,by simp [List.finRange],Fin.ext ?_⟩
            change i.val-1+1 = i.val
            omega
          exact Priced.fold_le_member others option (option first) listed
      apply Nat.le_trans chosen
      have noRetag {s t u : Nat} (a : Priced allowed price s t) (h : t = u) : (a.retag h).value = a.value := by
        cases h
        rfl
      simp only [option,noRetag]
      let older := table.get i ⟨start.val,by omega⟩
      let rightDepth : Fin (depth+1) := ⟨depth-i.val,by omega⟩
      let newer := table.get rightDepth ⟨start.val+(i.val+1),by dsimp [rightDepth]; omega⟩
      have leftBound := older.minimal (left.retag rfl spanLeft.symm)
      have rightBound := newer.minimal (right.retag (congrArg (start.val+·) spanLeft.symm) spanRight.symm)
      simp only [cost_retag] at leftBound rightBound
      change older.value+newer.value+price start.val (i.val+1) (depth-i.val+1) ≤ _
      have samePrice : price start.val (i.val+1) (depth-i.val+1) = price start.val l r :=
        congr (congrArg (price start.val) spanLeft) spanRight
      rw [samePrice]
      exact Nat.add_le_add_right (Nat.add_le_add leftBound rightBound) _
    have allTrees {size : Nat} (tree : IntervalCover allowed start.val size) (same : size = depth+2) :
        best.value ≤ tree.cost price := by
      cases tree with
      | leaf => omega
      | cached _ hit => exact (absent (same ▸ hit)).elim
      | join a b => exact all _ _ same a b
    exact allTrees other rfl⟩

private def nextCell (table : Table total allowed price (depth+1))
    (available : (s w : Nat) → Decidable (allowed s w)) (start : Fin (total-(depth+1))) :
    Minimum allowed price start.val (depth+2) :=
  letI : Decidable (allowed start.val (depth+2)) := available start.val (depth+2)
  if hit : allowed start.val (depth+2) then
    ⟨⟨.cached (by omega) hit,0,rfl⟩,fun other => Nat.zero_le (other.cost price)⟩
  else splitCell table start hit

private def fill (available : (s w : Nat) → Decidable (allowed s w)) {filled : Nat} (table : Table total allowed price (filled+1)) :
    (remaining : Nat) → Table total allowed price (filled+1+remaining)
  | 0 => table
  | remaining+1 =>
    let next := table.push (.ofFn (nextCell table available))
    have size : (filled+1)+1+remaining = (filled+1)+(remaining+1) := by omega
    size ▸ fill available next remaining
termination_by remaining => remaining

/-- The certified minima for all nonempty subintervals of the same input. -/
structure Chart (allowed : Nat → Nat → Prop) (price : Nat → Nat → Nat → Nat) (slots : Nat) where
  private table : Table slots allowed price slots

def Chart.build (price : Nat → Nat → Nat → Nat) (available : (s w : Nat) → Decidable (allowed s w))
    (slots : Nat) : Chart allowed price (slots+1) :=
  let initial : Table (slots+1) allowed price 1 := Table.empty.push baseRow
  ⟨(by omega : 1+slots = slots+1) ▸ fill available initial slots⟩

def Chart.root (chart : Chart allowed price (slots+1)) : Minimum allowed price 0 (slots+1) :=
  chart.table.get ⟨slots,by omega⟩ ⟨0,by omega⟩

/-- Fill shorter intervals first and retain a certified minimizer for each interval. -/
def minimize (price : Nat → Nat → Nat → Nat) (available : (s w : Nat) → Decidable (allowed s w))
    (slots : Nat) : Minimum allowed price 0 (slots+1) :=
  (Chart.build price available slots).root

/-- A false mark certifies that all split costs inside the span survived a price change. -/
structure PricePatch (old next : Nat → Nat → Nat → Nat) (slots : Nat) where
  affected : Nat → Nat → Bool
  stable : ∀ start length, start+length ≤ slots → affected start length = false →
    ∀ s l r, start ≤ s → s+l+r ≤ start+length → old s l r = next s l r

private theorem cost_congr_span (tree : IntervalCover allowed start length) {old next : Nat → Nat → Nat → Nat}
    (same : ∀ s l r, start ≤ s → s+l+r ≤ start+length → old s l r = next s l r) :
    tree.cost old = tree.cost next := by
  induction tree with
  | leaf => rfl
  | cached => rfl
  | @join start l r _ _ ihLeft ihRight =>
    rw [cost,cost,ihLeft (fun s a b lo hi => same s a b lo (by omega)),
      ihRight (fun s a b lo hi => same s a b (by omega) (by omega)),same start l r (by omega) (by omega)]

private def Minimum.reprice {old next : Nat → Nat → Nat → Nat}
    (kept : Minimum allowed old start length)
    (same : ∀ s l r, start ≤ s → s+l+r ≤ start+length → old s l r = next s l r) :
    Minimum allowed next start length :=
  ⟨⟨kept.tree,kept.value,kept.exactCost.trans (cost_congr_span kept.tree same)⟩,
    fun other => (cost_congr_span other same) ▸ kept.minimal other⟩

private theorem cost_single (tree : IntervalCover allowed start length) (price : Nat → Nat → Nat → Nat)
    (single : length = 1) : tree.cost price = 0 := by
  cases tree with
  | leaf => rfl
  | cached => rfl
  | join left right =>
    have a := left.positive
    have b := right.positive
    omega

private def Chart.singleRow {old next : Nat → Nat → Nat → Nat} (source : Chart allowed old (slots+1)) :
    Row (slots+1) allowed next 0 :=
  .ofFn fun i =>
    let kept := source.table.get ⟨0,by omega⟩ i
    have valueZero : kept.value = 0 := kept.exactCost.trans (cost_single kept.tree old rfl)
    ⟨⟨kept.tree,kept.value,valueZero.trans (cost_single kept.tree next rfl).symm⟩,fun other => by
      rw [valueZero]
      exact Nat.zero_le _⟩

structure PatchWork where
  reused : Nat := 0
  refreshed : Nat := 0
  splitPrices : Nat := 0
  deriving Repr

def PatchWork.add (a b : PatchWork) : PatchWork :=
  ⟨a.reused+b.reused,a.refreshed+b.refreshed,a.splitPrices+b.splitPrices⟩

private def patchCell {old next : Nat → Nat → Nat → Nat}
    (source : Chart allowed old total) (patch : PricePatch old next total)
    (table : Table total allowed next (depth+1)) (processed : depth+1 < total)
    (available : (s w : Nat) → Decidable (allowed s w)) (start : Fin (total-(depth+1))) :
    Minimum allowed next start.val (depth+2) × PatchWork :=
  if marked : patch.affected start.val (depth+2) then
    letI : Decidable (allowed start.val (depth+2)) := available start.val (depth+2)
    if hit : allowed start.val (depth+2) then
      ⟨⟨⟨.cached (by omega) hit,0,rfl⟩,fun other => Nat.zero_le (other.cost next)⟩,{refreshed := 1}⟩
    else ⟨splitCell table start hit,{refreshed := 1,splitPrices := depth+1}⟩
  else
    let kept := source.table.get ⟨depth+1,processed⟩ start
    ⟨kept.reprice (patch.stable start.val (depth+2) (by have bound := start.isLt; omega)
        (Bool.eq_false_iff.mpr marked)),{reused := 1}⟩

private def patchRows {old next : Nat → Nat → Nat → Nat}
    (source : Chart allowed old total) (patch : PricePatch old next total)
    (available : (s w : Nat) → Decidable (allowed s w)) {filled : Nat}
    (table : Table total allowed next (filled+1)) (work : PatchWork) :
    (remaining : Nat) → filled+1+remaining = total → Chart allowed next total × PatchWork
  | 0, done => ⟨⟨done ▸ table⟩,work⟩
  | remaining+1, fits =>
    let row : Vector (Σ s, Minimum allowed next s (filled+2) × PatchWork) (total-(filled+1)) :=
      Vector.ofFn fun i => ⟨i.val,patchCell source patch table (by omega) available i⟩
    let cells : Row total allowed next (filled+1) := .ofFn fun i =>
      have index : (row.get i).1 = i.val := by
        change row[i.val].1 = _
        dsimp only [row]
        rw [Vector.getElem_ofFn]
      index ▸ (row.get i).2.1
    let updated := table.push cells
    let counted := row.toArray.foldl (fun work entry => work.add entry.2.2) work
    patchRows source patch available updated counted remaining (by omega)
termination_by remaining => remaining

/-- Reuse certified subplans in unmarked cells and recompute the others
in increasing span length from the updated children. -/
def Chart.update {old next : Nat → Nat → Nat → Nat} (source : Chart allowed old (slots+1))
    (patch : PricePatch old next (slots+1)) (available : (s w : Nat) → Decidable (allowed s w)) :
    Chart allowed next (slots+1) × PatchWork :=
  let initial : Table (slots+1) allowed next 1 := Table.empty.push source.singleRow
  patchRows source patch available initial {reused := slots+1} slots (by omega)

theorem Chart.update_value_eq {old next : Nat → Nat → Nat → Nat} (source : Chart allowed old (slots+1))
    (patch : PricePatch old next (slots+1)) (available : (s w : Nat) → Decidable (allowed s w)) :
    (source.update patch available).1.root.value = (minimize next available slots).value :=
  (source.update patch available).1.root.value_eq _

end IntervalCover

namespace IntervalBracketing

def toCover (allowed : Nat → Nat → Prop) : {s n : Nat} → IntervalBracketing s n → IntervalCover allowed s n
  | _, _, .leaf start => .leaf start
  | _, _, .join a b => .join (toCover allowed a) (toCover allowed b)

theorem toCover_cost (allowed : Nat → Nat → Prop) (tree : IntervalBracketing s n) (price : Nat → Nat → Nat → Nat) :
    (tree.toCover allowed).cost price = tree.cost price := by
  induction tree with
  | leaf => rfl
  | join _ _ a b => simp only [toCover,IntervalCover.cost,cost,a,b]

private def fromCover : {s n : Nat} → IntervalCover (fun _ _ => False) s n → IntervalBracketing s n
  | _, _, .leaf start => .leaf start
  | _, _, .cached _ impossible => impossible.elim
  | _, _, .join a b => .join (fromCover a) (fromCover b)

private theorem fromCover_cost (tree : IntervalCover (fun _ _ => False) s n) (price : Nat → Nat → Nat → Nat) :
    (fromCover tree).cost price = tree.cost price := by
  induction tree with
  | leaf => rfl
  | cached _ impossible => exact impossible.elim
  | join _ _ a b => simp only [fromCover,cost,IntervalCover.cost,a,b]

structure Priced (price : Nat → Nat → Nat → Nat) (start length : Nat) where
  tree : IntervalBracketing start length
  value : Nat
  exactCost : value = tree.cost price

structure Minimum (price : Nat → Nat → Nat → Nat) (start length : Nat) extends Priced price start length where
  minimal : ∀ other : IntervalBracketing start length, value ≤ other.cost price

/-- Recover the original ordered binary bracketing solver with cache leaves disabled. -/
def minimize (price : Nat → Nat → Nat → Nat) (slots : Nat) : Minimum price 0 (slots+1) :=
  let best := IntervalCover.minimize (allowed := fun _ _ => False) price (fun _ _ => isFalse id) slots
  ⟨⟨fromCover best.tree,best.value,best.exactCost.trans (fromCover_cost best.tree price).symm⟩,
    fun other => by simpa only [toCover_cost] using best.minimal (other.toCover (fun _ _ => False))⟩

end IntervalBracketing
end CVLab
