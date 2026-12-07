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

/-- Every legal cover separates the two slots at a split if no one cache
leaf in the requested span can contain both. A mandatory split premium
then gives the same premium on the cost of the whole cover. -/
theorem cost_add_le_of_pair (tree : IntervalCover allowed start length) {a b total : Nat}
    (ordered : a < b) (lo : start ≤ a) (hi : b < start+length) (fits : start+length ≤ total)
    (openPair : ∀ s w, start ≤ s → s+w ≤ start+length → s ≤ a → b < s+w → ¬ allowed s w)
    (old next : Nat → Nat → Nat → Nat) (gain : Nat)
    (monotone : ∀ s l r, s+l+r ≤ total → old s l r ≤ next s l r)
    (cross : ∀ s l r, s ≤ a → a < s+l → s+l ≤ b → b < s+l+r →
      s+l+r ≤ total → old s l r+gain ≤ next s l r) :
    tree.cost old+gain ≤ tree.cost next := by
  induction tree with
  | leaf => omega
  | cached _ chosen => exact (openPair _ _ (by omega) (by omega) lo hi chosen).elim
  | @join s l r left right ihLeft ihRight =>
    have leftBound := left.cost_mono old next (by omega) monotone
    have rightBound := right.cost_mono old next (by omega) monotone
    have localBound := monotone s l r (by omega)
    simp only [cost]
    by_cases bothLeft : b < s+l
    · have bound := ihLeft lo bothLeft (by omega) (fun x w begins ends =>
        openPair x w begins (by omega))
      omega
    · by_cases bothRight : s+l ≤ a
      · have bound := ihRight bothRight (by omega) (by omega) (fun x w begins ends =>
          openPair x w (by omega) (by omega))
        omega
      · have premium := cross s l r lo (by omega) (by omega) (by omega) (by omega)
        omega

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

private def splitOption (start depth : Nat)
    (children : (i : Fin (depth+1)) →
      Minimum allowed price start (i.val+1) × Minimum allowed price (start+(i.val+1)) (depth-i.val+1))
    (i : Fin (depth+1)) : Priced allowed price start (depth+2) :=
  let (left,right) := children i
  let combined : Priced allowed price start ((i.val+1)+(depth-i.val+1)) :=
    ⟨.join left.tree right.tree,left.value+right.value+price start (i.val+1) (depth-i.val+1),by
      change left.value+right.value+_ = left.tree.cost price+right.tree.cost price+_
      rw [left.exactCost,right.exactCost]⟩
  combined.retag (by omega)

private theorem Priced.retag_value {s t u : Nat} (a : Priced allowed price s t) (h : t = u) :
    (a.retag h).value = a.value := by
  cases h
  rfl

private def splitCellUsing (start depth : Nat)
    (children : (i : Fin (depth+1)) →
      Minimum allowed price start (i.val+1) × Minimum allowed price (start+(i.val+1)) (depth-i.val+1))
    (absent : ¬ allowed start (depth+2))
    (option : Fin (depth+1) → Priced allowed price start (depth+2))
    (option_eq : ∀ i, option i = splitOption start depth children i) :
    Minimum allowed price start (depth+2) :=
  let first : Fin (depth+1) := ⟨0,by omega⟩
  let others := (List.finRange depth).map Fin.succ
  let best := others.foldl (fun result i => result.prefer (option i)) (option first)
  ⟨best,fun other => by
    -- Describe the root split without changing the fixed vector access proofs.
    have all (l r : Nat) (proper : l+r = depth+2)
        (left : IntervalCover allowed start l) (right : IntervalCover allowed (start+l) r) :
        best.value ≤ left.cost price+right.cost price+price start l r := by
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
      simp only [option_eq,splitOption,Priced.retag_value]
      let older := (children i).1
      let newer := (children i).2
      have leftBound := older.minimal (left.retag rfl spanLeft.symm)
      have rightBound := newer.minimal (right.retag (congrArg (start+·) spanLeft.symm) spanRight.symm)
      simp only [cost_retag] at leftBound rightBound
      change older.value+newer.value+price start (i.val+1) (depth-i.val+1) ≤ _
      have samePrice : price start (i.val+1) (depth-i.val+1) = price start l r :=
        congr (congrArg (price start) spanLeft) spanRight
      rw [samePrice]
      exact Nat.add_le_add_right (Nat.add_le_add leftBound rightBound) _
    have allTrees {size : Nat} (tree : IntervalCover allowed start size) (same : size = depth+2) :
        best.value ≤ tree.cost price := by
      cases tree with
      | leaf => omega
      | cached _ hit => exact (absent (same ▸ hit)).elim
      | join a b => exact all _ _ same a b
    exact allTrees other rfl⟩

private def splitCell (start depth : Nat)
    (children : (i : Fin (depth+1)) →
      Minimum allowed price start (i.val+1) × Minimum allowed price (start+(i.val+1)) (depth-i.val+1))
    (absent : ¬ allowed start (depth+2)) : Minimum allowed price start (depth+2) :=
  splitCellUsing start depth children absent (splitOption start depth children) (fun _ => rfl)

private def Table.children (table : Table total allowed price (depth+1))
    (start : Fin (total-(depth+1))) (i : Fin (depth+1)) :
    Minimum allowed price start.val (i.val+1) ×
      Minimum allowed price (start.val+(i.val+1)) (depth-i.val+1) :=
  have valid := start.isLt
  have cut := i.isLt
  ⟨table.get i ⟨start.val,by omega⟩,
    table.get ⟨depth-i.val,by omega⟩ ⟨start.val+(i.val+1),by simp; omega⟩⟩

private def nextCell (table : Table total allowed price (depth+1))
    (available : (s w : Nat) → Decidable (allowed s w)) (start : Fin (total-(depth+1))) :
    Minimum allowed price start.val (depth+2) :=
  letI : Decidable (allowed start.val (depth+2)) := available start.val (depth+2)
  if hit : allowed start.val (depth+2) then
    ⟨⟨.cached (by omega) hit,0,rfl⟩,fun other => Nat.zero_le (other.cost price)⟩
  else splitCell start.val depth (table.children start) hit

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
  get : (depth : Fin slots) → (start : Fin (slots-depth.val)) →
    Minimum allowed price start.val (depth.val+1)

def Chart.build (price : Nat → Nat → Nat → Nat) (available : (s w : Nat) → Decidable (allowed s w))
    (slots : Nat) : Chart allowed price (slots+1) :=
  let initial : Table (slots+1) allowed price 1 := Table.empty.push baseRow
  let table : Table (slots+1) allowed price (slots+1) :=
    (by omega : 1+slots = slots+1) ▸ fill available initial slots
  ⟨table.get⟩

def Chart.root (chart : Chart allowed price (slots+1)) : Minimum allowed price 0 (slots+1) :=
  chart.get ⟨slots,by omega⟩ ⟨0,by omega⟩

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
    let kept := source.get ⟨0,by omega⟩ i
    have valueZero : kept.value = 0 := kept.exactCost.trans (cost_single kept.tree old rfl)
    ⟨⟨kept.tree,kept.value,valueZero.trans (cost_single kept.tree next rfl).symm⟩,fun other => by
      rw [valueZero]
      exact Nat.zero_le _⟩

structure PatchWork where
  reused : Nat := 0
  refreshed : Nat := 0
  splitPrices : Nat := 0
  visited : Nat := 0
  /-- A single old split certified the new minimum without comparing the other splits. -/
  early : Nat := 0
  deriving Repr

def PatchWork.add (a b : PatchWork) : PatchWork :=
  ⟨a.reused+b.reused,a.refreshed+b.refreshed,a.splitPrices+b.splitPrices,a.visited+b.visited,a.early+b.early⟩

private def patchCell {old next : Nat → Nat → Nat → Nat}
    (source : Chart allowed old total) (patch : PricePatch old next total)
    (table : Table total allowed next (depth+1)) (processed : depth+1 < total)
    (available : (s w : Nat) → Decidable (allowed s w)) (start : Fin (total-(depth+1))) :
    Minimum allowed next start.val (depth+2) × PatchWork :=
  if marked : patch.affected start.val (depth+2) then
    letI : Decidable (allowed start.val (depth+2)) := available start.val (depth+2)
    if hit : allowed start.val (depth+2) then
      ⟨⟨⟨.cached (by omega) hit,0,rfl⟩,fun other => Nat.zero_le (other.cost next)⟩,{refreshed := 1,visited := 1}⟩
    else ⟨splitCell start.val depth (table.children start) hit,{refreshed := 1,splitPrices := depth+1,visited := 1}⟩
  else
    let kept := source.get ⟨depth+1,processed⟩ start
    ⟨kept.reprice (patch.stable start.val (depth+2) (by have bound := start.isLt; omega)
        (Bool.eq_false_iff.mpr marked)),{reused := 1,visited := 1}⟩

private def patchRows {old next : Nat → Nat → Nat → Nat}
    (source : Chart allowed old total) (patch : PricePatch old next total)
    (available : (s w : Nat) → Decidable (allowed s w)) {filled : Nat}
    (table : Table total allowed next (filled+1)) (work : PatchWork) :
    (remaining : Nat) → filled+1+remaining = total → Chart allowed next total × PatchWork
  | 0, done => ⟨⟨(done ▸ table : Table total allowed next total).get⟩,work⟩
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
  patchRows source patch available initial {reused := slots+1,visited := slots+1} slots (by omega)

theorem Chart.update_value_eq {old next : Nat → Nat → Nat → Nat} (source : Chart allowed old (slots+1))
    (patch : PricePatch old next (slots+1)) (available : (s w : Nat) → Decidable (allowed s w)) :
    (source.update patch available).1.root.value = (minimize next available slots).value :=
  (source.update patch available).1.root.value_eq _

/-- A row of potentially changed cells starts at a single exclusive right
boundary. Before that boundary every split in the interval is stable. -/
structure RightPricePatch (old next : Nat → Nat → Nat → Nat) (slots : Nat) where
  firstEnds : Vector Nat slots
  stable : ∀ (start : Fin slots) (stop : Nat), stop ≤ slots → stop < firstEnds.get start.rev →
    ∀ s l r, start.val ≤ s → s+l+r ≤ stop → old s l r = next s l r

private def RightPricePatch.offset {old next} (patch : RightPricePatch old next total) (s : Fin total) :
    Nat :=
  max 1 (patch.firstEnds.get s.rev-(s.val+1))

/-- A certified lower bound on the increase paid by every plan in a span. -/
structure PriceRise (allowed : Nat → Nat → Prop) (old next : Nat → Nat → Nat → Nat) (slots : Nat) where
  bonus : Nat → Nat → Nat
  sound : ∀ {s w}, s+w ≤ slots → ∀ tree : IntervalCover allowed s w,
    tree.cost old+bonus s w ≤ tree.cost next

private def rootLeft : IntervalCover allowed start length → Nat
  | .join (left := l) _ _ => l
  | _ => 0

private theorem rootLeft_range (tree : IntervalCover allowed start length)
    (large : 1 < length) (absent : ¬ allowed start length) :
    0 < rootLeft tree ∧ rootLeft tree < length := by
  cases tree with
  | leaf => omega
  | cached _ hit => exact (absent hit).elim
  | join left right =>
    have a := left.positive
    have b := right.positive
    simp only [rootLeft]
    omega

private def splitCellAfterRise {old next : Nat → Nat → Nat → Nat}
    (s d : Nat) (fits : s+d+2 ≤ total) (rise : PriceRise allowed old next total)
    (prior : Minimum allowed old s (d+2))
    (children : (i : Fin (d+1)) →
      Minimum allowed next s (i.val+1) × Minimum allowed next (s+(i.val+1)) (d-i.val+1))
    (absent : ¬ allowed s (d+2)) : Minimum allowed next s (d+2) × PatchWork :=
  let range := rootLeft_range prior.tree (by omega) absent
  let i : Fin (d+1) := ⟨rootLeft prior.tree-1,by have := range.2; omega⟩
  let candidate := splitOption s d children i
  let floor := prior.value+rise.bonus s (d+2)
  if same : candidate.value = floor then
    ⟨⟨candidate,fun other => by
      rw [same]
      exact Nat.le_trans (Nat.add_le_add_right (prior.minimal other) _) (rise.sound (s := s) (w := d+2) (by omega) other)⟩,
      {splitPrices := 1,early := 1}⟩
  else
    let option (j : Fin (d+1)) := if i = j then candidate else splitOption s d children j
    have option_eq (j : Fin (d+1)) : option j = splitOption s d children j := by
      by_cases eq : i = j
      · simp [option,eq,candidate]
      · simp [option,eq]
    ⟨splitCellUsing s d children absent option option_eq,{splitPrices := d+1}⟩

private def Chart.keptCell {old next} (source : Chart allowed old total) (patch : RightPricePatch old next total)
    (s : Fin total) (d : Fin (total-s.val)) (before : d.val < patch.offset s) :
    Minimum allowed next s.val (d.val+1) :=
  let kept := source.get ⟨d.val,by have := d.isLt; omega⟩ ⟨s.val,by change s.val < total-d.val; have := d.isLt; omega⟩
  if single : d.val = 0 then
    have same : d.val+1 = 1 := by omega
    have zero := kept.exactCost.trans (cost_single kept.tree old same)
    ⟨⟨kept.tree,kept.value,zero.trans (cost_single kept.tree next same).symm⟩,fun other =>
      zero ▸ Nat.zero_le _⟩
  else
    have last : d.val+s.val+1 ≤ total := by have := d.isLt; omega
    have early : s.val+(d.val+1) < patch.firstEnds.get s.rev := by
      unfold RightPricePatch.offset at before
      omega
    kept.reprice (patch.stable s (s.val+(d.val+1)) (by omega) early)

private structure PatchSuffix (allowed : Nat → Nat → Prop) (price : Nat → Nat → Nat → Nat)
    (start offset count : Nat) where
  cells : Vector (Σ d, Minimum allowed price start (d+1)) count
  indexed : ∀ i : Fin count, (cells.get i).1 = offset+i.val

private def PatchSuffix.empty : PatchSuffix allowed price s offset 0 := ⟨#v[],fun i => i.elim0⟩

private def PatchSuffix.push (row : PatchSuffix allowed price s offset count)
    (new : Minimum allowed price s (offset+count+1)) : PatchSuffix allowed price s offset (count+1) :=
  ⟨row.cells.push ⟨offset+count,new⟩,fun i => by
    change (row.cells.push ⟨offset+count,new⟩)[i.val].1 = _
    by_cases older : i.val < count
    · rw [Vector.getElem_push_lt older]
      exact row.indexed ⟨i.val,older⟩
    · have same : i.val = count := by have bound := i.isLt; omega
      simp only [same,Vector.getElem_push_eq]⟩

private def PatchSuffix.get {old next} (source : Chart allowed old total) (patch : RightPricePatch old next total)
    (s : Fin total) (row : PatchSuffix allowed next s.val (patch.offset s) count)
    (d : Fin (total-s.val)) (built : d.val < patch.offset s+count) :
    Minimum allowed next s.val (d.val+1) :=
  if before : d.val < patch.offset s then source.keptCell patch s d before else
    let i : Fin count := ⟨d.val-patch.offset s,by omega⟩
    have depth : (row.cells.get i).1 = d.val := (row.indexed i).trans (by dsimp [i]; omega)
    depth ▸ (row.cells.get i).2

private structure PatchRows (allowed : Nat → Nat → Prop) {old next}
    (patch : RightPricePatch old next total) (filled : Nat) where
  rows : Vector (Σ s : Fin total, PatchSuffix allowed next s.val (patch.offset s)
    (total-s.val-patch.offset s)) filled
  indexed : ∀ i : Fin filled, (rows.get i).1.val = total-(i.val+1)

private def PatchRows.read {old next} {patch : RightPricePatch old next total} (rows : PatchRows allowed patch filled)
    (source : Chart allowed old total) (s : Fin total) (d : Fin (total-s.val))
    (built : total-(s.val+1) < filled) : Minimum allowed next s.val (d.val+1) :=
  let i : Fin filled := ⟨total-(s.val+1),built⟩
  have start : (rows.rows.get i).1 = s := Fin.ext ((rows.indexed i).trans (by
    have valid := s.isLt
    dsimp [i]
    omega))
  let row : PatchSuffix allowed next s.val (patch.offset s) (total-s.val-patch.offset s) := start ▸ (rows.rows.get i).2
  row.get source patch s d (by have valid := d.isLt; omega)

private def PatchRows.push {old next} {patch : RightPricePatch old next total}
    (rows : PatchRows allowed patch filled) (s : Fin total) (pos : s.val = total-(filled+1))
    (row : PatchSuffix allowed next s.val (patch.offset s) (total-s.val-patch.offset s)) :
    PatchRows allowed patch (filled+1) :=
  ⟨rows.rows.push ⟨s,row⟩,fun i => by
    change (rows.rows.push ⟨s,row⟩)[i.val].1.val = _
    by_cases older : i.val < filled
    · rw [Vector.getElem_push_lt older]
      exact rows.indexed ⟨i.val,older⟩
    · have index : i.val = filled := by have bound := i.isLt; omega
      simpa only [index,Vector.getElem_push_eq] using pos⟩

private def patchNextCell {old next} {patch : RightPricePatch old next total}
    (rows : PatchRows allowed patch filled) (source : Chart allowed old total)
    (available : (s w : Nat) → Decidable (allowed s w)) (s : Fin total)
    (pos : s.val = total-(filled+1)) (more : filled < total) (rise : Option (PriceRise allowed old next total))
    (row : PatchSuffix allowed next s.val (patch.offset s) count)
    (fits : patch.offset s+count < total-s.val) :
    Minimum allowed next s.val (patch.offset s+count+1) × PatchWork :=
  let d := patch.offset s+count-1
  have positive : 1 ≤ patch.offset s := by
    unfold RightPricePatch.offset
    omega
  have width : d+2 = patch.offset s+count+1 := by omega
  letI := available s.val (d+2)
  let result : Minimum allowed next s.val (d+2) × PatchWork :=
    if hit : allowed s.val (d+2) then
      ⟨⟨⟨.cached (by omega) hit,0,rfl⟩,fun other => Nat.zero_le (other.cost next)⟩,{}⟩
    else
      let children (i : Fin (d+1)) :
          Minimum allowed next s.val (i.val+1) × Minimum allowed next (s.val+(i.val+1)) (d-i.val+1) :=
        have small := i.isLt
        let t : Fin total := ⟨s.val+(i.val+1),by omega⟩
        ⟨row.get source patch s ⟨i.val,by omega⟩ (by change i.val < _; omega),rows.read source t ⟨d-i.val,by dsimp [t]; omega⟩
          (by dsimp [t]; omega)⟩
      match rise with
      | some monotone =>
        if nontrivial : 0 < d then
          let depth : Fin total := ⟨d+1,by omega⟩
          let prior := source.get depth ⟨s.val,by dsimp [depth]; omega⟩
          splitCellAfterRise s.val d (by omega) monotone prior children hit
        else ⟨splitCell s.val d children hit,{splitPrices := d+1}⟩
      | none => ⟨splitCell s.val d children hit,{splitPrices := d+1}⟩
  ⟨width ▸ result.1,result.2⟩

private def buildPatchSuffix {old next} {patch : RightPricePatch old next total}
    (rows : PatchRows allowed patch filled) (source : Chart allowed old total)
    (available : (s w : Nat) → Decidable (allowed s w)) (s : Fin total)
    (pos : s.val = total-(filled+1)) (more : filled < total) (rise : Option (PriceRise allowed old next total))
    (target : Nat) (size : target = total-s.val-patch.offset s) {count : Nat}
    (row : PatchSuffix allowed next s.val (patch.offset s) count) (work : PatchWork) :
    (remaining : Nat) → count+remaining = target →
    PatchSuffix allowed next s.val (patch.offset s) target × PatchWork
  | 0, done => ⟨(by omega : count = target) ▸ row,work⟩
  | remaining+1, fits =>
    let (item,costs) := patchNextCell rows source available s pos more rise row (by omega)
    buildPatchSuffix rows source available s pos more rise target size (row.push item)
      (work.add { costs with refreshed := 1,visited := 1 }) remaining (by omega)
termination_by remaining => remaining

private def buildPatchRows {old next} {patch : RightPricePatch old next total}
    (source : Chart allowed old total) (available : (s w : Nat) → Decidable (allowed s w))
    (rise : Option (PriceRise allowed old next total)) {filled : Nat}
    (rows : PatchRows allowed patch filled) (work : PatchWork) :
    (remaining : Nat) → filled+remaining = total → Chart allowed next total × PatchWork
  | 0, done =>
    let complete : PatchRows allowed patch total := (by omega : filled = total) ▸ rows
    ⟨⟨fun d s => complete.read source ⟨s.val,by have := s.isLt; omega⟩
      ⟨d.val,by have := s.isLt; dsimp; omega⟩ (by have := d.isLt; dsimp; omega)⟩,work⟩
  | remaining+1, fits =>
    let s : Fin total := ⟨total-(filled+1),by omega⟩
    let count := total-s.val-patch.offset s
    let kept := min (total-s.val) (patch.offset s)
    let (row,costs) := buildPatchSuffix rows source available s rfl (by omega) rise count rfl .empty
      (work.add {reused := kept}) count (by omega)
    buildPatchRows source available rise (rows.push s rfl row) costs remaining (by omega)
termination_by remaining => remaining

/-- Visit just the suffix of each start row that might change. The left
child is earlier in this row and the right child has an already built row. -/
def Chart.updateRight {old next} (source : Chart allowed old total) (patch : RightPricePatch old next total)
    (available : (s w : Nat) → Decidable (allowed s w)) (rise : Option (PriceRise allowed old next total) := none) :
    Chart allowed next total × PatchWork :=
  buildPatchRows (patch := patch) source available rise ⟨#v[],fun i => i.elim0⟩ {} total (by omega)

theorem Chart.updateRight_value_eq {old next} (source : Chart allowed old (slots+1))
    (patch : RightPricePatch old next (slots+1)) (available : (s w : Nat) → Decidable (allowed s w))
    (rise : Option (PriceRise allowed old next (slots+1)) := none) :
    (source.updateRight patch available rise).1.root.value = (minimize next available slots).value :=
  (source.updateRight patch available rise).1.root.value_eq _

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
