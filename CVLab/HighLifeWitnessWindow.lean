import CVLab.HighLifeMinimalWitnessKey
import CVLab.BooleanCostPath

namespace CVLab.HighLifeRowBlocks.Clause.WitnessWindow

open FiniteCapacityFlow.BinaryCut.CostPath (FirstDifference)

abbrev Row (k : Nat) := Bool × List (Fin k)

def readRow (v : Fin k → Bool) (row : Row k) : Bool :=
  row.1 || row.2.any v

private theorem readRow_true (v : Fin k → Bool) (row : Row k) :
    readRow v row = true ↔ row.1 = true ∨ ∃ i ∈ row.2, v i = true := by
  simp [readRow,List.any_eq_true]

private theorem available_row_off (s : Summary k) (closed : s.Closed) (right : Row k)
    (nonempty : s.consistent = true) (unforced : s.rowFixed right.1 right.2 = false) :
    s.Accepts (s.available right.2) ∧ readRow (s.available right.2) right = false := by
  obtain ⟨seed,legal⟩ := closed.consistent_exact.mp nonempty
  have baseOff : right.1 = false := (Bool.or_eq_false_iff.mp unforced).1
  have clear : ∀ i ∈ right.2, s.positive.get i = false := by
    intro i listed
    apply Bool.eq_false_iff.mpr
    intro pin
    exact Bool.noConfusion (unforced.symm.trans (Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨i,listed,pin⟩))))
  obtain ⟨largestFits,off⟩ := closed.available_accepts legal right.2 clear
  refine ⟨largestFits,Bool.eq_false_iff.mpr ?_⟩
  intro on
  rcases (readRow_true _ _).mp on with start | ⟨i,listed,hit⟩
  · exact Bool.noConfusion (baseOff.symm.trans start)
  · exact Bool.noConfusion ((off i listed).symm.trans hit)

/-- Check implication using the greatest legal valuation that leaves the right row false. -/
def rowImplies (s : Summary k) (left right : Row k) : Bool :=
  !s.consistent || s.rowFixed right.1 right.2 || !readRow (s.available right.2) left

theorem rowImplies_exact (s : Summary k) (closed : s.Closed) (left right : Row k) :
    rowImplies s left right = true ↔ ∀ v, s.Accepts v → readRow v left = true → readRow v right = true := by
  by_cases nonempty : s.consistent = true
  · by_cases fixed : s.rowFixed right.1 right.2 = true
    · simp only [rowImplies,nonempty,fixed,Bool.not_true,Bool.false_or,Bool.true_or,true_iff]
      intro v fits _
      simp only [Summary.rowFixed,Bool.or_eq_true_iff,List.any_eq_true] at fixed
      rcases fixed with on | ⟨i,listed,pinned⟩
      · exact (readRow_true _ _).mpr (.inl on)
      · exact (readRow_true _ _).mpr (.inr ⟨i,listed,fits.2.1 i pinned⟩)
    · have unforced := Bool.eq_false_iff.mpr fixed
      obtain ⟨largestFits,rightOff⟩ := available_row_off s closed right nonempty unforced
      simp only [rowImplies,nonempty,unforced,Bool.not_true,Bool.false_or,Bool.not_eq_true']
      constructor
      · intro never v fits input
        apply Bool.ne_false_iff.mp
        intro out
        have largestOn : readRow (s.available right.2) left = true := by
          apply (readRow_true _ _).mpr
          rcases (readRow_true _ _).mp input with on | ⟨i,listed,hit⟩
          · exact .inl on
          · have absent : ∀ j ∈ right.2, v j = false := by
              intro j used
              apply Bool.eq_false_iff.mpr
              intro high
              exact Bool.noConfusion (out.symm.trans ((readRow_true _ _).mpr (.inr ⟨j,used,high⟩)))
            exact .inr ⟨i,listed,s.available_largest fits right.2 absent i hit⟩
        exact Bool.noConfusion (never.symm.trans largestOn)
      · intro all
        exact Bool.eq_false_iff.mpr (fun high => Bool.noConfusion (rightOff.symm.trans (all _ largestFits high)))
  · simp only [rowImplies,Bool.eq_false_iff.mpr nonempty,Bool.not_false,Bool.true_or,true_iff]
    exact fun v fits _ => (nonempty (closed.consistent_exact.mpr ⟨v,fits⟩)).elim

def rowsEquivalent (s : Summary k) (left right : Row k) : Bool :=
  rowImplies s left right && rowImplies s right left

theorem rowsEquivalent_exact (s : Summary k) (closed : s.Closed) (left right : Row k) :
    rowsEquivalent s left right = true ↔ ∀ v, s.Accepts v → readRow v left = readRow v right := by
  rw [rowsEquivalent,Bool.and_eq_true_iff,rowImplies_exact s closed,rowImplies_exact s closed]
  exact ⟨fun ⟨forward,back⟩ v fits => Bool.eq_iff_iff.mpr ⟨forward v fits,back v fits⟩,
    fun eq => ⟨fun v fits hit => (eq v fits).symm ▸ hit,fun v fits hit => eq v fits ▸ hit⟩⟩

private theorem rowImplies_failure (s : Summary k) (closed : s.Closed) (left right : Row k)
    (failed : rowImplies s left right = false) :
    s.Accepts (s.available right.2) ∧ readRow (s.available right.2) left = true ∧
      readRow (s.available right.2) right = false := by
  simp only [rowImplies,Bool.or_eq_false_iff,Bool.not_eq_false'] at failed
  obtain ⟨fits,off⟩ := available_row_off s closed right failed.1.1 failed.1.2
  exact ⟨fits,failed.2,off⟩

/-- An executable assignment on which two readouts differ. -/
structure RowRefutation (s : Summary k) (left right : Row k) where
  value : Fin k → Bool
  admissible : s.Accepts value
  different : readRow value left ≠ readRow value right

def rowRefutation (s : Summary k) (closed : s.Closed) (left right : Row k) : Option (RowRefutation s left right) :=
  if forward : rowImplies s left right then
    if backward : rowImplies s right left then none else
      have failure := rowImplies_failure s closed right left (Bool.eq_false_iff.mpr backward)
      some ⟨s.available left.2,failure.1,fun eq => Bool.noConfusion (failure.2.2.symm.trans (eq.trans failure.2.1))⟩
  else
    have failure := rowImplies_failure s closed left right (Bool.eq_false_iff.mpr forward)
    some ⟨s.available right.2,failure.1,fun eq => Bool.noConfusion (failure.2.1.symm.trans (eq.trans failure.2.2))⟩

theorem rowRefutation_isSome (s : Summary k) (closed : s.Closed) (left right : Row k) :
    (rowRefutation s closed left right).isSome = true ↔ rowsEquivalent s left right = false := by
  by_cases leftCheck : rowImplies s left right = true <;> by_cases rightCheck : rowImplies s right left = true <;>
    simp [rowRefutation,rowsEquivalent,leftCheck,rightCheck,Bool.eq_false_iff.mpr]

private def varies (row : Row k) : Bool := !row.1 && !row.2.isEmpty

private theorem varies_of_diff {row : Row k} {v w : Fin k → Bool} (different : readRow v row ≠ readRow w row) :
    varies row = true := by
  obtain ⟨fixed,slots⟩ := row
  cases fixed <;> cases slots <;> simp_all [readRow,varies]

private abbrev LastTable (k : Nat) := List (Row k × Nat)

private def hasRow (table : LastTable k) (row : Row k) : Bool :=
  table.any fun entry => decide (entry.1 = row)

private def merge (offset : Nat) (left right : LastTable k) : LastTable k :=
  left.filter (fun entry => !hasRow right entry.1) ++ right.map (fun entry => (entry.1,offset+entry.2))

private theorem hasRow_exact (table : LastTable k) (row : Row k) :
    hasRow table row = true ↔ ∃ i, (row,i) ∈ table := by
  constructor
  · intro found
    obtain ⟨⟨stored,i⟩,listed,same⟩ := List.any_eq_true.mp found
    have : stored = row := of_decide_eq_true same
    exact ⟨i,this ▸ listed⟩
  · rintro ⟨i,listed⟩
    exact List.any_eq_true.mpr ⟨(row,i),listed,by simp⟩

private theorem mem_table_rows (table : LastTable k) (row : Row k) :
    row ∈ table.map Prod.fst ↔ ∃ i, (row,i) ∈ table := by
  constructor
  · intro found
    obtain ⟨⟨other,i⟩,listed,rfl⟩ := List.mem_map.mp found
    exact ⟨i,listed⟩
  · rintro ⟨i,listed⟩
    exact List.mem_map_of_mem (f := Prod.fst) listed

private theorem merge_rows (offset : Nat) (left right : LastTable k) (row : Row k) :
    row ∈ (merge offset left right).map Prod.fst ↔ row ∈ left.map Prod.fst ∨ row ∈ right.map Prod.fst := by
  simp only [merge,List.map_append,List.map_map,Function.comp_def,List.mem_append]
  constructor
  · rintro (fromLeft | fromRight)
    · obtain ⟨a,listed,same⟩ := List.mem_map.mp fromLeft
      exact .inl (List.mem_map.mpr ⟨a,(List.mem_filter.mp listed).1,same⟩)
    · exact .inr fromRight
  · rintro (fromLeft | fromRight)
    · by_cases inRight : row ∈ right.map Prod.fst
      · exact .inr inRight
      · obtain ⟨a,listed,same⟩ := List.mem_map.mp fromLeft
        have absent : hasRow right row = false := Bool.eq_false_iff.mpr
          (fun hits => inRight ((mem_table_rows _ _).mpr ((hasRow_exact _ _).mp hits)))
        exact .inl (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨listed,by simp [same,absent]⟩,same⟩)
    · exact .inr fromRight

private theorem merge_nodup (offset : Nat) (left right : LastTable k)
    (one : (left.map Prod.fst).Nodup) (two : (right.map Prod.fst).Nodup) :
    ((merge offset left right).map Prod.fst).Nodup := by
  simp only [merge,List.map_append,List.map_map,Function.comp_def,List.Nodup,List.pairwise_append]
  refine ⟨?_,two,?_⟩
  · exact (List.pairwise_map.mpr ((List.pairwise_map.mp one).filter _))
  · intro a fromLeft b fromRight same
    subst b
    obtain ⟨entry,listed,rfl⟩ := List.mem_map.mp fromLeft
    have hit := (hasRow_exact _ _).mpr ((mem_table_rows _ _).mp fromRight)
    simpa [hit] using (List.mem_filter.mp listed).2

private inductive Tree (k : Nat) where
  | leaf (row : Row k)
  | branch (left right : Tree k) (width : Nat) (table : LastTable k)

private def Tree.width : Tree k → Nat
  | .leaf _ => 1
  | .branch _ _ width _ => width

private def Tree.height : Tree k → Nat
  | .leaf _ => 1
  | .branch l r _ _ => max (height l) (height r)+1

private theorem Tree.height_pos (t : Tree k) : 1 ≤ t.height := by cases t <;> simp [Tree.height]

private def Tree.table : Tree k → LastTable k
  | .leaf row => if varies row then [(row,1)] else []
  | .branch _ _ _ table => table

private def Tree.join (left right : Tree k) : Tree k :=
  .branch left right (left.width+right.width) (merge left.width left.table right.table)

private def Tree.Good : Tree k → Prop
  | .leaf _ => True
  | .branch l r width table =>
    Good l ∧ Good r ∧ width = l.width+r.width ∧ table = merge l.width l.table r.table

private theorem Tree.width_pos (tree : Tree k) (good : tree.Good) : 0 < tree.width := by
  induction tree with
  | leaf => exact Nat.zero_lt_one
  | branch l r span table il ir =>
    change 0 < span
    rw [good.2.2.1]
    exact Nat.add_pos_left (il good.1) _

private theorem Tree.table_nodup (tree : Tree k) (good : tree.Good) : (tree.table.map Prod.fst).Nodup := by
  induction tree with
  | leaf row => simp only [Tree.table]; split <;> simp
  | branch l r width table il ir =>
    change (table.map Prod.fst).Nodup
    rw [good.2.2.2]
    exact merge_nodup _ _ _ (il good.1) (ir good.2.1)

private def Tree.rowAt : Tree k → Nat → Row k
  | .leaf row,_ => row
  | .branch l r _ _,i => if i < l.width then rowAt l i else rowAt r (i-l.width)

private theorem Tree.at_left (l r : Tree k) (w : Nat) (table : LastTable k) {i : Nat} (inside : i < l.width) :
    (Tree.branch l r w table).rowAt i = l.rowAt i := by simp [Tree.rowAt,inside]

private theorem Tree.at_right (l r : Tree k) (w : Nat) (table : LastTable k) {i : Nat} (inside : l.width ≤ i) :
    (Tree.branch l r w table).rowAt i = r.rowAt (i-l.width) := by simp [Tree.rowAt,Nat.not_lt_of_ge inside]

private theorem Tree.last_entries (tree : Tree k) (good : tree.Good) :
    (∀ row i, (row,i) ∈ tree.table → 0 < i ∧ i ≤ tree.width ∧ tree.rowAt (i-1) = row) ∧
    (∀ i, i < tree.width → varies (tree.rowAt i) = true → ∃ j, (tree.rowAt i,j) ∈ tree.table ∧ i < j) := by
  induction tree with
  | leaf row =>
    constructor
    · intro a i listed
      simp only [Tree.table] at listed
      split at listed
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp listed)
        exact ⟨by decide,Nat.le_refl 1,rfl⟩
      · contradiction
    · intro i within live
      exact ⟨1,by simp [Tree.table,Tree.rowAt,show varies row = true from live],within⟩
  | branch l r width table il ir =>
    obtain ⟨lg,rg,span,stored⟩ := good
    let tree := Tree.branch l r width table
    have left (i : Nat) (inside : i < l.width) : tree.rowAt i = l.rowAt i := Tree.at_left _ _ _ _ inside
    have right (i : Nat) (inside : l.width ≤ i) : tree.rowAt i = r.rowAt (i-l.width) := Tree.at_right _ _ _ _ inside
    have suffix (row : Row k) (i : Nat) (present : (row,i) ∈ r.table) : (row,l.width+i) ∈ tree.table := by
      change _ ∈ table
      rw [stored,merge,List.mem_append]
      exact .inr (List.mem_map.mpr ⟨(row,i),present,rfl⟩)
    refine ⟨?_,?_⟩
    · intro row i listed
      change _ ∈ table at listed
      rw [stored,merge,List.mem_append,List.mem_filter,List.mem_map] at listed
      rcases listed with ⟨present,_⟩ | ⟨⟨row',j⟩,present,same⟩
      · obtain ⟨pos,bound,atRow⟩ := (il lg).1 _ _ present
        exact ⟨pos,by change i ≤ width; omega,(left _ (by omega)).trans atRow⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        obtain ⟨pos,bound,atRow⟩ := (ir rg).1 _ _ present
        have eq : l.width+j-1-l.width = j-1 := by omega
        refine ⟨by omega,by change l.width+j ≤ width; omega,?_⟩
        rw [right _ (by omega),eq,atRow]
    · intro i inside active
      change i < width at inside
      by_cases near : i < l.width
      · rw [left i near] at active ⊢
        obtain ⟨j,present,past⟩ := (il lg).2 i near active
        by_cases hits : hasRow r.table (l.rowAt i) = true
        · obtain ⟨h,member⟩ := (hasRow_exact _ _).mp hits
          have positive := ((ir rg).1 _ _ member).1
          exact ⟨l.width+h,suffix _ _ member,by omega⟩
        · refine ⟨j,?_,past⟩
          change _ ∈ table
          rw [stored,merge,List.mem_append,List.mem_filter]
          exact .inl ⟨present,by simp [Bool.eq_false_iff.mpr hits]⟩
      · have lower : l.width ≤ i := by omega
        rw [right i lower] at active ⊢
        obtain ⟨j,present,past⟩ := (ir rg).2 (i-l.width) (by omega) active
        exact ⟨l.width+j,suffix _ _ present,by omega⟩

private def latest (v w : Fin k → Bool) : LastTable k → Nat
  | [] => 0
  | (row,i)::rest => max (if readRow v row = readRow w row then 0 else i) (latest v w rest)

private theorem latest_hit (v w : Fin k → Bool) (table : LastTable k) (live : 0 < latest v w table) :
    ∃ row, (row,latest v w table) ∈ table ∧ readRow v row ≠ readRow w row := by
  induction table with
  | nil => contradiction
  | cons entry rest ih =>
    obtain ⟨row,i⟩ := entry
    by_cases same : readRow v row = readRow w row
    · simp only [latest,if_pos same,Nat.zero_max] at live ⊢
      obtain ⟨a,stored,diff⟩ := ih live
      exact ⟨a,List.mem_cons_of_mem _ stored,diff⟩
    · simp only [latest,if_neg same] at live ⊢
      by_cases head : latest v w rest ≤ i
      · rw [Nat.max_eq_left head]
        exact ⟨row,by simp,same⟩
      · rw [Nat.max_eq_right (by omega)]
        obtain ⟨a,stored,diff⟩ := ih (by omega)
        exact ⟨a,List.mem_cons_of_mem _ stored,diff⟩

private theorem le_latest (v w : Fin k → Bool) {table : LastTable k} {row : Row k} {i : Nat}
    (stored : (row,i) ∈ table) (different : readRow v row ≠ readRow w row) : i ≤ latest v w table := by
  induction table with
  | nil => contradiction
  | cons entry rest ih =>
    rcases List.mem_cons.mp stored with same | tail
    · subst entry
      simp only [latest,if_neg different]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)

private def Tree.read (tree : Tree k) (v : Fin k → Bool) (i : Nat) : Bool := readRow v (tree.rowAt i)

private def Tree.last (tree : Tree k) (v w : Fin k → Bool) : Nat := latest v w tree.table

private theorem Tree.last_hit (tree : Tree k) (good : tree.Good) (v w : Fin k → Bool)
    (pos : 0 < tree.last v w) :
    tree.last v w ≤ tree.width ∧ tree.read v (tree.last v w-1) ≠ tree.read w (tree.last v w-1) := by
  obtain ⟨row,listed,diff⟩ := latest_hit v w tree.table pos
  obtain ⟨_,inside,same⟩ := (tree.last_entries good).1 _ _ listed
  exact ⟨inside,by simpa only [Tree.read,Tree.last,same] using diff⟩

private theorem Tree.eq_after (tree : Tree k) (good : tree.Good) (v w : Fin k → Bool)
    (i : Nat) (after : tree.last v w ≤ i) (inside : i < tree.width) : tree.read v i = tree.read w i := by
  by_cases diff : tree.read v i = tree.read w i
  · exact diff
  · obtain ⟨j,member,larger⟩ := (tree.last_entries good).2 i inside (varies_of_diff diff)
    have bound : j ≤ tree.last v w := le_latest v w member diff
    omega

private def Tree.seek (v w : Fin k → Bool) : Tree k → Nat → Nat × Nat
  | .leaf _,_ => (0,1)
  | .branch left right _ _,lo =>
    if lo < left.last v w then
      let child := seek v w left lo
      (child.1,child.2+1)
    else
      let child := seek v w right (lo-left.width)
      (left.width+child.1,child.2+1)

private theorem Tree.seek_exact (tree : Tree k) (good : tree.Good) (v w : Fin k → Bool) (lo : Nat)
    (live : lo < tree.last v w) :
    let result := tree.seek v w lo
    lo ≤ result.1 ∧ result.1 < tree.width ∧ tree.read v result.1 ≠ tree.read w result.1 ∧
      (∀ i, lo ≤ i → i < result.1 → tree.read v i = tree.read w i) ∧ result.2 ≤ tree.height := by
  induction tree generalizing lo with
  | leaf row =>
    obtain ⟨bound,diff⟩ := (Tree.leaf row).last_hit good v w (by omega)
    change (Tree.leaf row).last v w ≤ 1 at bound
    have pos : (Tree.leaf row).last v w-1 = 0 := by omega
    rw [pos] at diff
    exact ⟨by omega,show 0 < 1 from by decide,diff,fun _ _ early => (Nat.not_lt_zero _ early).elim,Nat.le_refl 1⟩
  | branch l r width table il ir =>
    obtain ⟨lg,rg,span,stored⟩ := good
    let tree := Tree.branch l r width table
    change lo < tree.last v w at live
    have left (f : Fin k → Bool) (i : Nat) (inside : i < l.width) : tree.read f i = l.read f i :=
      congrArg (readRow f) (Tree.at_left _ _ _ _ inside)
    have right (f : Fin k → Bool) (i : Nat) (inside : l.width ≤ i) : tree.read f i = r.read f (i-l.width) :=
      congrArg (readRow f) (Tree.at_right _ _ _ _ inside)
    by_cases near : lo < l.last v w
    · obtain ⟨atLeast,inside,diff,prior,limit⟩ := il lg lo near
      have height := Nat.le_trans limit (Nat.le_max_left l.height r.height)
      simp only [Tree.seek,if_pos near]
      refine ⟨atLeast,by change _ < width; omega,?_,?_,by simpa only [Tree.height] using Nat.succ_le_succ height⟩
      · rwa [left _ _ inside,left _ _ inside]
      · intro i low before
        have fits : i < l.width := by omega
        rw [left _ _ fits,left _ _ fits]
        exact prior i low before
    · have later : lo-l.width < r.last v w := by
        have okay : tree.Good := ⟨lg,rg,span,stored⟩
        obtain ⟨bound,diff⟩ := tree.last_hit okay v w (by omega)
        have atLeast : lo ≤ tree.last v w-1 := by omega
        by_cases onLeft : tree.last v w-1 < l.width
        · rw [left _ _ onLeft,left _ _ onLeft] at diff
          exact (diff (l.eq_after lg v w _ (by omega) onLeft)).elim
        · have after : l.width ≤ tree.last v w-1 := by omega
          have inside : tree.last v w-1-l.width < r.width := by
            change tree.last v w ≤ width at bound
            omega
          rw [right _ _ after,right _ _ after] at diff
          apply Nat.lt_of_not_ge
          intro no
          exact diff (r.eq_after rg v w _ (by omega) inside)
      obtain ⟨atLeast,inside,diff,prior,limit⟩ := ir rg (lo-l.width) later
      have height := Nat.le_trans limit (Nat.le_max_right l.height r.height)
      simp only [Tree.seek,if_neg near]
      refine ⟨by omega,by change _ < width; omega,?_,?_,by simpa only [Tree.height] using Nat.succ_le_succ height⟩
      · rw [right _ _ (by omega),right _ _ (by omega),Nat.add_sub_cancel_left]
        exact diff
      · intro i low before
        by_cases first : i < l.width
        · rw [left _ _ first,left _ _ first]
          exact l.eq_after lg v w i (by omega) first
        · rw [right _ _ (by omega),right _ _ (by omega)]
          exact prior _ (by omega) (by omega)

structure Program (k : Nat) where
  private tree : Tree k
  private good : tree.Good

def Program.row (row : Row k) : Program k := ⟨.leaf row,trivial⟩

def Program.join (left right : Program k) : Program k :=
  ⟨left.tree.join right.tree,⟨left.good,right.good,rfl,rfl⟩⟩

def Program.width (p : Program k) : Nat := p.tree.width

theorem Program.width_pos (p : Program k) : 0 < p.width := p.tree.width_pos p.good

def Program.height (p : Program k) : Nat := p.tree.height

def Program.read (p : Program k) (v : Fin k → Bool) (i : Nat) : Bool := p.tree.read v i

def Program.entryCount (p : Program k) : Nat := p.tree.table.length

def Program.cachedRows (p : Program k) : List (Row k) := p.tree.table.map Prod.fst

theorem Program.cachedRows_nodup (p : Program k) : p.cachedRows.Nodup := p.tree.table_nodup p.good

@[simp] theorem Program.cachedRows_length (p : Program k) : p.cachedRows.length = p.entryCount := by
  simp [Program.cachedRows,Program.entryCount]

theorem Program.mem_cachedRows_join (left right : Program k) (row : Row k) :
    row ∈ (left.join right).cachedRows ↔ row ∈ left.cachedRows ∨ row ∈ right.cachedRows :=
  merge_rows left.width left.tree.table right.tree.table row

theorem Program.join_child_entries (left right : Program k) :
    left.entryCount ≤ (left.join right).entryCount ∧ right.entryCount ≤ (left.join right).entryCount := by
  rw [← left.cachedRows_length,← right.cachedRows_length,← (left.join right).cachedRows_length]
  exact ⟨nodup_length_of_subset _ _ left.cachedRows_nodup
      (fun row listed => (left.mem_cachedRows_join right row).mpr (.inl listed)),
    nodup_length_of_subset _ _ right.cachedRows_nodup
      (fun row listed => (left.mem_cachedRows_join right row).mpr (.inr listed))⟩

/-- The observed bits per stored row description form a key for the entire ordered observation. -/
def Program.signature (p : Program k) (v : Fin k → Bool) : List Bool :=
  p.tree.table.map fun entry => readRow v entry.1

@[simp] theorem Program.signature_length (p : Program k) (v : Fin k → Bool) :
    (p.signature v).length = p.entryCount := by simp [Program.signature,Program.entryCount]

theorem Program.signature_exact (p : Program k) (v w : Fin k → Bool) :
    p.signature v = p.signature w ↔ ∀ i, i < p.width → p.read v i = p.read w i := by
  constructor
  · intro same i inside
    by_cases diff : p.read v i = p.read w i
    · exact diff
    · obtain ⟨j,present,_⟩ := (p.tree.last_entries p.good).2 i inside (varies_of_diff diff)
      exact (diff (List.map_inj_left.mp same _ present)).elim
  · intro same
    apply List.map_congr_left
    intro entry present
    obtain ⟨pos,inside,atRow⟩ := (p.tree.last_entries p.good).1 _ _ present
    simpa only [Program.read,Tree.read,atRow] using same (entry.2-1) (by change entry.2-1 < p.tree.width; omega)

private def Program.searchFrom (p : Program k) (v w : Fin k → Bool) (last : Unit → Nat) (lo hi : Nat) : Option Nat × Nat :=
  if hi ≤ lo || last () ≤ lo then (none,1)
  else
    let (i,visits) := p.tree.seek v w lo
    (if i < hi then some i else none,visits)

private def Program.search (p : Program k) (v w : Fin k → Bool) (lo hi : Nat) : Option Nat × Nat :=
  p.searchFrom v w (fun () => p.tree.last v w) lo hi

def Program.firstDifference (p : Program k) (v w : Fin k → Bool) (lo hi : Nat) : Option Nat :=
  (p.search v w lo hi).1

def Program.differenceVisits (p : Program k) (v w : Fin k → Bool) (lo hi : Nat) : Nat :=
  (p.search v w lo hi).2

theorem Program.difference_exact (p : Program k) (v w : Fin k → Bool) (lo hi : Nat) :
    FirstDifference (p.read v) (p.read w) p.width lo hi (p.firstDifference v w lo hi) ∧
      p.differenceVisits v w lo hi ≤ p.height := by
  unfold Program.firstDifference Program.differenceVisits Program.search Program.searchFrom
  by_cases empty : hi ≤ lo
  · simp only [empty,decide_true,Bool.true_or,ite_true]
    exact ⟨fun _ _ _ _ => by omega,p.tree.height_pos⟩
  · by_cases noLater : p.tree.last v w ≤ lo
    · simp only [noLater,decide_true,Bool.or_true,ite_true]
      exact ⟨fun i lower _ inside => p.tree.eq_after p.good v w i (by omega) inside,
        p.tree.height_pos⟩
    · obtain ⟨atLeast,inside,diff,prior,visits⟩ := p.tree.seek_exact p.good v w lo (by omega)
      simp only [empty,noLater,decide_false,Bool.false_or,ite_false]
      by_cases within : (p.tree.seek v w lo).1 < hi
      · simp only [if_pos within]
        exact ⟨⟨atLeast,within,inside,diff,prior⟩,visits⟩
      · simp only [if_neg within]
        exact ⟨fun i lower upper _ => prior i lower (by omega),visits⟩

theorem Program.firstDifference_congr (p : Program k) {a b c d : Fin k → Bool} (lo hi : Nat)
    (left : p.signature a = p.signature c) (right : p.signature b = p.signature d) :
    p.firstDifference a b lo hi = p.firstDifference c d lo hi :=
  ((p.difference_exact a b lo hi).1.congr ((p.signature_exact a c).mp left)
    ((p.signature_exact b d).mp right)).unique (p.difference_exact c d lo hi).1

private structure RowRewrite (k : Nat) where
  original : Row k
  representative : Row k
  lastIndex : Nat

private def RowRewrite.entry (rule : RowRewrite k) : Row k × Nat := (rule.original,rule.lastIndex)

private def compileRewrites (s : Summary k) (seen : List (Row k)) : LastTable k → List (RowRewrite k)
  | [] => []
  | (row,i)::rest =>
    match seen.find? (rowsEquivalent s row) with
    | some rep => ⟨row,rep,i⟩ :: compileRewrites s seen rest
    | none => ⟨row,row,i⟩ :: compileRewrites s (row::seen) rest

private def RewritesValid (s : Summary k) (rules : List (RowRewrite k)) : Prop :=
  ∀ rule ∈ rules, ∀ v, s.Accepts v → readRow v rule.original = readRow v rule.representative

private theorem compileRewrites_exact (s : Summary k) (closed : s.Closed) (seen : List (Row k))
    (table : LastTable k) :
    (compileRewrites s seen table).map RowRewrite.entry = table ∧ RewritesValid s (compileRewrites s seen table) := by
  induction table generalizing seen with
  | nil => simp [compileRewrites,RewritesValid]
  | cons entry rest ih =>
    obtain ⟨row,i⟩ := entry
    cases found : seen.find? (rowsEquivalent s row) with
    | none =>
      obtain ⟨tail,valid⟩ := ih (row::seen)
      rw [compileRewrites,found]
      refine ⟨by simp [RowRewrite.entry,tail],?_⟩
      intro rule listed v fits
      rcases List.mem_cons.mp listed with rfl | remain
      · rfl
      · exact valid rule remain v fits
    | some rep =>
      obtain ⟨tail,valid⟩ := ih seen
      rw [compileRewrites,found]
      refine ⟨by simp [RowRewrite.entry,tail],?_⟩
      intro rule listed v fits
      rcases List.mem_cons.mp listed with rfl | remain
      · exact (rowsEquivalent_exact s closed row rep).mp (List.find?_some found) v fits
      · exact valid rule remain v fits

private def insertLast (row : Row k) (i : Nat) : LastTable k → LastTable k
  | [] => [(row,i)]
  | (other,j)::tail =>
    if row = other then (other,max i j)::tail else (other,j)::insertLast row i tail

private theorem latest_insertLast (v w : Fin k → Bool) (row : Row k) (i : Nat) (table : LastTable k) :
    latest v w (insertLast row i table) = max (if readRow v row = readRow w row then 0 else i) (latest v w table) := by
  induction table with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨other,j⟩ := entry
    by_cases same : row = other
    · subst other
      by_cases equal : readRow v row = readRow w row
      · simp [insertLast,latest,equal]
      · simp [insertLast,latest,equal,Nat.max_assoc]
    · simp only [insertLast,if_neg same,latest,ih]
      ac_rfl

private theorem insertLast_size (row : Row k) (i : Nat) (table : LastTable k) :
    (insertLast row i table).length ≤ table.length+1 := by
  induction table with
  | nil => exact Nat.le_refl 1
  | cons entry tail ih =>
    obtain ⟨other,j⟩ := entry
    simp only [insertLast]
    split <;> simp_all <;> omega

private def compressRewrites : List (RowRewrite k) → LastTable k
  | [] => []
  | rule::rest =>
    let tail := compressRewrites rest
    if varies rule.representative then insertLast rule.representative rule.lastIndex tail else tail

private theorem compressRewrites_size (rules : List (RowRewrite k)) :
    (compressRewrites rules).length ≤ rules.length := by
  induction rules with
  | nil => exact Nat.le_refl 0
  | cons head tail ih =>
    simp only [compressRewrites,List.length_cons]
    split
    · exact Nat.le_trans (insertLast_size _ _ _) (Nat.succ_le_succ ih)
    · omega

private theorem latest_compressRewrites (s : Summary k) (rules : List (RowRewrite k)) (valid : RewritesValid s rules)
    (v w : Fin k → Bool) (goodV : s.Accepts v) (goodW : s.Accepts w) :
    latest v w (compressRewrites rules) = latest v w (rules.map RowRewrite.entry) := by
  induction rules with
  | nil => rfl
  | cons head rest ih =>
    have sameV := valid head (by simp) v goodV
    have sameW := valid head (by simp) w goodW
    have tail := ih (fun rule listed => valid rule (List.mem_cons_of_mem _ listed))
    by_cases dynamic : varies head.representative = true
    · simp only [compressRewrites,if_pos dynamic,latest_insertLast,tail,List.map_cons,RowRewrite.entry,latest,sameV,sameW]
    · have equal : readRow v head.representative = readRow w head.representative :=
        Decidable.byContradiction fun unequal => dynamic (varies_of_diff unequal)
      simp only [compressRewrites,if_neg dynamic,tail,List.map_cons,RowRewrite.entry,latest,sameV,sameW,equal,if_true,Nat.zero_max]

/-- A compressed root comparison cache retains its row rewrites for later boundary validation. -/
structure Quotient (p : Program k) (s : Summary k) where
  private rules : List (RowRewrite k)
  private ordered : rules.map RowRewrite.entry = p.tree.table
  private valid : RewritesValid s rules
  private table : LastTable k
  private cache_exact : table = compressRewrites rules

def Quotient.prepare (p : Program k) (s : Summary k) (closed : s.Closed) : Quotient p s :=
  let constants : List (Row k) := [(false,[]),(true,[])]
  let rules := compileRewrites s constants p.tree.table
  have checked := compileRewrites_exact s closed constants p.tree.table
  ⟨rules,checked.1,checked.2,compressRewrites rules,rfl⟩

def Quotient.entryCount {p : Program k} {s : Summary k} (q : Quotient p s) : Nat := q.table.length

theorem Quotient.entryCount_le {p : Program k} {s : Summary k} (q : Quotient p s) :
    q.entryCount ≤ p.entryCount := by
  have count := congrArg List.length q.ordered
  rw [List.length_map] at count
  simpa [Quotient.entryCount,Program.entryCount,q.cache_exact,← count] using compressRewrites_size q.rules

/-- A proved restriction of admissible inputs reuses both cached structures. -/
def Quotient.restrict {p : Program k} {s t : Summary k} (q : Quotient p s)
    (subset : ∀ v, t.Accepts v → s.Accepts v) : Quotient p t :=
  ⟨q.rules,q.ordered,fun row mem v fits => q.valid row mem v (subset v fits),q.table,q.cache_exact⟩

@[simp] theorem Quotient.restrict_count {p : Program k} {s t : Summary k} (q : Quotient p s)
    (subset : ∀ v, t.Accepts v → s.Accepts v) : (q.restrict subset).entryCount = q.entryCount := rfl

private theorem checkRewrites_exact (s : Summary k) (closed : s.Closed) (rules : List (RowRewrite k)) :
    (rules.all (fun rule => rowsEquivalent s rule.original rule.representative)) = true ↔ RewritesValid s rules := by
  simp only [RewritesValid,List.all_eq_true,rowsEquivalent_exact s closed]

/-- The cached choices of representatives still agree on every input of the replacement boundary. -/
def Quotient.Compatible {p : Program k} {s : Summary k} (q : Quotient p s) (t : Summary k) : Prop :=
  RewritesValid t q.rules

theorem Quotient.compatible_of_subset {p : Program k} {s t : Summary k} (q : Quotient p s)
    (subset : ∀ v, t.Accepts v → s.Accepts v) : q.Compatible t :=
  fun row listed v fits => q.valid row listed v (subset v fits)

/-- Check each cached row rewrite under a replacement boundary, without replaying the program. -/
def Quotient.retarget {p : Program k} {s : Summary k} (q : Quotient p s) (t : Summary k) (closed : t.Closed) :
    Option (Quotient p t) :=
  if ok : q.rules.all (fun rule => rowsEquivalent t rule.original rule.representative) then
    some ⟨q.rules,q.ordered,(checkRewrites_exact t closed _).mp ok,q.table,q.cache_exact⟩
  else none

theorem Quotient.retarget_isSome {p : Program k} {s : Summary k} (q : Quotient p s) (t : Summary k) (closed : t.Closed) :
    (q.retarget t closed).isSome = true ↔ q.Compatible t := by
  unfold Quotient.Compatible
  rw [← checkRewrites_exact t closed]
  unfold Quotient.retarget
  split <;> simp_all

theorem Quotient.retarget_count {p : Program k} {s t : Summary k} (q : Quotient p s) (closed : t.Closed)
    (next : Quotient p t) (found : q.retarget t closed = some next) : next.entryCount = q.entryCount := by
  unfold Quotient.retarget at found
  split at found
  · obtain rfl := Option.some.inj found
    rfl
  · contradiction

/-- A failed reuse check identifies the cached substitution and a legal input that distinguishes it. -/
structure Quotient.Refutation {p : Program k} {s : Summary k} (q : Quotient p s) (t : Summary k) where
  original : Row k
  representative : Row k
  witness : RowRefutation t original representative
  private used : ∃ rule ∈ q.rules, rule.original = original ∧ rule.representative = representative

def Quotient.refute {p : Program k} {s : Summary k} (q : Quotient p s) (t : Summary k) (closed : t.Closed) :
    Option (q.Refutation t) :=
  match found : q.rules.find? (fun rule => !rowsEquivalent t rule.original rule.representative) with
  | none => none
  | some rule => (rowRefutation t closed rule.original rule.representative).map fun witness =>
    ⟨rule.original,rule.representative,witness,⟨rule,List.mem_of_find?_eq_some found,rfl,rfl⟩⟩

theorem Quotient.refute_isSome {p : Program k} {s : Summary k} (q : Quotient p s) (t : Summary k) (closed : t.Closed) :
    (q.refute t closed).isSome = true ↔ (q.retarget t closed).isSome = false := by
  unfold Quotient.refute
  split
  · rename_i found
    have all := List.find?_eq_none.mp found
    have good : (q.retarget t closed).isSome = true := by
      apply (q.retarget_isSome t closed).mpr
      apply (checkRewrites_exact t closed _).mp
      exact List.all_eq_true.mpr (fun rule listed => Bool.eq_iff_iff.mpr ⟨fun _ => rfl,
        fun _ => by cases hit : rowsEquivalent t rule.original rule.representative <;> simp_all⟩)
    simp [good]
  · rename_i rule found
    have hit := List.find?_some (p := fun entry : RowRewrite k => !rowsEquivalent t entry.original entry.representative) found
    have bad : rowsEquivalent t rule.original rule.representative = false := by simpa only [Bool.not_eq_true'] using hit
    have impossible : (q.retarget t closed).isSome = false := by
      apply Bool.eq_false_iff.mpr
      intro success
      have all := (checkRewrites_exact t closed _).mpr ((q.retarget_isSome t closed).mp success)
      have check := List.all_eq_true.mp all rule (List.mem_of_find?_eq_some found)
      rw [bad] at check
      contradiction
    simp [impossible,(rowRefutation_isSome t closed _ _).mpr bad]

private theorem Quotient.latest_exact {p : Program k} {s : Summary k} (q : Quotient p s) (v w : Fin k → Bool)
    (left : s.Accepts v) (right : s.Accepts w) : latest v w q.table = p.tree.last v w := by
  rw [q.cache_exact,latest_compressRewrites s q.rules q.valid v w left right,q.ordered,Tree.last]

private def Quotient.search {p : Program k} {s : Summary k} (q : Quotient p s)
    (v w : Fin k → Bool) (lo hi : Nat) : Option Nat × Nat :=
  p.searchFrom v w (fun () => latest v w q.table) lo hi

/-- The compressed cache decides the root test. A hit descends through the existing tree. -/
def Quotient.firstDifference {p : Program k} {s : Summary k} (q : Quotient p s)
    {v w : Fin k → Bool} (_ : s.Accepts v) (_ : s.Accepts w) (lo hi : Nat) : Option Nat :=
  (q.search v w lo hi).1

def Quotient.differenceVisits {p : Program k} {s : Summary k} (q : Quotient p s)
    {v w : Fin k → Bool} (_ : s.Accepts v) (_ : s.Accepts w) (lo hi : Nat) : Nat :=
  (q.search v w lo hi).2

theorem Quotient.firstDifference_exact {p : Program k} {s : Summary k} (q : Quotient p s)
    {v w : Fin k → Bool} (left : s.Accepts v) (right : s.Accepts w) (lo hi : Nat) :
    q.firstDifference left right lo hi = p.firstDifference v w lo hi := by
  unfold Quotient.firstDifference Quotient.search Program.firstDifference Program.search
  rw [q.latest_exact v w left right]

theorem Quotient.differenceVisits_exact {p : Program k} {s : Summary k} (q : Quotient p s)
    {v w : Fin k → Bool} (left : s.Accepts v) (right : s.Accepts w) (lo hi : Nat) :
    q.differenceVisits left right lo hi = p.differenceVisits v w lo hi := by
  unfold Quotient.differenceVisits Quotient.search Program.differenceVisits Program.search
  rw [q.latest_exact v w left right]

private def Tree.flatten : Tree k → List (Row k)
  | .leaf row => [row]
  | .branch left right _ _ => flatten left++flatten right

private theorem Tree.flatten_length (tree : Tree k) (good : tree.Good) : tree.flatten.length = tree.width := by
  induction tree with
  | leaf => rfl
  | branch l r width table il ir =>
    obtain ⟨lg,rg,span,_⟩ := good
    simp only [Tree.flatten,List.length_append,il lg,ir rg,Tree.width,span]

private theorem Tree.rowAt_flatten (tree : Tree k) (good : tree.Good) (i : Nat) (inside : i < tree.flatten.length) :
    tree.rowAt i = tree.flatten[i] := by
  induction tree generalizing i with
  | leaf row =>
    have index : i = 0 := by change i < 1 at inside; omega
    subst i
    rfl
  | branch l r width table il ir =>
    obtain ⟨lg,rg,_,_⟩ := good
    have size := l.flatten_length lg
    by_cases left : i < l.width
    · rw [Tree.at_left _ _ _ _ left]
      have fits : i < l.flatten.length := by omega
      exact (il lg i fits).trans (List.getElem_append_left fits).symm
    · have fits : i-l.width < r.flatten.length := by
        change i < (l.flatten++r.flatten).length at inside
        rw [List.length_append] at inside
        omega
      rw [Tree.at_right _ _ _ _ (by omega)]
      rw [ir rg (i-l.width) fits]
      change _ = (l.flatten++r.flatten)[i]'(by exact inside)
      rw [List.getElem_append_right (by omega)]
      congr 1
      omega

def Program.flatten (p : Program k) : List (Row k) := p.tree.flatten

@[simp] theorem Program.flatten_length (p : Program k) : p.flatten.length = p.width := p.tree.flatten_length p.good

theorem Program.read_flatten (p : Program k) (v : Fin k → Bool) (i : Nat) (inside : i < p.flatten.length) :
    p.read v i = readRow v p.flatten[i] := congrArg (readRow v) (p.tree.rowAt_flatten p.good i inside)

@[simp] theorem Program.width_row (row : Row k) : (Program.row row).width = 1 := rfl

@[simp] theorem Program.width_join (l r : Program k) : (l.join r).width = l.width+r.width := rfl

@[simp] theorem Program.height_join (l r : Program k) : (l.join r).height = max l.height r.height+1 := rfl

def Program.ofRows (rows : List (Row k)) : Option (Program k) :=
  (NamedBalancedFold.balanced rows).map (fun tree => tree.fold Program.join Program.row)

theorem Program.ofRows_flatten (rows : List (Row k)) (p : Program k) (found : Program.ofRows rows = some p) :
    p.flatten = rows := by
  have ordered := NamedBalancedFold.balanced_flat rows
  cases built : NamedBalancedFold.balanced rows with
  | none => simp [Program.ofRows,built] at found
  | some tree =>
    simp only [Program.ofRows,built,Option.map_some',Option.some.injEq] at found
    simp only [built,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil] at ordered
    rw [← found,tree.fold_map Program.join Program.row Program.flatten List.append (fun _ _ => rfl),tree.fold_append]
    change tree.flat.flatMap (fun row => [row]) = rows
    rw [List.flatMap_singleton',ordered]

theorem Program.ofRows_isSome (rows : List (Row k)) : (Program.ofRows rows).isSome = true ↔ rows ≠ [] := by
  cases h : Program.ofRows rows with
  | none =>
    have empty : NamedBalancedFold.balanced rows = none := by
      cases hh : NamedBalancedFold.balanced rows <;> simp_all [Program.ofRows]
    have ordered := NamedBalancedFold.balanced_flat rows
    simp [empty] at ordered
    simp [← ordered]
  | some p =>
    simp only [Option.isSome_some,true_iff]
    intro empty
    have length := congrArg List.length (Program.ofRows_flatten rows p h)
    simp only [empty,List.length_nil,p.flatten_length] at length
    exact Nat.ne_of_gt p.width_pos length

/-- A doubling links the same program twice, sharing both its syntax and its cache. -/
def Program.repeatPow2 (p : Program k) : Nat → Program k
  | 0 => p
  | n+1 => let half := repeatPow2 p n; half.join half

theorem Program.repeatPow2_width (p : Program k) (n : Nat) : (p.repeatPow2 n).width = p.width*2^n := by
  induction n with
  | zero => simp [Program.repeatPow2]
  | succ n ih => simp only [Program.repeatPow2,Program.width_join,ih,Nat.pow_succ,Nat.mul_assoc,Nat.mul_two,Nat.mul_add]

theorem Program.repeatPow2_height (p : Program k) (n : Nat) : (p.repeatPow2 n).height = p.height+n := by
  induction n with
  | zero => simp [Program.repeatPow2]
  | succ n ih => simp only [Program.repeatPow2,Program.height_join,Nat.max_self,ih,Nat.add_succ]

theorem Program.repeatPow2_cached (p : Program k) (n : Nat) (row : Row k) :
    row ∈ (p.repeatPow2 n).cachedRows ↔ row ∈ p.cachedRows := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Program.repeatPow2,Program.mem_cachedRows_join,ih,or_self]

theorem Program.repeatPow2_entries (p : Program k) (n : Nat) : (p.repeatPow2 n).entryCount = p.entryCount := by
  rw [← Program.cachedRows_length,← p.cachedRows_length]
  exact Nat.le_antisymm (nodup_length_of_subset _ _ (p.repeatPow2 n).cachedRows_nodup
    (fun row used => (p.repeatPow2_cached n row).mp used))
    (nodup_length_of_subset _ _ p.cachedRows_nodup (fun row used => (p.repeatPow2_cached n row).mpr used))

theorem Program.repeatPow2_read (p : Program k) (v : Fin k → Bool) (n i : Nat)
    (inside : i < (p.repeatPow2 n).width) : (p.repeatPow2 n).read v i = p.read v (i%p.width) := by
  induction n generalizing i with
  | zero =>
    change i < p.width at inside
    rw [Program.repeatPow2,Nat.mod_eq_of_lt inside]
  | succ n ih =>
    let child := p.repeatPow2 n
    change i < child.width+child.width at inside
    change readRow v ((child.tree.join child.tree).rowAt i) = _
    simp only [Tree.join]
    by_cases onLeft : i < child.width
    · rw [Tree.at_left _ _ _ _ onLeft]
      exact ih i onLeft
    · rw [Tree.at_right _ _ _ _ (by change child.width ≤ i; omega)]
      change (p.repeatPow2 n).read v (i-child.width) = _
      have fits : i-child.width < child.width := by omega
      rw [ih _ fits]
      have zero : child.width%p.width = 0 := by simp [child,p.repeatPow2_width]
      have shift := Nat.add_mod (i-child.width) child.width p.width
      rw [Nat.sub_add_cancel (by omega : child.width ≤ i),zero,Nat.add_zero,Nat.mod_mod] at shift
      rw [← shift]

theorem Program.ofRows_readList (rows : List (Row k)) (p : Program k) (v : Fin k → Bool)
    (found : Program.ofRows rows = some p) :
    List.ofFn (fun i : Fin p.width => p.read v i) = rows.map (readRow v) := by
  rw [← Program.ofRows_flatten rows p found]
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_map,p.flatten_length]
  · intro i low high
    rw [List.getElem_ofFn,List.getElem_map]
    exact p.read_flatten v i (by simpa using low)

/-- An exact observational key cannot merge any pair of inputs when every port is read separately. -/
theorem Program.signature_singletons (p : Program k)
    (found : Program.ofRows (List.ofFn fun i : Fin k => (false,[i])) = some p) (v w : Fin k → Bool) :
    p.signature v = p.signature w ↔ v = w := by
  refine ⟨?_,fun same => congrArg p.signature same⟩
  intro same
  have width : p.width = k := by
    simpa only [p.flatten_length,List.length_ofFn] using congrArg List.length (Program.ofRows_flatten _ p found)
  funext i
  have inside : i.val < p.width := by simpa only [width] using i.isLt
  have observation := (p.signature_exact v w).mp same i.val inside
  have r (values : Fin k → Bool) : p.read values i.val = values i := by
    have flat := Program.ofRows_flatten _ p found
    have pos : i.val < p.flatten.length := by simpa using inside
    have read := p.read_flatten values i.val pos
    have rowAt : p.flatten[i.val] = (false,[i]) := by simp [flat]
    rw [rowAt] at read
    simpa [readRow] using read
  rw [r v,r w] at observation
  exact observation

/-- The existing least witness projection gives the readout rows for a named constraint bag. -/
def leastPlan (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) (outputs : List (Fin n)) :
    ProjectedWitness k :=
  (WitnessTransfer.fromBag (summarize clauses id) expose id).project (summarize clauses expose) outputs

theorem leastPlan_program (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) (outputs : List (Fin n))
    (v : Fin k → Bool) (legal : (summarize clauses expose).Accepts v)
    (p : Program (leastPlan clauses expose outputs).key.length)
    (found : Program.ofRows (leastPlan clauses expose outputs).rows = some p) :
    let plan := leastPlan clauses expose outputs
    List.ofFn (fun i : Fin p.width => p.read (plan.input v).get i) =
      outputs.map ((summarize clauses id).choose expose v) := by
  dsimp only
  rw [p.ofRows_readList _ _ found]
  change (leastPlan clauses expose outputs).read ((leastPlan clauses expose outputs).input v) = _
  rw [leastPlan,WitnessTransfer.project_exact _ _ (summarize_closed _ _) _ v legal,WitnessTransfer.run_fromBag]
  rfl

def Program.word (p : Program k) (v : Fin k → Bool) (origin i : Int) : Bool :=
  if origin ≤ i ∧ i < origin+(p.width : Int) then p.read v (i-origin).toNat else false

theorem Program.word_at (p : Program k) (v : Fin k → Bool) (origin : Int) (i : Nat) (inside : i < p.width) :
    p.word v origin (origin+(i : Int)) = p.read v i := by
  have within : origin ≤ origin+(i : Int) ∧ origin+(i : Int) < origin+(p.width : Int) := by omega
  rw [Program.word,if_pos within,show origin+(i : Int)-origin = (i : Int) by omega]
  simp

def Program.cellAt (p : Program k) (v : Fin k → Bool) (origin : Int) (time : Nat) : Config :=
  HighLifeRowBlocks.read (p.word v origin) (time : Int)

theorem Program.cellAt_exact (p : Program k) (v : Fin k → Bool) (origin : Int) (time : Nat) :
    p.cellAt v origin time = evolve highLife time (UniformRows.place (HighLifeRowBlocks.row (p.word v origin))) :=
  read_nat _ _

theorem Program.cellAt_advance (p : Program k) (v : Fin k → Bool) (origin : Int) (time ticks : Nat) :
    p.cellAt v origin (time+ticks) = evolve highLife ticks (p.cellAt v origin time) := by
  rw [p.cellAt_exact,p.cellAt_exact,evolve_add]

theorem Program.signature_cellAt (p : Program k) (v w : Fin k → Bool) (origin : Int) (time : Nat) :
    p.signature v = p.signature w ↔ p.cellAt v origin time = p.cellAt w origin time := by
  constructor
  · intro same
    have sameWord : p.word v origin = p.word w origin := by
      funext i
      by_cases within : origin ≤ i ∧ i < origin+(p.width : Int)
      · simp only [Program.word,if_pos within]
        exact (p.signature_exact v w).mp same _ (by omega)
      · simp [Program.word,within]
    simp [Program.cellAt,sameWord]
  · intro same
    apply (p.signature_exact v w).mpr
    intro i within
    rw [← p.word_at v origin i within,← p.word_at w origin i within,
      ← recover (p.word v origin) (time : Int),← recover (p.word w origin) (time : Int)]
    change Bool.xor (p.cellAt v origin time _) _ = Bool.xor (p.cellAt w origin time _) _
    rw [same]

theorem Program.difference_markers (p : Program k) (v w : Fin k → Bool) (origin : Int) (time lo hi : Nat) :
    let marker := fun i : Nat => ((0,4*(origin+(i : Int))+1) : Point)
    FirstDifference (fun i => p.cellAt v origin time (marker i)) (fun i => p.cellAt w origin time (marker i))
      p.width lo hi (p.firstDifference v w lo hi) := by
  let x (i : Nat) := p.cellAt v origin time (0,4*(origin+(i : Int))+1)
  let y (i : Nat) := p.cellAt w origin time (0,4*(origin+(i : Int))+1)
  let bit := decide (2 ≤ (phase (time : Int)).val)
  have correct (i : Nat) (inside : i < p.width) : (p.read v i = p.read w i) ↔ x i = y i := by
    rw [← p.word_at v origin i inside,← p.word_at w origin i inside,
      ← recover (p.word v origin) (time : Int),← recover (p.word w origin) (time : Int)]
    change Bool.xor (x i) bit = Bool.xor (y i) bit ↔ x i = y i
    cases bit <;> cases x i <;> cases y i <;> decide
  have first := (p.difference_exact v w lo hi).1
  cases hit : p.firstDifference v w lo hi with
  | none =>
    rw [hit] at first
    exact fun i a b c => (correct i c).mp (first i a b c)
  | some i =>
    rw [hit] at first
    obtain ⟨a,b,c,d,e⟩ := first
    exact ⟨a,b,c,fun same => d ((correct i c).mpr same),fun j l r => (correct j (by omega)).mp (e j l r)⟩

end CVLab.HighLifeRowBlocks.Clause.WitnessWindow
