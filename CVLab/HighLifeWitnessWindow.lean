import CVLab.HighLifeMinimalWitnessKey
import CVLab.BooleanCostPath
import Std.Data.TreeMap.Lemmas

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

/-- The boundary information needed for row checks can be read from any closed representation. -/
structure RowBoundary (k : Nat) where
  consistent : Bool
  positive : Fin k → Bool
  negative : Fin k → Bool
  reaches : Fin k → Fin k → Bool

def RowBoundary.ofSummary (s : Summary k) : RowBoundary k :=
  ⟨s.consistent,s.positive.get,s.negative.get,s.reaches⟩

def RowBoundary.Represents (b : RowBoundary k) (s : Summary k) : Prop :=
  b.consistent = s.consistent ∧ b.positive = s.positive.get ∧
    b.negative = s.negative.get ∧ b.reaches = s.reaches

theorem RowBoundary.ofSummary_exact (s : Summary k) : (RowBoundary.ofSummary s).Represents s :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Check implication using the greatest legal valuation that leaves the right row false. -/
def RowBoundary.implies (b : RowBoundary k) (left right : Row k) : Bool :=
  !b.consistent || (right.1 || right.2.any b.positive) ||
    !readRow (fun i => !b.negative i && !(right.2.any (b.reaches i))) left

def rowImplies (s : Summary k) (left right : Row k) : Bool :=
  (RowBoundary.ofSummary s).implies left right

private theorem rowImplies_formula (s : Summary k) (left right : Row k) :
    rowImplies s left right =
      (!s.consistent || s.rowFixed right.1 right.2 || !readRow (s.available right.2) left) := rfl

theorem rowImplies_exact (s : Summary k) (closed : s.Closed) (left right : Row k) :
    rowImplies s left right = true ↔ ∀ v, s.Accepts v → readRow v left = true → readRow v right = true := by
  by_cases nonempty : s.consistent = true
  · by_cases fixed : s.rowFixed right.1 right.2 = true
    · simp only [rowImplies_formula,nonempty,fixed,Bool.not_true,Bool.false_or,Bool.true_or,true_iff]
      intro v fits _
      simp only [Summary.rowFixed,Bool.or_eq_true_iff,List.any_eq_true] at fixed
      rcases fixed with on | ⟨i,listed,pinned⟩
      · exact (readRow_true _ _).mpr (.inl on)
      · exact (readRow_true _ _).mpr (.inr ⟨i,listed,fits.2.1 i pinned⟩)
    · have unforced := Bool.eq_false_iff.mpr fixed
      obtain ⟨largestFits,rightOff⟩ := available_row_off s closed right nonempty unforced
      simp only [rowImplies_formula,nonempty,unforced,Bool.not_true,Bool.false_or,Bool.not_eq_true']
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
  · simp only [rowImplies_formula,Bool.eq_false_iff.mpr nonempty,Bool.not_false,Bool.true_or,true_iff]
    exact fun v fits _ => (nonempty (closed.consistent_exact.mpr ⟨v,fits⟩)).elim

def rowsEquivalent (s : Summary k) (left right : Row k) : Bool :=
  rowImplies s left right && rowImplies s right left

def RowBoundary.equivalent (b : RowBoundary k) (left right : Row k) : Bool :=
  b.implies left right && b.implies right left

theorem RowBoundary.equivalent_eq {b : RowBoundary k} {s : Summary k} (same : b.Represents s)
    (left right : Row k) : b.equivalent left right = rowsEquivalent s left right := by
  obtain ⟨consistent,positive,negative,reaches⟩ := same
  simp only [equivalent,implies,consistent,positive,negative,reaches,rowsEquivalent,rowImplies,ofSummary]

theorem rowsEquivalent_exact (s : Summary k) (closed : s.Closed) (left right : Row k) :
    rowsEquivalent s left right = true ↔ ∀ v, s.Accepts v → readRow v left = readRow v right := by
  rw [rowsEquivalent,Bool.and_eq_true_iff,rowImplies_exact s closed,rowImplies_exact s closed]
  exact ⟨fun ⟨forward,back⟩ v fits => Bool.eq_iff_iff.mpr ⟨forward v fits,back v fits⟩,
    fun eq => ⟨fun v fits hit => (eq v fits).symm ▸ hit,fun v fits hit => eq v fits ▸ hit⟩⟩

def RowBoundary.Exact (b : RowBoundary k) (admitted : (Fin k → Bool) → Prop) : Prop :=
  ∀ left right, b.equivalent left right = true ↔ ∀ v, admitted v → readRow v left = readRow v right

theorem RowBoundary.Represents.exact {b : RowBoundary k} {s : Summary k} (same : b.Represents s)
    (closed : s.Closed) : b.Exact s.Accepts := by
  intro left right
  rw [RowBoundary.equivalent_eq same]
  exact rowsEquivalent_exact s closed left right

private theorem rowImplies_failure (s : Summary k) (closed : s.Closed) (left right : Row k)
    (failed : rowImplies s left right = false) :
    s.Accepts (s.available right.2) ∧ readRow (s.available right.2) left = true ∧
      readRow (s.available right.2) right = false := by
  simp only [rowImplies_formula,Bool.or_eq_false_iff,Bool.not_eq_false'] at failed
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

/-- Syntactically nonconstant rows, before taking boundary constraints into account. -/
def varies (row : Row k) : Bool := !row.1 && !row.2.isEmpty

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

private theorem Tree.cached_varies (tree : Tree k) (good : tree.Good) {row : Row k}
    (present : row ∈ tree.table.map Prod.fst) : varies row = true := by
  induction tree with
  | leaf data =>
    simp only [Tree.table] at present
    split at present
    · have eq : row = data := by simpa using present
      subst row
      assumption
    · contradiction
  | branch l r width table il ir =>
    change row ∈ table.map Prod.fst at present
    rw [good.2.2.2,merge_rows] at present
    exact present.elim (il good.1) (ir good.2.1)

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

private def compileRewrites (b : RowBoundary k) (seen : List (Row k)) : LastTable k → List (RowRewrite k)
  | [] => []
  | (row,i)::rest =>
    match seen.find? (b.equivalent row) with
    | some rep => ⟨row,rep,i⟩ :: compileRewrites b seen rest
    | none => ⟨row,row,i⟩ :: compileRewrites b (row::seen) rest

private def RewritesValid (admitted : (Fin k → Bool) → Prop) (rules : List (RowRewrite k)) : Prop :=
  ∀ rule ∈ rules, ∀ v, admitted v → readRow v rule.original = readRow v rule.representative

private theorem compileRewrites_exact {admitted : (Fin k → Bool) → Prop} {b : RowBoundary k}
    (correct : b.Exact admitted) (seen : List (Row k))
    (table : LastTable k) :
    (compileRewrites b seen table).map RowRewrite.entry = table ∧ RewritesValid admitted (compileRewrites b seen table) := by
  induction table generalizing seen with
  | nil => simp [compileRewrites,RewritesValid]
  | cons entry rest ih =>
    obtain ⟨row,i⟩ := entry
    cases found : seen.find? (b.equivalent row) with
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
      · exact (correct row rep).mp (List.find?_some found) v fits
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

private theorem mem_insertLast (row probe : Row k) (i : Nat) (table : LastTable k) :
    probe ∈ (insertLast row i table).map Prod.fst ↔ probe = row ∨ probe ∈ table.map Prod.fst := by
  induction table with
  | nil => simp [insertLast]
  | cons entry tail ih =>
    obtain ⟨other,j⟩ := entry
    by_cases same : row = other
    · subst other
      simp [insertLast,or_assoc]
    · simp only [insertLast,if_neg same,List.map_cons,List.mem_cons,ih]
      simp [or_assoc,or_left_comm,or_comm,eq_comm]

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

private theorem compressRewrites_contains (rules : List (RowRewrite k)) (rule : RowRewrite k)
    (used : rule ∈ rules) (dynamic : varies rule.representative = true) :
    rule.representative ∈ (compressRewrites rules).map Prod.fst := by
  induction rules with
  | nil => contradiction
  | cons head tail ih =>
    rcases List.mem_cons.mp used with rfl | later
    · simp only [compressRewrites,if_pos dynamic,mem_insertLast,true_or]
    · by_cases live : varies head.representative = true
      · simp only [compressRewrites,if_pos live,mem_insertLast]
        exact .inr (ih later)
      · simpa only [compressRewrites,if_neg live] using ih later

private theorem latest_compressRewrites (admitted : (Fin k → Bool) → Prop) (rules : List (RowRewrite k))
    (valid : RewritesValid admitted rules) (v w : Fin k → Bool) (goodV : admitted v) (goodW : admitted w) :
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
structure Quotient (p : Program k) (admitted : (Fin k → Bool) → Prop) where
  private rules : List (RowRewrite k)
  private ordered : rules.map RowRewrite.entry = p.tree.table
  private valid : RewritesValid admitted rules
  private table : LastTable k
  private cache_exact : table = compressRewrites rules

def Quotient.prepareReading (p : Program k) {admitted : (Fin k → Bool) → Prop} (b : RowBoundary k)
    (correct : b.Exact admitted) : Quotient p admitted :=
  let constants : List (Row k) := [(false,[]),(true,[])]
  let rules := compileRewrites b constants p.tree.table
  have checked := compileRewrites_exact correct constants p.tree.table
  ⟨rules,checked.1,checked.2,compressRewrites rules,rfl⟩

def Quotient.prepare (p : Program k) (s : Summary k) (closed : s.Closed) : Quotient p s.Accepts :=
  Quotient.prepareReading p (RowBoundary.ofSummary s) ((RowBoundary.ofSummary_exact s).exact closed)

def Quotient.entryCount {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) : Nat := q.table.length

theorem Quotient.entryCount_le {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) :
    q.entryCount ≤ p.entryCount := by
  have count := congrArg List.length q.ordered
  rw [List.length_map] at count
  simpa [Quotient.entryCount,Program.entryCount,q.cache_exact,← count] using compressRewrites_size q.rules

/-- A proved restriction of admissible inputs reuses both cached structures. -/
def Quotient.restrict {p : Program k} {admitted narrower : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    (subset : ∀ v, narrower v → admitted v) : Quotient p narrower :=
  ⟨q.rules,q.ordered,fun row mem v fits => q.valid row mem v (subset v fits),q.table,q.cache_exact⟩

@[simp] theorem Quotient.restrict_count {p : Program k} {admitted narrower : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    (subset : ∀ v, narrower v → admitted v) : (q.restrict subset).entryCount = q.entryCount := rfl

private theorem checkRewrites_exact (s : Summary k) (closed : s.Closed) (rules : List (RowRewrite k)) :
    (rules.all (fun rule => rowsEquivalent s rule.original rule.representative)) = true ↔ RewritesValid s.Accepts rules := by
  simp only [RewritesValid,List.all_eq_true,rowsEquivalent_exact s closed]

/-- The cached choices of representatives still agree on every input of the replacement boundary. -/
def Quotient.CompatibleOn {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    (next : (Fin k → Bool) → Prop) : Prop := RewritesValid next q.rules

def Quotient.Compatible {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    (t : Summary k) : Prop := q.CompatibleOn t.Accepts

theorem Quotient.compatible_self {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) : q.CompatibleOn admitted := q.valid

theorem Quotient.compatible_of_subset {p : Program k} {admitted narrower : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    (subset : ∀ v, narrower v → admitted v) : q.CompatibleOn narrower :=
  fun row listed v fits => q.valid row listed v (subset v fits)

private theorem checkReader_exact {admitted : (Fin k → Bool) → Prop} {b : RowBoundary k}
    (correct : b.Exact admitted) (rules : List (RowRewrite k)) :
    (rules.all (fun rule => b.equivalent rule.original rule.representative)) = true ↔
      RewritesValid admitted rules := by
  simp only [RewritesValid,List.all_eq_true]
  exact ⟨fun yes rule used => (correct _ _).mp (yes rule used),
    fun yes rule used => (correct _ _).mpr (yes rule used)⟩

/-- Check each cached row rewrite under a replacement boundary, without replaying the program. -/
def Quotient.retargetWith {p : Program k} {admitted next : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    (b : RowBoundary k) (correct : b.Exact next) : Option (Quotient p next) :=
  if ok : q.rules.all (fun rule => b.equivalent rule.original rule.representative) then
    some ⟨q.rules,q.ordered,(checkReader_exact correct _).mp ok,q.table,q.cache_exact⟩
  else none

/-- Check each cached row rewrite under a replacement boundary, without replaying the program. -/
def Quotient.retarget {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (t : Summary k) (closed : t.Closed) :
    Option (Quotient p t.Accepts) :=
  q.retargetWith (.ofSummary t) ((RowBoundary.ofSummary_exact t).exact closed)

theorem Quotient.retarget_isSome {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (t : Summary k) (closed : t.Closed) :
    (q.retarget t closed).isSome = true ↔ q.Compatible t := by
  unfold Quotient.Compatible Quotient.CompatibleOn Quotient.retarget Quotient.retargetWith
  rw [← checkReader_exact ((RowBoundary.ofSummary_exact t).exact closed)]
  split <;> simp_all

theorem Quotient.retarget_count {p : Program k} {admitted : (Fin k → Bool) → Prop} {t : Summary k} (q : Quotient p admitted) (closed : t.Closed)
    (next : Quotient p t.Accepts) (found : q.retarget t closed = some next) : next.entryCount = q.entryCount := by
  unfold Quotient.retarget Quotient.retargetWith at found
  split at found
  · obtain rfl := Option.some.inj found
    rfl
  · contradiction

private def samePort (s t : Summary k) (i : Fin k) : Bool :=
  (s.positive.get i == t.positive.get i) && (s.negative.get i == t.negative.get i) &&
    (List.finRange k).all (fun j => s.reaches i j == t.reaches i j)

private theorem samePort_exact (s t : Summary k) (i : Fin k) : samePort s t i = true ↔
    (s.positive.get i = t.positive.get i ∧ s.negative.get i = t.negative.get i) ∧
      ∀ j, s.reaches i j = t.reaches i j := by
  simp [samePort,List.all_eq_true,mem_finRange,Bool.and_eq_true_iff]

/-- A checked mask of ports whose pins or outgoing closure row may have changed. -/
structure BoundaryChanges (s t : Summary k) where
  changed : Vector Bool k
  private unchanged : ∀ i, changed.get i = false → samePort s t i = true

def BoundaryChanges.detect (s t : Summary k) : BoundaryChanges s t :=
  ⟨Vector.ofFn (fun i => !samePort s t i),fun i unchanged => by
    simpa [Vector.get] using unchanged⟩

/-- Use a mask supplied by an update with a proof for its unmarked rows. -/
def BoundaryChanges.ofVerified {s t : Summary k} (changed : Vector Bool k)
    (verified : ∀ i, changed.get i = false →
      (s.positive.get i = t.positive.get i ∧ s.negative.get i = t.negative.get i) ∧
        ∀ j, s.reaches i j = t.reaches i j) : BoundaryChanges s t :=
  ⟨changed,fun i same => (samePort_exact s t i).mpr (verified i same)⟩

theorem BoundaryChanges.unmarked {s t : Summary k} (changes : BoundaryChanges s t) (i : Fin k)
    (clean : changes.changed.get i = false) :
    (s.positive.get i = t.positive.get i ∧ s.negative.get i = t.negative.get i) ∧
      ∀ j, s.reaches i j = t.reaches i j :=
  (samePort_exact s t i).mp (changes.unchanged i clean)

theorem BoundaryChanges.detect_unmarked (s t : Summary k) (i : Fin k) :
    (detect s t).changed.get i = false ↔
      (s.positive.get i = t.positive.get i ∧ s.negative.get i = t.negative.get i) ∧
        ∀ j, s.reaches i j = t.reaches i j := by
  simp [detect,Vector.get,samePort_exact]

def BoundaryChanges.reverse {s t : Summary k} (changes : BoundaryChanges s t) : BoundaryChanges t s :=
  ofVerified changes.changed fun i clean => by
    obtain ⟨⟨pos,neg⟩,paths⟩ := (samePort_exact s t i).mp (changes.unchanged i clean)
    exact ⟨⟨pos.symm,neg.symm⟩,fun j => (paths j).symm⟩

/-- Union two certified masks along an edit history. A port marked by either stage stays marked. -/
def BoundaryChanges.compose {s t u : Summary k} (first : BoundaryChanges s t) (second : BoundaryChanges t u) :
    BoundaryChanges s u :=
  ofVerified (Vector.ofFn fun i => first.changed.get i || second.changed.get i) fun i clean => by
    have ⟨left,right⟩ : first.changed.get i = false ∧ second.changed.get i = false := by
      simpa [Vector.get,Bool.or_eq_false_iff] using clean
    obtain ⟨⟨posL,negL⟩,pathsL⟩ := (samePort_exact s t i).mp (first.unchanged i left)
    obtain ⟨⟨posR,negR⟩,pathsR⟩ := (samePort_exact t u i).mp (second.unchanged i right)
    exact ⟨⟨posL.trans posR,negL.trans negR⟩,fun j => (pathsL j).trans (pathsR j)⟩

private theorem sameAny {f g : α → Bool} {xs : List α} (eq : ∀ x ∈ xs, f x = g x) :
    xs.any f = xs.any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x,listed,on⟩ => ⟨x,listed,(eq x listed) ▸ on⟩,
    fun ⟨x,listed,on⟩ => ⟨x,listed,(eq x listed).symm ▸ on⟩⟩

/-- A false probe certifies that the fixed values and outgoing paths of that port stayed the same. -/
def PortProbe.Sound (old new : RowBoundary k) (changed : Fin k → Bool) : Prop :=
  ∀ i, changed i = false → (old.positive i = new.positive i ∧ old.negative i = new.negative i) ∧
    ∀ j, old.reaches i j = new.reaches i j

private theorem RowBoundary.implies_congr_on {old new : RowBoundary k}
    (same : old.consistent = new.consistent) (left right : Row k)
    (positive : ∀ j ∈ right.2, old.positive j = new.positive j)
    (negative : ∀ i ∈ left.2, old.negative i = new.negative i)
    (paths : ∀ i ∈ left.2, ∀ j ∈ right.2, old.reaches i j = new.reaches i j) :
    old.implies left right = new.implies left right := by
  have pins : right.2.any old.positive = right.2.any new.positive := sameAny positive
  have available : left.2.any (fun i => !old.negative i && !(right.2.any (old.reaches i))) =
      left.2.any (fun i => !new.negative i && !(right.2.any (new.reaches i))) := by
    apply sameAny
    intro i listed
    rw [negative i listed,sameAny (paths i listed)]
  simp only [RowBoundary.implies,readRow,same,pins,available]

private theorem RowBoundary.implies_unchanged {old new : RowBoundary k} {changed : Fin k → Bool}
    (sound : PortProbe.Sound old new changed) (same : old.consistent = new.consistent) (left right : Row k)
    (inputs : ∀ i ∈ left.2, changed i = false) (outputs : ∀ i ∈ right.2, changed i = false) :
    old.implies left right = new.implies left right :=
  RowBoundary.implies_congr_on same left right (fun i listed => (sound i (outputs i listed)).1.1)
    (fun i listed => (sound i (inputs i listed)).1.2) (fun i listed j _ => (sound i (inputs i listed)).2 j)

private def RowRewrite.affected (changed : Fin k → Bool) (sameConsistency : Bool) (rule : RowRewrite k) : Bool :=
  !sameConsistency || rule.original.2.any changed || rule.representative.2.any changed

private theorem RowRewrite.recheck_eq {old new : RowBoundary k} {changed : Fin k → Bool}
    (sound : PortProbe.Sound old new changed) (rule : RowRewrite k)
    (unaffected : rule.affected changed (old.consistent == new.consistent) ≠ true) :
    old.equivalent rule.original rule.representative = new.equivalent rule.original rule.representative := by
  have clear := Bool.eq_false_iff.mpr unaffected
  simp only [RowRewrite.affected,Bool.or_eq_false_iff,Bool.not_eq_false',beq_iff_eq,List.any_eq_false] at clear
  have left (i : Fin k) (used : i ∈ rule.original.2) : changed i = false :=
    Bool.eq_false_iff.mpr (clear.1.2 i used)
  have right (i : Fin k) (used : i ∈ rule.representative.2) : changed i = false :=
    Bool.eq_false_iff.mpr (clear.2 i used)
  simp only [RowBoundary.equivalent,RowBoundary.implies_unchanged sound clear.1.1 _ _ left right,
    RowBoundary.implies_unchanged sound clear.1.1 _ _ right left]

private theorem checkAffected_exact {admitted next : (Fin k → Bool) → Prop} {old new : RowBoundary k}
    (oldExact : old.Exact admitted) (newExact : new.Exact next)
    {changed : Fin k → Bool} (sound : PortProbe.Sound old new changed)
    (rules : List (RowRewrite k)) (valid : RewritesValid admitted rules) :
    ((rules.filter (RowRewrite.affected changed (old.consistent == new.consistent))).all
      (fun rule => new.equivalent rule.original rule.representative)) = true ↔ RewritesValid next rules := by
  rw [checkReader_exact newExact]
  constructor
  · intro checked rule used v fits
    by_cases affected : rule.affected changed (old.consistent == new.consistent) = true
    · exact checked rule (List.mem_filter.mpr ⟨used,affected⟩) v fits
    · have prior := (oldExact _ _).mpr (valid rule used)
      rw [rule.recheck_eq sound affected] at prior
      exact (newExact _ _).mp prior v fits
  · intro checked rule used
    exact checked rule (List.mem_filter.mp used).1

/-- Revalidate only the selected row rewrites, without allocating a full vector of change bits. -/
def Quotient.retargetReading {p : Program k} {admitted next : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    (old new : RowBoundary k) (oldExact : old.Exact admitted) (newExact : new.Exact next)
    (changed : Fin k → Bool) (sound : PortProbe.Sound old new changed) : Option (Quotient p next) × Nat :=
  let pending := q.rules.filter (RowRewrite.affected changed (old.consistent == new.consistent))
  let result := if ok : pending.all (fun rule => new.equivalent rule.original rule.representative) then
    some ⟨q.rules,q.ordered,(checkAffected_exact oldExact newExact sound q.rules q.valid).mp ok,q.table,q.cache_exact⟩
  else none
  (result,pending.length)

theorem Quotient.retargetReading_exact {p : Program k} {admitted next : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    (old new : RowBoundary k) (oldExact : old.Exact admitted) (newExact : new.Exact next)
    (changed : Fin k → Bool) (sound : PortProbe.Sound old new changed) :
    (q.retargetReading old new oldExact newExact changed sound).1 = q.retargetWith new newExact := by
  have equiv := (checkAffected_exact oldExact newExact sound q.rules q.valid).trans
    (checkReader_exact newExact q.rules).symm
  unfold Quotient.retargetReading Quotient.retargetWith
  dsimp only
  split <;> rename_i checked
  · rw [dif_pos (equiv.mp checked)]
  · rw [dif_neg (fun all => checked (equiv.mpr all))]

theorem Quotient.retargetReading_isSome {p : Program k} {admitted next : (Fin k → Bool) → Prop}
    (q : Quotient p admitted) (old new : RowBoundary k) (oldExact : old.Exact admitted) (newExact : new.Exact next)
    (changed : Fin k → Bool) (sound : PortProbe.Sound old new changed) :
    (q.retargetReading old new oldExact newExact changed sound).1.isSome = true ↔ q.CompatibleOn next := by
  rw [q.retargetReading_exact old new oldExact newExact changed sound]
  unfold Quotient.retargetWith Quotient.CompatibleOn
  rw [← checkReader_exact newExact]
  split <;> simp_all

theorem Quotient.retargetReading_checks_le {p : Program k} {admitted next : (Fin k → Bool) → Prop}
    (q : Quotient p admitted) (old new : RowBoundary k) (oldExact : old.Exact admitted) (newExact : new.Exact next)
    (changed : Fin k → Bool) (sound : PortProbe.Sound old new changed) :
    (q.retargetReading old new oldExact newExact changed sound).2 ≤ p.entryCount := by
  have size := congrArg List.length q.ordered
  simp only [List.length_map] at size
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq size)

/-- Revalidate only the selected row rewrites. The second result counts the selected checks. -/
def Quotient.retargetAffected {p : Program k} {s t : Summary k} (q : Quotient p s.Accepts) (old : s.Closed) (new : t.Closed)
    (changes : BoundaryChanges s t) : Option (Quotient p t.Accepts) × Nat :=
  q.retargetReading (.ofSummary s) (.ofSummary t) ((RowBoundary.ofSummary_exact s).exact old)
    ((RowBoundary.ofSummary_exact t).exact new) changes.changed.get changes.unmarked

theorem Quotient.retargetAffected_exact {p : Program k} {s t : Summary k} (q : Quotient p s.Accepts) (old : s.Closed)
    (new : t.Closed) (changes : BoundaryChanges s t) :
    (q.retargetAffected old new changes).1 = q.retarget t new :=
  q.retargetReading_exact (.ofSummary s) (.ofSummary t) ((RowBoundary.ofSummary_exact s).exact old)
    ((RowBoundary.ofSummary_exact t).exact new) changes.changed.get changes.unmarked

theorem Quotient.retargetAffected_isSome {p : Program k} {s t : Summary k} (q : Quotient p s.Accepts) (old : s.Closed)
    (new : t.Closed) (changes : BoundaryChanges s t) :
    (q.retargetAffected old new changes).1.isSome = true ↔ q.Compatible t := by
  rw [q.retargetAffected_exact old new changes,q.retarget_isSome t new]

theorem Quotient.retargetAffected_checks_le {p : Program k} {s t : Summary k} (q : Quotient p s.Accepts)
    (old : s.Closed) (new : t.Closed) (changes : BoundaryChanges s t) :
    (q.retargetAffected old new changes).2 ≤ p.entryCount :=
  q.retargetReading_checks_le (.ofSummary s) (.ofSummary t) ((RowBoundary.ofSummary_exact s).exact old)
    ((RowBoundary.ofSummary_exact t).exact new) changes.changed.get changes.unmarked

private def RowRewrite.ports (rule : RowRewrite k) : List (Fin k) :=
  rule.original.2 ++ rule.representative.2

private def crossReads (left right : Row k) : List (Fin k × Fin k) :=
  left.2.flatMap (fun i => right.2.map fun j => (i,j))

private theorem crossReads_mem (left right : Row k) {i j : Fin k} (src : i ∈ left.2) (dst : j ∈ right.2) :
    (i,j) ∈ crossReads left right :=
  List.mem_flatMap.mpr ⟨i,src,List.mem_map_of_mem dst⟩

private def RowRewrite.paths (rule : RowRewrite k) : List (Fin k × Fin k) :=
  crossReads rule.original rule.representative ++ crossReads rule.representative rule.original

private theorem RowRewrite.equivalent_congr_on (rule : RowRewrite k) {old new : RowBoundary k}
    (same : old.consistent = new.consistent)
    (pins : ∀ i ∈ rule.ports, old.positive i = new.positive i ∧ old.negative i = new.negative i)
    (paths : ∀ e ∈ rule.paths, old.reaches e.1 e.2 = new.reaches e.1 e.2) :
    old.equivalent rule.original rule.representative = new.equivalent rule.original rule.representative := by
  have left i (used : i ∈ rule.original.2) := pins i (List.mem_append.mpr (.inl used))
  have right i (used : i ∈ rule.representative.2) := pins i (List.mem_append.mpr (.inr used))
  have forward := RowBoundary.implies_congr_on same rule.original rule.representative
    (fun i used => (right i used).1) (fun i used => (left i used).2) (fun i hi j hj =>
      paths (i,j) (List.mem_append.mpr (.inl (crossReads_mem _ _ hi hj))))
  have backward := RowBoundary.implies_congr_on same rule.representative rule.original
    (fun i used => (left i used).1) (fun i used => (right i used).2) (fun i hi j hj =>
      paths (i,j) (List.mem_append.mpr (.inr (crossReads_mem _ _ hi hj))))
  simp only [RowBoundary.equivalent,forward,backward]

@[nospecialize] private def distinctKeys [Ord α] (keys : List α) : List α :=
  (Std.TreeMap.ofList (keys.map fun key => (key,())) compare).keys

private theorem distinctKeys_nodup [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] (keys : List α) :
    (distinctKeys keys).Nodup := by
  simpa only [distinctKeys,List.Nodup,Std.compare_eq_iff_eq] using
    (Std.TreeMap.distinct_keys (t := Std.TreeMap.ofList (keys.map fun key => (key,())) compare))

private theorem mem_distinctKeys [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [BEq α] [LawfulBEq α]
    {keys : List α} {key : α} : key ∈ distinctKeys keys ↔ key ∈ keys := by
  simp [distinctKeys,List.map_map,Function.comp_def]

@[nospecialize] private def sampleKeys [Ord α] (keys : List α) (read : α → β) : Std.TreeMap α β :=
  Std.TreeMap.ofList (keys.map fun key => (key,read key)) compare

private theorem sampleKeys_exact [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] {keys : List α}
    (unique : keys.Nodup) (read : α → β) {key : α} (used : key ∈ keys) :
    (sampleKeys keys read)[key]? = some (read key) := by
  unfold sampleKeys
  apply Std.TreeMap.getElem?_ofList_of_mem (by simp : compare key key = .eq)
  · simpa only [List.pairwise_map,Std.compare_eq_iff_eq] using unique
  · exact List.mem_map_of_mem used

/-- Hold the finite set of primitive reads needed by the cached substitutions. -/
structure Quotient.Projection {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) where
  private ports : List (Fin k)
  private paths : List (Fin k × Fin k)
  private sources : List (Fin k)
  private portsUnique : ports.Nodup
  private pathsUnique : paths.Nodup
  private sourcesUnique : sources.Nodup
  private sourcePresent : ∀ e ∈ paths, e.1 ∈ sources
  private portPresent : ∀ rule ∈ q.rules, ∀ i ∈ rule.ports, i ∈ ports
  private pathPresent : ∀ rule ∈ q.rules, ∀ e ∈ rule.paths, e ∈ paths

def Quotient.projection {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) : q.Projection :=
  let ports := q.rules.flatMap RowRewrite.ports
  let paths := q.rules.flatMap RowRewrite.paths
  let pairs := distinctKeys paths
  let sources := pairs.map Prod.fst
  ⟨distinctKeys ports,pairs,distinctKeys sources,distinctKeys_nodup ports,distinctKeys_nodup paths,
    distinctKeys_nodup sources,fun _ used => mem_distinctKeys.mpr (List.mem_map_of_mem used),
    fun rule listed _ used => mem_distinctKeys.mpr (List.mem_flatMap.mpr ⟨rule,listed,used⟩),
    fun rule listed _ used => mem_distinctKeys.mpr (List.mem_flatMap.mpr ⟨rule,listed,used⟩)⟩

def Quotient.Projection.portCount {p : Program k} {admitted : (Fin k → Bool) → Prop} {q : Quotient p admitted}
    (plan : q.Projection) : Nat := plan.ports.length

def Quotient.Projection.pathCount {p : Program k} {admitted : (Fin k → Bool) → Prop} {q : Quotient p admitted}
    (plan : q.Projection) : Nat := plan.paths.length

def Quotient.Projection.sourceCount {p : Program k} {admitted : (Fin k → Bool) → Prop} {q : Quotient p admitted}
    (plan : q.Projection) : Nat := plan.sources.length

/-- A sampled revision can be retained across transfers made with the same projection. -/
structure Quotient.Projection.Sample {p : Program k} {admitted : (Fin k → Bool) → Prop} {q : Quotient p admitted}
    (plan : q.Projection) (source : RowBoundary k) where
  private values : RowBoundary k
  private consistent : values.consistent = source.consistent
  private pinsExact : ∀ i ∈ plan.ports, values.positive i = source.positive i ∧ values.negative i = source.negative i
  private pathsExact : ∀ e ∈ plan.paths, values.reaches e.1 e.2 = source.reaches e.1 e.2

private def Quotient.Projection.sampleUsing {p : Program k} {admitted : (Fin k → Bool) → Prop}
    {q : Quotient p admitted} (plan : q.Projection) (source : RowBoundary k) (path : Fin k → Fin k → Bool)
    (correct : ∀ e ∈ plan.paths, path e.1 e.2 = source.reaches e.1 e.2) : plan.Sample source :=
  let pins := sampleKeys plan.ports (fun i => (source.positive i,source.negative i))
  let paths := sampleKeys plan.paths (fun (i,j) => path i j)
  let pin := fun i => (pins[i]?).getD (false,false)
  let read := fun i j => (paths[(i,j)]?).getD false
  ⟨⟨source.consistent,fun i => (pin i).1,fun i => (pin i).2,read⟩,rfl,
    fun i used => by
      have exact := sampleKeys_exact plan.portsUnique (fun i => (source.positive i,source.negative i)) used
      simp only [pin,pins,exact,Option.getD_some,and_self],
    fun e used => by
      obtain ⟨i,j⟩ := e
      have exact := sampleKeys_exact plan.pathsUnique (fun (i,j) => path i j) used
      simpa only [read,paths,exact,Option.getD_some] using correct (i,j) used⟩

def Quotient.Projection.sample {p : Program k} {admitted : (Fin k → Bool) → Prop} {q : Quotient p admitted}
    (plan : q.Projection) (source : RowBoundary k) : plan.Sample source :=
  plan.sampleUsing source source.reaches (fun _ _ => rfl)

/-- Prepare each distinct source once and reuse the resulting row for all its targets. -/
def Quotient.Projection.sampleRows {p : Program k} {admitted : (Fin k → Bool) → Prop} {q : Quotient p admitted}
    (plan : q.Projection) (source : RowBoundary k) (prepare : Fin k → α) (read : α → Fin k → Bool)
    (correct : ∀ i j, read (prepare i) j = source.reaches i j) : plan.Sample source :=
  let rows := sampleKeys plan.sources prepare
  let path := fun i j => ((rows[i]?).map (fun row => read row j)).getD false
  plan.sampleUsing source path fun e used => by
    obtain ⟨i,j⟩ := e
    have found := sampleKeys_exact plan.sourcesUnique prepare (plan.sourcePresent (i,j) used)
    simp only [path,rows,found,Option.map_some',Option.getD_some]
    exact correct i j

private theorem Quotient.Projection.Sample.equivalent_eq
    {p : Program k} {admitted : (Fin k → Bool) → Prop} {q : Quotient p admitted} {plan : q.Projection}
    {source : RowBoundary k} (sample : plan.Sample source) (rule : RowRewrite k) (listed : rule ∈ q.rules) :
    sample.values.equivalent rule.original rule.representative = source.equivalent rule.original rule.representative :=
  rule.equivalent_congr_on sample.consistent (fun i used => sample.pinsExact i (plan.portPresent rule listed i used))
    (fun e used => sample.pathsExact e (plan.pathPresent rule listed e used))

private def RowRewrite.projectedAffected (rule : RowRewrite k) (old new : RowBoundary k) : Bool :=
  let pin i := !(old.positive i == new.positive i) || !(old.negative i == new.negative i)
  let path i j := !(old.reaches i j == new.reaches i j)
  let left := rule.original.2
  let right := rule.representative.2
  !(old.consistent == new.consistent) || (left.any pin || right.any pin) ||
    (left.any (fun i => right.any (path i)) || right.any (fun i => left.any (path i)))

private theorem RowRewrite.projectedAffected_formula (rule : RowRewrite k) (old new : RowBoundary k) :
    rule.projectedAffected old new =
      (!(old.consistent == new.consistent) ||
        rule.ports.any (fun i => !(old.positive i == new.positive i) || !(old.negative i == new.negative i)) ||
        rule.paths.any (fun e => !(old.reaches e.1 e.2 == new.reaches e.1 e.2))) := by
  simp only [projectedAffected,ports,paths,crossReads,List.any_append,List.any_flatMap,List.any_map,Function.comp_def]

private theorem RowRewrite.projectedUnchanged (rule : RowRewrite k) (old new : RowBoundary k)
    (clear : rule.projectedAffected old new = false) :
    old.equivalent rule.original rule.representative = new.equivalent rule.original rule.representative := by
  simp only [RowRewrite.projectedAffected_formula,Bool.or_eq_false_iff,Bool.not_eq_false',beq_iff_eq,
    List.any_eq_false] at clear
  apply rule.equivalent_congr_on clear.1.1
  · intro i used
    have bits := Bool.eq_false_iff.mpr (clear.1.2 i used)
    simpa only [Bool.or_eq_false_iff,Bool.not_eq_false',beq_iff_eq] using bits
  · intro e used
    have bit := Bool.eq_false_iff.mpr (clear.2 e used)
    simpa only [Bool.not_eq_false',beq_iff_eq] using bit

private theorem Quotient.Projection.checked_exact
    {p : Program k} {admitted next : (Fin k → Bool) → Prop} {q : Quotient p admitted} {plan : q.Projection}
    {old new : RowBoundary k} (before : plan.Sample old) (after : plan.Sample new)
    (oldExact : old.Exact admitted) (newExact : new.Exact next) :
    ((q.rules.filter (fun rule => rule.projectedAffected before.values after.values)).all
      (fun rule => after.values.equivalent rule.original rule.representative)) = true ↔ q.CompatibleOn next := by
  rw [List.all_eq_true]
  constructor
  · intro checked rule listed v legal
    have accepted : after.values.equivalent rule.original rule.representative = true := by
      by_cases hit : rule.projectedAffected before.values after.values = true
      · exact checked rule (List.mem_filter.mpr ⟨listed,hit⟩)
      · rw [← rule.projectedUnchanged _ _ (Bool.eq_false_iff.mpr hit),before.equivalent_eq rule listed]
        exact (oldExact _ _).mpr (q.valid rule listed)
    rw [after.equivalent_eq rule listed] at accepted
    exact (newExact _ _).mp accepted v legal
  · intro valid rule used
    have listed := (List.mem_filter.mp used).1
    rw [after.equivalent_eq rule listed]
    exact (newExact _ _).mpr (valid rule listed)

/-- Recheck exactly the substitutions selected by the sampled finite dependency set. -/
def Quotient.Projection.Sample.retarget
    {p : Program k} {admitted next : (Fin k → Bool) → Prop} {q : Quotient p admitted} {plan : q.Projection}
    {old new : RowBoundary k} (before : plan.Sample old) (after : plan.Sample new)
    (oldExact : old.Exact admitted) (newExact : new.Exact next) : Option (Quotient p next) × Nat :=
  let pending := q.rules.filter (fun rule => rule.projectedAffected before.values after.values)
  let result := if ok : pending.all (fun rule => after.values.equivalent rule.original rule.representative) then
    some ⟨q.rules,q.ordered,(checked_exact before after oldExact newExact).mp ok,q.table,q.cache_exact⟩
  else none
  (result,pending.length)

theorem Quotient.Projection.Sample.retarget_exact
    {p : Program k} {admitted next : (Fin k → Bool) → Prop} {q : Quotient p admitted} {plan : q.Projection}
    {old new : RowBoundary k} (before : plan.Sample old) (after : plan.Sample new)
    (oldExact : old.Exact admitted) (newExact : new.Exact next) :
    (before.retarget after oldExact newExact).1 = q.retargetWith new newExact := by
  have equiv := (checked_exact before after oldExact newExact).trans (checkReader_exact newExact q.rules).symm
  unfold Quotient.Projection.Sample.retarget Quotient.retargetWith
  dsimp only
  split <;> rename_i checked
  · rw [dif_pos (equiv.mp checked)]
  · rw [dif_neg (fun all => checked (equiv.mpr all))]

theorem Quotient.Projection.Sample.retarget_isSome
    {p : Program k} {admitted next : (Fin k → Bool) → Prop} {q : Quotient p admitted} {plan : q.Projection}
    {old new : RowBoundary k} (before : plan.Sample old) (after : plan.Sample new)
    (oldExact : old.Exact admitted) (newExact : new.Exact next) :
    (before.retarget after oldExact newExact).1.isSome = true ↔ q.CompatibleOn next := by
  unfold Quotient.Projection.Sample.retarget
  dsimp only
  have exact := checked_exact before after oldExact newExact
  split <;> simp_all

/-- A finite projection never selects a substitution that a sound row mask could skip. -/
theorem Quotient.Projection.Sample.retarget_checks_le
    {p : Program k} {admitted next : (Fin k → Bool) → Prop} {q : Quotient p admitted} {plan : q.Projection}
    {old new : RowBoundary k} (before : plan.Sample old) (after : plan.Sample new)
    (oldExact : old.Exact admitted) (newExact : new.Exact next)
    (changed : Fin k → Bool) (sound : PortProbe.Sound old new changed) :
    (before.retarget after oldExact newExact).2 ≤ (q.retargetReading old new oldExact newExact changed sound).2 := by
  let projected (rule : RowRewrite k) := rule.projectedAffected before.values after.values
  let masked := RowRewrite.affected changed (old.consistent == new.consistent)
  have included (rule : RowRewrite k) (listed : rule ∈ q.rules) (hit : projected rule = true) : masked rule = true := by
    cases clear : masked rule
    · exfalso
      suffices clean : projected rule = false from Bool.noConfusion (hit.symm.trans clean)
      simp only [projected,RowRewrite.projectedAffected_formula,Bool.or_eq_false_iff,Bool.not_eq_false',beq_iff_eq,
        List.any_eq_false]
      have consistency : old.consistent = new.consistent := by
        simp only [masked,RowRewrite.affected,Bool.or_eq_false_iff,Bool.not_eq_false',beq_iff_eq] at clear
        exact clear.1.1
      have masks (i : Fin k) (used : i ∈ rule.ports) : changed i = false := by
        simp only [masked,RowRewrite.affected,Bool.or_eq_false_iff,List.any_eq_false] at clear
        rcases List.mem_append.mp used with used | used
        · exact Bool.eq_false_iff.mpr (clear.1.2 i used)
        · exact Bool.eq_false_iff.mpr (clear.2 i used)
      refine ⟨⟨before.consistent.trans (consistency.trans after.consistent.symm),?_⟩,?_⟩
      · intro i used
        have a := before.pinsExact i (plan.portPresent rule listed i used)
        have b := after.pinsExact i (plan.portPresent rule listed i used)
        have eq := (sound i (masks i used)).1
        simp [a.1,b.1,eq.1,a.2,b.2,eq.2]
      · intro e used
        have src : e.1 ∈ rule.ports := by
          rcases List.mem_append.mp used with lr | rl
          · obtain ⟨i,hi,edge⟩ := List.mem_flatMap.mp lr
            obtain ⟨j,_,eq⟩ := List.mem_map.mp edge
            exact List.mem_append.mpr (.inl ((congrArg Prod.fst eq) ▸ hi))
          · obtain ⟨i,hi,edge⟩ := List.mem_flatMap.mp rl
            obtain ⟨j,_,eq⟩ := List.mem_map.mp edge
            exact List.mem_append.mpr (.inr ((congrArg Prod.fst eq) ▸ hi))
        have h := plan.pathPresent rule listed e used
        simp [before.pathsExact e h,after.pathsExact e h,(sound e.1 (masks e.1 src)).2 e.2]
    · rfl
  change (q.rules.filter projected).length ≤ (q.rules.filter masked).length
  have same : (q.rules.filter masked).filter projected = q.rules.filter projected := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro rule listed
    cases hit : projected rule
    · simp [hit]
    · simp [hit,included rule listed hit]
  rw [← same]
  exact List.length_filter_le _ _

/-- A failed reuse check identifies the cached substitution and a legal input that distinguishes it. -/
structure Quotient.Refutation {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (t : Summary k) where
  original : Row k
  representative : Row k
  witness : RowRefutation t original representative
  private used : ∃ rule ∈ q.rules, rule.original = original ∧ rule.representative = representative

def Quotient.refute {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (t : Summary k) (closed : t.Closed) :
    Option (q.Refutation t) :=
  match found : q.rules.find? (fun rule => !rowsEquivalent t rule.original rule.representative) with
  | none => none
  | some rule => (rowRefutation t closed rule.original rule.representative).map fun witness =>
    ⟨rule.original,rule.representative,witness,⟨rule,List.mem_of_find?_eq_some found,rfl,rfl⟩⟩

theorem Quotient.refute_isSome {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (t : Summary k) (closed : t.Closed) :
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

private theorem Quotient.latest_exact {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (v w : Fin k → Bool)
    (left : admitted v) (right : admitted w) : latest v w q.table = p.tree.last v w := by
  rw [q.cache_exact,latest_compressRewrites admitted q.rules q.valid v w left right,q.ordered,Tree.last]

private def Quotient.search {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    (v w : Fin k → Bool) (lo hi : Nat) : Option Nat × Nat :=
  p.searchFrom v w (fun () => latest v w q.table) lo hi

/-- The compressed cache decides the root test. A hit descends through the existing tree. -/
def Quotient.firstDifference {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    {v w : Fin k → Bool} (_ : admitted v) (_ : admitted w) (lo hi : Nat) : Option Nat :=
  (q.search v w lo hi).1

def Quotient.differenceVisits {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    {v w : Fin k → Bool} (_ : admitted v) (_ : admitted w) (lo hi : Nat) : Nat :=
  (q.search v w lo hi).2

theorem Quotient.firstDifference_exact {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    {v w : Fin k → Bool} (left : admitted v) (right : admitted w) (lo hi : Nat) :
    q.firstDifference left right lo hi = p.firstDifference v w lo hi := by
  unfold Quotient.firstDifference Quotient.search Program.firstDifference Program.search
  rw [q.latest_exact v w left right]

theorem Quotient.differenceVisits_exact {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    {v w : Fin k → Bool} (left : admitted v) (right : admitted w) (lo hi : Nat) :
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

private theorem inactive_read (row : Row k) (v : Fin k → Bool) (inactive : varies row ≠ true) :
    readRow v row = row.1 := by
  obtain ⟨base,slots⟩ := row
  cases base <;> cases slots <;> simp_all [readRow,varies]

private def Quotient.samples {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (v : Fin k → Bool) :
    Vector Bool q.entryCount :=
  ⟨(q.table.map fun row => readRow v row.1).toArray,by simp [Quotient.entryCount]⟩

private theorem Quotient.samples_at {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (v : Fin k → Bool)
    (i : Fin q.entryCount) : (q.samples v).get i = readRow v (q.table.get i).1 := by
  simp [Quotient.samples,Vector.get,List.get_eq_getElem]

private def Quotient.codeRow {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (row : Row k) :
    Option (Row q.entryCount) :=
  if varies row then
    match q.rules.find? (fun r => decide (r.original = row)) with
    | none => none
    | some rule =>
      if varies rule.representative then
        (q.table.findFinIdx? (fun row => decide (row.1 = rule.representative))).map
          (fun slot => (false,[slot]))
      else some (rule.representative.1,[])
  else some (row.1,[])

private theorem Quotient.codeRow_exact {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (row : Row k)
    (code : Row q.entryCount) (found : q.codeRow row = some code) :
    (∀ next, q.CompatibleOn next → ∀ v, next v → readRow (q.samples v).get code = readRow v row) ∧
    (varies code = true → ∃ slot : Fin q.entryCount, code = (false,[slot])) := by
  unfold Quotient.codeRow at found
  split at found
  · cases matched : q.rules.find? (fun r => decide (r.original = row)) with
    | none => simp [matched] at found
    | some rule =>
      rw [matched] at found
      change (if varies rule.representative then
        (q.table.findFinIdx? (fun row => decide (row.1 = rule.representative))).map (fun slot => (false,[slot]))
        else some (rule.representative.1,[])) = some code at found
      have member := List.mem_of_find?_eq_some matched
      have hit := List.find?_some (p := fun r : RowRewrite k => decide (r.original = row)) matched
      have eq : rule.original = row := of_decide_eq_true hit
      split at found
      · cases chosen : q.table.findFinIdx? (fun row => decide (row.1 = rule.representative)) with
        | none => simp [chosen] at found
        | some slot =>
          simp only [chosen,Option.map_some',Option.some.injEq] at found
          subst code
          have hit := (List.findFinIdx?_eq_some_iff.mp chosen).1
          have rep : (q.table.get slot).1 = rule.representative := by simpa [List.get_eq_getElem] using hit
          refine ⟨?_,fun _ => ⟨slot,rfl⟩⟩
          intro t compatible v legal
          rw [show readRow (q.samples v).get (false,[slot]) = (q.samples v).get slot by simp [readRow],q.samples_at,rep,← eq]
          exact (compatible rule member v legal).symm
      · rename_i constant
        obtain rfl := Option.some.inj found
        refine ⟨?_,fun h => by simp [varies] at h⟩
        intro t compatible v legal
        rw [show readRow (q.samples v).get (rule.representative.1,[]) = rule.representative.1 by simp [readRow],
          ← inactive_read rule.representative v constant,← eq]
        exact (compatible rule member v legal).symm
  · rename_i constant
    obtain rfl := Option.some.inj found
    refine ⟨fun _ _ v _ => ?_,fun h => by simp [varies] at h⟩
    rw [inactive_read row v constant]
    simp [readRow]

private theorem Quotient.codeRow_isSome {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (row : Row k) :
    (q.codeRow row).isSome = true ↔ varies row = false ∨ row ∈ p.cachedRows := by
  by_cases dynamic : varies row = true
  · have member : row ∈ p.cachedRows ↔ ∃ rule ∈ q.rules, rule.original = row := by
      unfold Program.cachedRows
      rw [← q.ordered,List.map_map,List.mem_map]
      rfl
    rw [Quotient.codeRow,if_pos dynamic,member]
    cases matched : q.rules.find? (fun rule => decide (rule.original = row)) with
    | none =>
      have absent := List.find?_eq_none.mp matched
      simp only [Option.isSome_none,Bool.false_eq_true,dynamic,Bool.true_eq_false,false_or]
      exact ⟨False.elim,fun ⟨rule,used,same⟩ => absent rule used (by simp [same])⟩
    | some rule =>
      have used := List.mem_of_find?_eq_some matched
      have hit := List.find?_some (p := fun r : RowRewrite k => decide (r.original = row)) matched
      have same : rule.original = row := of_decide_eq_true hit
      have appears : varies row = false ∨ (∃ r ∈ q.rules, r.original = row) := .inr ⟨rule,used,same⟩
      refine ⟨fun _ => appears,fun _ => ?_⟩
      change (if varies rule.representative then
        (q.table.findFinIdx? (fun row => decide (row.1 = rule.representative))).map
          (fun slot => ((false,[slot]) : Row q.entryCount)) else some (rule.representative.1,[])).isSome = true
      split
      · rename_i active
        have rep : rule.representative ∈ q.table.map Prod.fst := by
          rw [q.cache_exact]
          exact compressRewrites_contains q.rules rule used active
        obtain ⟨entry,listed,chosen⟩ := List.mem_map.mp rep
        cases foundClass : q.table.findFinIdx? (fun e => decide (e.1 = rule.representative)) with
        | none => exact ((List.findFinIdx?_eq_none_iff.mp foundClass) entry listed (by simp [chosen])).elim
        | some slot => simp [foundClass]
      · rfl
  · simp [Quotient.codeRow,Bool.eq_false_iff.mpr dynamic]

/-- Ordered syntax using shared class names. The same compiled syntax is valid under any
    boundary that preserves its dictionary of row rewrites. -/
structure Quotient.Indexed {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) where
  source : Program k
  private body : Program q.entryCount
  private width_eq : body.width = source.width
  private height_eq : body.height = source.height
  private same : ∀ next, q.CompatibleOn next → ∀ v, next v → ∀ i, i < source.width →
    body.read (q.samples v).get i = source.read v i
  private singleton : ∀ i, i < body.width → varies (body.tree.rowAt i) = true →
    ∃ slot : Fin q.entryCount, body.tree.rowAt i = (false,[slot])

private def Quotient.indexRow {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (row : Row k) : Option q.Indexed :=
  match found : q.codeRow row with
  | none => none
  | some code =>
    let exact := q.codeRow_exact row code found
    some ⟨Program.row row,Program.row code,rfl,rfl,fun t fits v admitted _ _ => exact.1 t fits v admitted,
      fun _ _ live => exact.2 live⟩

private theorem Quotient.indexRow_isSome {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (row : Row k) :
    (q.indexRow row).isSome = true ↔ varies row = false ∨ row ∈ p.cachedRows := by
  rw [← q.codeRow_isSome]
  unfold Quotient.indexRow
  split <;> simp_all

def Quotient.Indexed.join {p : Program k} {admitted : (Fin k → Bool) → Prop} {q : Quotient p admitted} (left right : q.Indexed) : q.Indexed := by
  refine ⟨left.source.join right.source,left.body.join right.body,by simp [left.width_eq,right.width_eq],
    by simp [left.height_eq,right.height_eq],?_,?_⟩
  · intro t compatible v legal i bound
    have width := left.width_eq
    change i < left.source.width+right.source.width at bound
    change readRow _ ((left.body.tree.join right.body.tree).rowAt i) =
      readRow v ((left.source.tree.join right.source.tree).rowAt i)
    simp only [Tree.join]
    by_cases near : i < left.source.width
    · rw [Tree.at_left _ _ _ _ (by change i < left.body.width; omega),Tree.at_left _ _ _ _ near]
      exact left.same t compatible v legal i near
    · have skips : left.source.width ≤ i := by omega
      rw [Tree.at_right _ _ _ _ (by change left.body.width ≤ i; omega),Tree.at_right _ _ _ _ skips]
      have offset : i-left.body.tree.width = i-left.source.tree.width := congrArg (i-·) width
      rw [offset]
      exact right.same t compatible v legal (i-left.source.width) (by omega)
  · intro i bound live
    change i < left.body.width+right.body.width at bound
    change varies ((left.body.tree.join right.body.tree).rowAt i) = true at live
    change ∃ slot : Fin q.entryCount, (left.body.tree.join right.body.tree).rowAt i = (false,[slot])
    simp only [Tree.join] at live ⊢
    by_cases near : i < left.body.width
    · rw [Tree.at_left _ _ _ _ near] at live ⊢
      exact left.singleton i near live
    · have skips : left.body.width ≤ i := by omega
      rw [Tree.at_right _ _ _ _ skips] at live ⊢
      exact right.singleton (i-left.body.width) (by omega) live

private def Quotient.Indexed.fold {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) :
    NamedBalancedFold.Tree (Row k) → Option q.Indexed
  | .leaf row => q.indexRow row
  | .fork l r => do
      let left ← fold q l
      let right ← fold q r
      return left.join right

/-- Compile an explicit ordered segment once. Repeating a compiled segment only links its roots. -/
def Quotient.indexRows {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (rows : List (Row k)) : Option q.Indexed :=
  (NamedBalancedFold.balanced rows).bind (Quotient.Indexed.fold q)

private theorem Quotient.Indexed.fold_exact {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted)
    (tree : NamedBalancedFold.Tree (Row k)) :
    ((fold q tree).isSome = true ↔ ∀ row ∈ tree.flat, varies row = false ∨ row ∈ p.cachedRows) ∧
      ∀ recovered, fold q tree = some recovered → recovered.source.flatten = tree.flat := by
  induction tree with
  | leaf row =>
    refine ⟨by simp [fold,NamedBalancedFold.Tree.flat,q.indexRow_isSome],?_⟩
    intro recovered success
    change q.indexRow row = some recovered at success
    unfold Quotient.indexRow at success
    split at success
    · contradiction
    · obtain rfl := Option.some.inj success
      rfl
  | fork l r il ir =>
    simp only [fold,NamedBalancedFold.Tree.flat]
    constructor
    · simp only [List.mem_append, or_imp,forall_and]
      rw [← il.1,← ir.1]
      cases hl : fold q l <;> cases hr : fold q r <;> simp [hl,hr]
    · intro recovered success
      cases hl : fold q l with
      | none => simp [hl] at success
      | some left =>
        cases hr : fold q r with
        | none => simp [hl,hr] at success
        | some right =>
          simp [hl,hr] at success
          subst recovered
          change left.source.flatten++right.source.flatten = l.flat++r.flat
          rw [il.2 _ hl,ir.2 _ hr]

theorem Quotient.indexRows_flatten {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (rows : List (Row k))
    (term : q.Indexed) (found : q.indexRows rows = some term) : term.source.flatten = rows := by
  have order := NamedBalancedFold.balanced_flat rows
  cases shaped : NamedBalancedFold.balanced rows with
  | none => simp [Quotient.indexRows,shaped] at found
  | some tree =>
    have exactOrder : tree.flat = rows := by simpa [shaped] using order
    rw [← exactOrder]
    apply (Quotient.Indexed.fold_exact q tree).2
    simpa [Quotient.indexRows,shaped] using found

theorem Quotient.indexRows_isSome {p : Program k} {admitted : (Fin k → Bool) → Prop} (q : Quotient p admitted) (rows : List (Row k)) :
    (q.indexRows rows).isSome = true ↔ rows ≠ [] ∧ ∀ row ∈ rows, varies row = false ∨ row ∈ p.cachedRows := by
  have order := NamedBalancedFold.balanced_flat rows
  cases shaped : NamedBalancedFold.balanced rows with
  | none =>
    have empty : rows = [] := by simpa [shaped] using order.symm
    rw [Quotient.indexRows,shaped,empty]
    simp
  | some tree =>
    have flat : tree.flat = rows := by simpa [shaped] using order
    have nonempty : rows ≠ [] := by
      rw [← flat]
      have nonemptyTree (node : NamedBalancedFold.Tree (Row k)) : node.flat ≠ [] := by
        induction node with
        | leaf => simp [NamedBalancedFold.Tree.flat]
        | fork l r hl hr => simp [NamedBalancedFold.Tree.flat,hl]
      exact nonemptyTree tree
    simpa [Quotient.indexRows,shaped,nonempty,flat] using (Quotient.Indexed.fold_exact q tree).1

def Quotient.Indexed.repeatPow2 {p : Program k} {admitted : (Fin k → Bool) → Prop} {q : Quotient p admitted} (term : q.Indexed) :
    Nat → q.Indexed
  | 0 => term
  | n+1 => let half := repeatPow2 term n; half.join half

theorem Quotient.Indexed.repeatPow2_source {p : Program k} {admitted : (Fin k → Bool) → Prop} {q : Quotient p admitted} (term : q.Indexed)
    (n : Nat) : (term.repeatPow2 n).source = term.source.repeatPow2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((term.repeatPow2 n).source.join (term.repeatPow2 n).source) =
      (term.source.repeatPow2 n).join (term.source.repeatPow2 n)
    rw [ih]

def Quotient.Indexed.entryCount {p : Program k} {admitted : (Fin k → Bool) → Prop} {q : Quotient p admitted} (term : q.Indexed) : Nat :=
  term.body.entryCount

theorem Quotient.Indexed.entryCount_le {p : Program k} {admitted : (Fin k → Bool) → Prop} {q : Quotient p admitted} (term : q.Indexed) :
    term.entryCount ≤ q.entryCount := by
  have subset (row : Row q.entryCount) (present : row ∈ term.body.cachedRows) :
      row ∈ List.ofFn (fun slot : Fin q.entryCount => (false,[slot])) := by
    obtain ⟨i,entry⟩ := (mem_table_rows _ _).mp present
    obtain ⟨pos,bound,atRow⟩ := (term.body.tree.last_entries term.body.good).1 _ _ entry
    have live := term.body.tree.cached_varies term.body.good present
    obtain ⟨slot,same⟩ := term.singleton (i-1) (by change i-1 < term.body.tree.width; omega) (by rwa [atRow])
    exact List.mem_ofFn.mpr ⟨slot,same.symm.trans atRow⟩
  simpa only [Program.cachedRows_length,List.length_ofFn,Quotient.Indexed.entryCount] using
    nodup_length_of_subset _ _ term.body.cachedRows_nodup subset

def Quotient.Indexed.firstDifference {p : Program k} {admitted next : (Fin k → Bool) → Prop} {q : Quotient p admitted} (term : q.Indexed)
    (_ : q.CompatibleOn next) {v w : Fin k → Bool} (_ : next v) (_ : next w) (lo hi : Nat) : Option Nat :=
  let left := q.samples v
  let right := q.samples w
  term.body.firstDifference left.get right.get lo hi

def Quotient.Indexed.differenceVisits {p : Program k} {admitted next : (Fin k → Bool) → Prop} {q : Quotient p admitted} (term : q.Indexed)
    (_ : q.CompatibleOn next) {v w : Fin k → Bool} (_ : next v) (_ : next w) (lo hi : Nat) : Nat :=
  let left := q.samples v
  let right := q.samples w
  term.body.differenceVisits left.get right.get lo hi

theorem Quotient.Indexed.differenceVisits_le {p : Program k} {admitted next : (Fin k → Bool) → Prop} {q : Quotient p admitted} (term : q.Indexed)
    (compatible : q.CompatibleOn next) {v w : Fin k → Bool} (left : next v) (right : next w) (lo hi : Nat) :
    term.differenceVisits compatible left right lo hi ≤ term.source.height := by
  rw [← term.height_eq]
  exact (term.body.difference_exact (q.samples v).get (q.samples w).get lo hi).2

theorem Quotient.Indexed.firstDifference_exact {p : Program k} {admitted next : (Fin k → Bool) → Prop} {q : Quotient p admitted} (term : q.Indexed)
    (compatible : q.CompatibleOn next) {v w : Fin k → Bool} (left : next v) (right : next w) (lo hi : Nat) :
    term.firstDifference compatible left right lo hi = term.source.firstDifference v w lo hi := by
  have compiled := (term.body.difference_exact (q.samples v).get (q.samples w).get lo hi).1
  rw [term.width_eq] at compiled
  exact (compiled.congr (term.same next compatible v left) (term.same next compatible w right)).unique
    (term.source.difference_exact v w lo hi).1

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
