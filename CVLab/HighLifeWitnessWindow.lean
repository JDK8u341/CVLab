import CVLab.HighLifeMinimalWitnessKey
import CVLab.BooleanCostPath

namespace CVLab.HighLifeRowBlocks.Clause.WitnessWindow

open FiniteCapacityFlow.BinaryCut.CostPath (FirstDifference)

abbrev Row (k : Nat) := Bool × List (Fin k)

def readRow (v : Fin k → Bool) (row : Row k) : Bool :=
  row.1 || row.2.any v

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

private def Program.search (p : Program k) (v w : Fin k → Bool) (lo hi : Nat) : Option Nat × Nat :=
  if hi ≤ lo || p.tree.last v w ≤ lo then (none,1)
  else
    let (i,visits) := p.tree.seek v w lo
    (if i < hi then some i else none,visits)

def Program.firstDifference (p : Program k) (v w : Fin k → Bool) (lo hi : Nat) : Option Nat :=
  (p.search v w lo hi).1

def Program.differenceVisits (p : Program k) (v w : Fin k → Bool) (lo hi : Nat) : Nat :=
  (p.search v w lo hi).2

theorem Program.difference_exact (p : Program k) (v w : Fin k → Bool) (lo hi : Nat) :
    FirstDifference (p.read v) (p.read w) p.width lo hi (p.firstDifference v w lo hi) ∧
      p.differenceVisits v w lo hi ≤ p.height := by
  unfold Program.firstDifference Program.differenceVisits Program.search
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
