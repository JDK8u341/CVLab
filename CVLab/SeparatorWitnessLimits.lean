import CVLab.SeparatorWitnessTable
import CVLab.SeparatorAttachmentWidth

namespace CVLab.SeparatorTree

/-- One candidate bit per outer address, plus one per unpinned shared
    address. At a leaf the extra list is the clause's entire support.
    Ordered lists keep the same duplicate conventions as the compiler. -/
def witnessWidth : SeparatorTree Point → List Point → Nat
  | .leaf c,b => (regionUnion b c.sites).length
  | .join l r,b =>
    max (regionUnion b (restrict l.scope r.scope)).length
      (max (l.witnessWidth (childBoundary b l.scope r.scope))
        (r.witnessWidth (childBoundary b r.scope l.scope)))

private theorem union_le (b extra : List Point) :
    (regionUnion b extra).length ≤ b.length+extra.length := by
  rw [regionUnion,List.length_append]
  exact Nat.add_le_add_left (List.length_filter_le ..) _

/-- All extra entries at a join appear in the left child's boundary.
    This length comparison also holds with repeated coordinates. -/
private theorem union_child_le (b l r : List Point) :
    (regionUnion b (restrict l r)).length ≤ b.length + (childBoundary b l r).length := by
  simp only [childBoundary,regionUnion,List.length_append]
  apply Nat.add_le_add_left
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply Nat.le_of_eq
  apply congrArg List.length
  apply List.filter_congr
  intro p hp
  have mem := ((mem_restrict ..).mp hp).1
  apply Bool.eq_iff_iff.mpr
  simp [mem]

/-- Uniform bound even if leaf or boundary lists contain repeated addresses. -/
theorem witnessWidth_le (tree : SeparatorTree Point) (b : List Point) :
    tree.witnessWidth b ≤ 2*tree.width b := by
  induction tree generalizing b with
  | leaf c =>
    have := union_le b c.sites
    rw [witnessWidth,width]
    omega
  | join l r lo hi =>
    let a := childBoundary b l.scope r.scope
    let d := childBoundary b r.scope l.scope
    have here := union_child_le b l.scope r.scope
    have port := l.boundary_le_width a
    have left := lo a
    have right := hi d
    change (regionUnion b (restrict l.scope r.scope)).length ≤ b.length + a.length at here
    change max _ (max (l.witnessWidth a) (r.witnessWidth d)) ≤
      2 * max b.length (max (l.width a) (r.width d))
    omega

private theorem child_distinct {α : Type} [DecidableEq α] {b l : List α} (r : List α)
    (outer : b.Nodup) (inner : l.Nodup) : (childBoundary b l r).Nodup :=
  regionUnion_distinct _ _ (outer.filter _) (inner.filter _)

/-- The two child boundaries cover the entire local search and count
    the shared part twice. The outer boundary covers what is left. -/
theorem witness_join_size (b l r : List Point)
    (inside : ∀ p ∈ b, p ∈ l ∨ p ∈ r)
    (outer : b.Nodup) (left : l.Nodup) (right : r.Nodup) :
    2*(regionUnion b (restrict l r)).length ≤
      b.length + (childBoundary b l r).length + (childBoundary b r l).length := by
  let a := childBoundary b l r
  let d := childBoundary b r l
  let shared := restrict l r
  let work := regionUnion b shared
  have unique : shared.Nodup := left.filter _
  have overlap (p : Point) : p ∈ shared ↔ p ∈ a ∧ p ∈ d := by
    simp only [shared,a,d,mem_restrict,mem_childBoundary]
    exact ⟨fun ⟨x,y⟩ => ⟨⟨x,.inr y⟩,y,.inr x⟩,fun h => ⟨h.1.1,h.2.1⟩⟩
  have count := regionUnion_length a d shared (child_distinct l outer right) unique overlap
  have fits : work.length ≤ (regionUnion a d).length := by
    apply nodup_length_of_subset _ _ (regionUnion_distinct _ _ outer unique)
    intro p mem
    apply (mem_regionUnion ..).mpr
    rcases (mem_regionUnion ..).mp mem with exposed|common
    · rcases inside p exposed with onLeft|onRight
      · exact .inl (mem_childBoundary.mpr ⟨onLeft,.inl exposed⟩)
      · exact .inr (mem_childBoundary.mpr ⟨onRight,.inl exposed⟩)
    · exact .inl ((overlap p).mp common).1
  have simple : work.length ≤ b.length + shared.length := union_le ..
  change 2*work.length ≤ b.length+a.length+d.length
  omega

/-- With distinct leaf scopes and root coordinates the local exponent
    is at most floor(3w/2) for the existing separator width w. -/
theorem witnessWidth_distinct (tree : SeparatorTree Point) (b : List Point)
    (inside : ∀ p ∈ b, p ∈ tree.scope) (distinct : tree.distinctScopes) (outer : b.Nodup) :
    tree.witnessWidth b ≤ 3*tree.width b/2 := by
  induction tree generalizing b with
  | leaf c =>
    have fits : (regionUnion b c.sites).length ≤ c.sites.length := by
      apply nodup_length_of_subset _ _ (regionUnion_distinct _ _ outer distinct)
      exact fun p h => ((mem_regionUnion ..).mp h).elim (inside p) id
    rw [witnessWidth,width]
    omega
  | join l r lo hi =>
    let a := childBoundary b l.scope r.scope
    let d := childBoundary b r.scope l.scope
    have lhs := l.scope_nodup distinct.1
    have rhs := r.scope_nodup distinct.2
    have here := witness_join_size b l.scope r.scope
      (fun p hp => (mem_join_scope ..).mp (inside p hp)) outer lhs rhs
    have left := lo a (childBoundary_subset _ _ _) distinct.1 (child_distinct _ outer lhs)
    have right := hi d (childBoundary_subset _ _ _) distinct.2 (child_distinct _ outer rhs)
    have portA := l.boundary_le_width a
    have portD := r.boundary_le_width d
    change 2*(regionUnion b (restrict l.scope r.scope)).length ≤ b.length+a.length+d.length at here
    change max _ (max (l.witnessWidth a) (r.witnessWidth d)) ≤
      3 * max b.length (max (l.width a) (r.width d))/2
    omega

private theorem product_eq (b extra : List Point) :
    2^b.length * 2^(extra.filter (fun p => !b.contains p)).length =
      (2:Nat)^(regionUnion b extra).length := by
  rw [regionUnion,List.length_append,Nat.pow_add]

theorem witnessBudget_leaf (c : LocalClause Point) (b : List Point) :
    (leaf c).witnessTableBudget b =
      ⟨2^b.length,2^(regionUnion b c.sites).length⟩ := by
  rw [← product_eq]
  rfl

theorem witnessBudget_join (l r : SeparatorTree Point) (b : List Point) :
    (join l r).witnessTableBudget b =
      let a := l.witnessTableBudget (childBoundary b l.scope r.scope)
      let d := r.witnessTableBudget (childBoundary b r.scope l.scope)
      ⟨2^b.length+a.rows+d.rows,
        2^(regionUnion b (restrict l.scope r.scope)).length+a.attempts+d.attempts⟩ := by
  rw [← product_eq]
  rfl

private theorem combine_le (a b c x y z w u v : Nat)
    (left : b ≤ x * 2^u) (right : c ≤ y * 2^v)
    (top : z ≤ w) (lo : u ≤ w) (hi : v ≤ w) (here : a = 2^z) :
    a+b+c ≤ (1+x+y)*2^w := by
  rw [here,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right (by decide) top)
    (Nat.le_trans left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lo))))
    (Nat.le_trans right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)))

theorem witnessTableBudget_le (tree : SeparatorTree Point) (b : List Point) :
    (tree.witnessTableBudget b).rows ≤ tree.nodeCount * 2^(tree.width b) ∧
    (tree.witnessTableBudget b).attempts ≤ tree.nodeCount * 2^(tree.witnessWidth b) := by
  induction tree generalizing b with
  | leaf c =>
    rw [witnessBudget_leaf,nodeCount,Nat.one_mul,Nat.one_mul,witnessWidth]
    exact ⟨Nat.pow_le_pow_right (by decide) (boundary_le_width _ _),Nat.le_refl _⟩
  | join l r lo hi =>
    let a := childBoundary b l.scope r.scope
    let d := childBoundary b r.scope l.scope
    have left := lo a
    have right := hi d
    simp only [witnessBudget_join,nodeCount,width,witnessWidth]
    constructor
    · exact combine_le _ _ _ _ _ b.length _ _ _ left.1 right.1 (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) rfl
    · exact combine_le _ _ _ _ _ _ _ _ _ left.2 right.2 (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) rfl

/-- These are the actual counters returned by the compiled table,
    including all descendants. Attempts may short-circuit at a witness. -/
theorem witnessTable_limits (tree : SeparatorTree Point) (b : List Point)
    (inside : ∀ p ∈ b, p ∈ tree.scope) :
    (tree.witnessTable b inside).work.rows ≤ tree.nodeCount * 2^(tree.width b) ∧
    (tree.witnessTable b inside).work.attempts ≤ tree.nodeCount * 2^(tree.witnessWidth b) := by
  obtain ⟨rows,attempts⟩ := tree.witnessTable_work b inside
  obtain ⟨slotBound,attemptBound⟩ := tree.witnessTableBudget_le b
  exact ⟨rows.symm ▸ slotBound,Nat.le_trans attempts attemptBound⟩

theorem witnessTable_width (tree : SeparatorTree Point) (b : List Point)
    (inside : ∀ p ∈ b, p ∈ tree.scope) :
    (tree.witnessTable b inside).work.attempts ≤ tree.nodeCount * 2^(2*tree.width b) :=
  Nat.le_trans (tree.witnessTable_limits b inside).2
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (tree.witnessWidth_le b)))

theorem witnessTable_distinct (tree : SeparatorTree Point) (b : List Point)
    (inside : ∀ p ∈ b, p ∈ tree.scope) (distinct : tree.distinctScopes) (outer : b.Nodup) :
    (tree.witnessTable b inside).work.attempts ≤ tree.nodeCount * 2^(3*tree.width b/2) :=
  Nat.le_trans (tree.witnessTable_limits b inside).2
    (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (tree.witnessWidth_distinct b inside distinct outer)))

/-- A numeric preflight. The budget traversal uses scopes, filters and
    integer arithmetic, without assignments, witnesses or table vectors.
    The attempts limit is conservative because scans may stop early. -/
def witnessFits (tree : SeparatorTree Point) (b : List Point) (maxRows maxAttempts : Nat) : Bool :=
  let budget := tree.witnessTableBudget b
  decide (budget.rows ≤ maxRows ∧ budget.attempts ≤ maxAttempts)

/-- An outer failure denotes a budget rejection. A successful table
    still uses its own option type for the absence of a witness. -/
@[nospecialize] def witnessTable? (tree : SeparatorTree Point) (b : List Point)
    (inside : ∀ p ∈ b, p ∈ tree.scope) (maxRows maxAttempts : Nat) :
    Option (WitnessTable tree b) :=
  if tree.witnessFits b maxRows maxAttempts then some (tree.witnessTable b inside) else none

theorem witnessTable?_exact (tree : SeparatorTree Point) (b : List Point)
    (inside : ∀ p ∈ b, p ∈ tree.scope) (maxRows maxAttempts : Nat) :
    (tree.witnessTable? b inside maxRows maxAttempts).isSome ↔
      (tree.witnessTableBudget b).rows ≤ maxRows ∧
      (tree.witnessTableBudget b).attempts ≤ maxAttempts := by
  unfold witnessTable? witnessFits
  dsimp only
  split <;> simp_all

theorem witnessTable?_sound {tree : SeparatorTree Point} {b : List Point}
    {inside : ∀ p ∈ b, p ∈ tree.scope} {maxRows maxAttempts : Nat} {table : WitnessTable tree b}
    (hit : tree.witnessTable? b inside maxRows maxAttempts = some table) :
    table = tree.witnessTable b inside ∧ table.work.rows ≤ maxRows ∧
      table.work.attempts ≤ maxAttempts := by
  have ok := (tree.witnessTable?_exact b inside maxRows maxAttempts).mp (by rw [hit]; rfl)
  rw [witnessTable?,if_pos (show tree.witnessFits b maxRows maxAttempts = true from
    decide_eq_true ok)] at hit
  obtain rfl := Option.some.inj hit
  obtain ⟨eq,le⟩ := tree.witnessTable_work b inside
  exact ⟨rfl,eq.symm ▸ ok.1,Nat.le_trans le ok.2⟩

theorem witnessTable?_sufficient (tree : SeparatorTree Point) (b : List Point)
    (inside : ∀ p ∈ b, p ∈ tree.scope)
    (rows : tree.nodeCount * 2^(tree.width b) ≤ maxRows)
    (attempts : tree.nodeCount * 2^(tree.witnessWidth b) ≤ maxAttempts) :
    (tree.witnessTable? b inside maxRows maxAttempts).isSome := by
  obtain ⟨a,d⟩ := tree.witnessTableBudget_le b
  exact (tree.witnessTable?_exact _ _ _ _).mpr ⟨Nat.le_trans a rows,Nat.le_trans d attempts⟩

private def rejectAll (sites : List Point) : SeparatorTree Point :=
  .leaf ⟨sites,fun _ => false,fun _ _ _ => rfl⟩

private def lane (h : Int) (k : Nat) : List Point :=
  (List.range k).map fun (j : Nat) => ((j:Int),h)

private theorem lane_nodup (h : Int) (k : Nat) : (lane h k).Nodup := by
  unfold lane List.Nodup
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp
  omega

private theorem lane_disjoint {a b : Int} (ne : a ≠ b) (k m : Nat) :
    ∀ p ∈ lane a k, p ∉ lane b m := by
  intro p hp hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨j,_,eq⟩ := List.mem_map.mp hq
  exact ne (congrArg Prod.snd eq).symm

private theorem distinct_append {xs ys : List Point} (a : xs.Nodup) (b : ys.Nodup)
    (sep : ∀ p ∈ xs, p ∉ ys) : (xs++ys).Nodup :=
  List.pairwise_append.mpr ⟨a,b,fun p hp _ hq eq => sep p hp (eq.symm ▸ hq)⟩

private theorem child_length (b l r : List Point) (outer : b.Nodup) (inner : l.Nodup) :
    (childBoundary b l r).length ≤ l.length :=
  nodup_length_of_subset _ _ (child_distinct _ outer inner) (childBoundary_subset _ _ _)

/-- Three disjoint lanes A, B, C. The parent exposes A and B, while
    the children use A with C and B with C respectively. -/
private theorem three_lanes (w : Nat) :
    ∃ l r b : List Point, (∀ p ∈ b, p ∈ (join (rejectAll l) (rejectAll r)).scope) ∧
      l.Nodup ∧ r.Nodup ∧ b.Nodup ∧ (join (rejectAll l) (rejectAll r)).width b = w ∧
      (regionUnion b (restrict l r)).length = 3*w/2 ∧ l.length = w ∧ r.length = 2*(w/2) := by
  let a := lane 0 (w-w/2)
  let d := lane 1 (w/2)
  let c := lane 2 (w/2)
  let l := a++c
  let r := d++c
  let b := a++d
  let tree := join (rejectAll l) (rejectAll r)
  have na : a.Nodup := lane_nodup ..
  have nd : d.Nodup := lane_nodup ..
  have nc : c.Nodup := lane_nodup ..
  have ac : ∀ p ∈ a, p ∉ c := lane_disjoint (by decide) _ _
  have dc : ∀ p ∈ d, p ∉ c := lane_disjoint (by decide) _ _
  have nl : l.Nodup := distinct_append na nc ac
  have nr : r.Nodup := distinct_append nd nc dc
  have nb : b.Nodup := distinct_append na nd (lane_disjoint (by decide) _ _)
  have all : (b++c).Nodup := distinct_append nb nc
    (fun p hp => (List.mem_append.mp hp).elim (ac p) (dc p))
  have inside : ∀ p ∈ b, p ∈ tree.scope := by
    intro p hp
    apply (mem_join_scope ..).mpr
    change p ∈ l ∨ p ∈ r
    exact (List.mem_append.mp hp).elim
      (fun h => .inl (List.mem_append.mpr (.inl h)))
      (fun h => .inr (List.mem_append.mpr (.inl h)))
  have size : tree.width b = w := by
    have h := child_length b l r nb nl
    have j := child_length b r l nb nr
    have lens : b.length = w ∧ l.length = w ∧ r.length ≤ w := by
      simp only [l,r,b,a,c,d,lane,List.length_append,List.length_map,List.length_range]
      omega
    change max b.length (max (max (childBoundary b l r).length l.length)
      (max (childBoundary b r l).length r.length)) = w
    omega
  refine ⟨l,r,b,inside,nl,nr,nb,size,?_,?_⟩
  case refine_2 =>
    simp only [l,r,a,d,c,lane,List.length_append,List.length_map,List.length_range]
    omega
  have lower : (b++c).length ≤ (regionUnion b (restrict l r)).length := by
    apply nodup_length_of_subset _ _ all
    intro p hp
    apply (mem_regionUnion ..).mpr
    rcases List.mem_append.mp hp with exposed|common
    · exact .inl exposed
    · exact .inr ((mem_restrict ..).mpr
        ⟨List.mem_append.mpr (.inr common),List.mem_append.mpr (.inr common)⟩)
  have len : (b++c).length = 3*w/2 := by
    simp only [b,a,c,d,lane,List.length_append,List.length_map,List.length_range]
    omega
  have upper := tree.witnessWidth_distinct b inside ⟨nl,nr⟩ nb
  rw [size] at upper
  exact Nat.le_antisymm (Nat.le_trans (Nat.le_max_left _ _) upper) (len ▸ lower)

private theorem scan_miss (choices : List Config) :
    scan (fun _ => none) choices = (none,choices.length) := by
  induction choices <;> simp [scan, *]

private theorem sum_misses (rows : List (Option Config × Nat)) (cost initial : Nat)
    (miss : ∀ row ∈ rows, row.2 = cost) :
    rows.foldl (fun sum row => sum+row.2) initial = initial+rows.length*cost := by
  induction rows generalizing initial with
  | nil => simp
  | cons row rest ih =>
    rw [List.foldl_cons,miss row List.mem_cons_self,ih _ (fun x h => miss x (List.mem_cons_of_mem _ h))]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def countRuns {n : Nat} (test : Fin n → Config → Option Config)
    (choices : List Config) : Nat :=
  (Vector.ofFn fun i => scan (test i) choices).toArray.foldl (fun sum entry => sum+entry.2) 0

private theorem countRuns_miss (b extra : List Point) (test : SiteBits b → Config → Option Config)
    (miss : ∀ i choice, test i choice = none) :
    countRuns test (assignments (extra.filter fun p => !b.contains p)) =
      2^(regionUnion b extra).length := by
  have same : test = fun _ _ => none := funext fun i => funext (miss i)
  rw [same,← product_eq]
  let choices := assignments (extra.filter fun p => !b.contains p)
  let rows := Vector.ofFn fun (_ : SiteBits b) => scan (fun _ => none) choices
  have all (row : Option Config × Nat) (mem : row ∈ rows.toArray.toList) :
      row.2 = choices.length := by
    obtain ⟨i,small,atI⟩ := List.mem_iff_getElem.mp mem
    rw [Array.getElem_toList,Vector.getElem_toArray,Vector.getElem_ofFn,scan_miss] at atI
    exact atI ▸ rfl
  unfold countRuns
  rw [← Array.foldl_toList]
  simpa [rows,choices,assignments_length] using sum_misses rows.toArray.toList choices.length 0 all

private theorem reject_leaf (l b : List Point) (inside : ∀ p ∈ b, p ∈ (rejectAll l).scope) :
    ((rejectAll l).witnessTable b inside).work.attempts = 2^(regionUnion b l).length :=
  countRuns_miss b l (fun _ _ => none) (fun _ _ => rfl)

/-- When no left witness exists every parent row scans its entire
    candidate list, regardless of the right subtree. -/
theorem witnessTable_join_miss (l r : SeparatorTree Point) (b : List Point)
    (inside : ∀ p ∈ b, p ∈ (join l r).scope) (miss : ∀ seed, l.accepts seed = false) :
    ((join l r).witnessTable b inside).work.attempts =
      2^(regionUnion b (restrict l.scope r.scope)).length +
        (l.witnessTable (childBoundary b l.scope r.scope) (childBoundary_subset _ _ _)).work.attempts +
        (r.witnessTable (childBoundary b r.scope l.scope) (childBoundary_subset _ _ _)).work.attempts := by
  let lo := l.witnessTable (childBoundary b l.scope r.scope) (childBoundary_subset _ _ _)
  let hi := r.witnessTable (childBoundary b r.scope l.scope) (childBoundary_subset _ _ _)
  let test := fun (i : SiteBits b) (choice : Config) =>
    let ports := pasteRegion b (decodeSites b i) choice
    (lo.read ports).bind fun a => (hi.read ports).map fun d => pasteRegion l.scope a d
  have absent (pin : Config) : lo.read pin = none := by
    cases hit : lo.read pin with
    | none => rfl
    | some seed =>
      have good := (lo.read_sound _ _ hit).1
      rw [miss] at good
      contradiction
  have localCost := countRuns_miss b (restrict l.scope r.scope) test
    (fun i choice => by simp [test,absent])
  rw [← localCost]
  rfl

private theorem child_union (b l r : List Point) (outer : b.Nodup) (inner : l.Nodup) :
    (regionUnion (childBoundary b l r) l).length = l.length := by
  apply Nat.le_antisymm
  · apply nodup_length_of_subset _ _ (regionUnion_distinct _ _ (child_distinct _ outer inner) inner)
    exact fun p h => ((mem_regionUnion ..).mp h).elim (childBoundary_subset _ _ _ p) id
  · apply nodup_length_of_subset _ _ inner
    exact fun p h => (mem_regionUnion ..).mpr (.inr h)

/-- Sharpness uses three nodes at every width, without repeated
    coordinates. All terms in the attempt budget are attained by the
    compiled table, including the join's full floor(3w/2) exponent. -/
theorem witnessTable_sharp (w : Nat) :
    ∃ (tree : SeparatorTree Point) (b : List Point) (inside : ∀ p ∈ b, p ∈ tree.scope),
      tree.distinctScopes ∧ b.Nodup ∧ tree.nodeCount = 3 ∧ tree.width b = w ∧
      tree.witnessWidth b = 3*w/2 ∧
      (tree.witnessTable b inside).work.attempts = (tree.witnessTableBudget b).attempts ∧
      (tree.witnessTable b inside).work.attempts = 2^(3*w/2)+2^w+2^(2*(w/2)) := by
  obtain ⟨l,r,b,inside,nl,nr,nb,size,top,lenL,lenR⟩ := three_lanes w
  let tree := join (rejectAll l) (rejectAll r)
  have exactWidth : tree.witnessWidth b = 3*w/2 := by
    apply Nat.le_antisymm
    · rw [← size]
      exact tree.witnessWidth_distinct b inside ⟨nl,nr⟩ nb
    · rw [← top]
      exact Nat.le_max_left _ _
  refine ⟨tree,b,inside,⟨nl,nr⟩,nb,rfl,size,exactWidth,?_⟩
  unfold tree
  rw [witnessTable_join_miss _ _ _ _ (fun _ => rfl),reject_leaf,reject_leaf]
  simp only [witnessBudget_join,rejectAll,witnessBudget_leaf,scope,child_union b l r nb nl,
    child_union b r l nb nr,top,lenL,lenR,and_self]

/-- The row bound fails as a bound on attempts at every width above one. -/
theorem witnessTable_exceeds_row_bound (w : Nat) (hw : 2 ≤ w) :
    ∃ (tree : SeparatorTree Point) (b : List Point) (inside : ∀ p ∈ b, p ∈ tree.scope),
      tree.distinctScopes ∧ b.Nodup ∧ tree.width b = w ∧
      tree.nodeCount * 2^(tree.width b) < (tree.witnessTable b inside).work.attempts := by
  obtain ⟨tree,b,inside,ns,nb,nodes,size,_,_,attempts⟩ := witnessTable_sharp w
  refine ⟨tree,b,inside,ns,nb,size,?_⟩
  rw [nodes,size,attempts]
  have lower : 2^(w+1) ≤ (2:Nat)^(3*w/2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at lower
  have pos : 0 < (2:Nat)^(2*(w/2)) := Nat.pow_pos (by decide)
  omega

end CVLab.SeparatorTree
