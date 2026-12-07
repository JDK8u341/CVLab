import CVLab.HighLifeBoundaryWindowCache
import CVLab.FiniteIntervalVisits

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

open CVLab.FiniteReachability CVLab.FiniteIntervalVisits

variable {k n m : Nat}
variable {base : ClosedView k} {classify : Fin k → Nat}

/-- The edge sequence is a specification for a block reader. The forest does not store this list. -/
def OccurrenceBlock.edgeList (block : OccurrenceBlock base n) : List (Edge k) :=
  List.ofFn block.ports.edge

@[simp] theorem OccurrenceBlock.edgeList_length (block : OccurrenceBlock base n) :
    block.edgeList.length = n := by simp [edgeList]

private theorem cast_edgeList {a b : Nat} (size : a = b) (block : OccurrenceBlock base a) :
    (cast (congrArg (OccurrenceBlock base) size) block).edgeList = block.edgeList := by
  cases size
  rfl

private theorem ofFn_concatenate {α : Type} (f : Fin n → α) (g : Fin m → α) (h : Fin (n+m) → α)
    (left : ∀ i, h (i.castAdd m) = f i) (right : ∀ j, h (j.natAdd n) = g j) :
    List.ofFn h = List.ofFn f ++ List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have total : i < n+m := by simpa using hi
    by_cases old : i < n
    · rw [List.getElem_append_left (by simpa using old)]
      simpa only [List.getElem_ofFn] using left ⟨i,old⟩
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt old)]
      let j : Fin m := ⟨i-n,by omega⟩
      have same : j.natAdd n = ⟨i,total⟩ := Fin.ext (by change n+(i-n) = i; omega)
      simpa only [same,List.getElem_ofFn,List.length_ofFn,j] using right j

theorem OccurrencePorts.append_edgeList (left : OccurrencePorts k n) (right : OccurrencePorts k m) :
    List.ofFn (left.append right).edge = List.ofFn left.edge ++ List.ofFn right.edge :=
  ofFn_concatenate _ _ _ (left.append_edge_left right) (left.append_edge_right right)

theorem OccurrenceBlock.Join.edgeList {left : OccurrenceBlock base n} {right : OccurrenceBlock base m}
    {memo : BridgeMemo base} (joined : left.Join right classify memo) :
    joined.block.edgeList = left.edgeList ++ right.edgeList := by
  simpa only [OccurrenceBlock.edgeList,joined.portOrder] using left.ports.append_edgeList right.ports

/-- A power-of-two interval retains its equal children and the certificate tying their order
to the compiled summary. -/
inductive RankedInterval (base : ClosedView k) : (rank : Nat) → OccurrenceBlock base (2^rank) → Type where
  | leaf (block : OccurrenceBlock base 1) : RankedInterval base 0 block
  | node {rank : Nat} {left right : OccurrenceBlock base (2^rank)}
      (before : RankedInterval base rank left) (after : RankedInterval base rank right)
      (merged : OccurrenceBlock base (2^(rank+1)))
      (ordered : merged.edgeList = left.edgeList ++ right.edgeList) : RankedInterval base (rank+1) merged

structure RankedBlock (base : ClosedView k) where
  rank : Nat
  summary : OccurrenceBlock base (2^rank)
  tree : RankedInterval base rank summary

namespace RankedBlock

private def singleton (edge : Edge k) (stays : base.PreservesClasses classify) : RankedBlock base :=
  let summary := ((ClassDirectory.empty base classify).push stays edge).occurrenceBlock
  ⟨0,summary,.leaf summary⟩

private theorem singleton_edges (edge : Edge k) (stays : base.PreservesClasses classify) :
    (singleton edge stays).summary.edgeList = [edge] := by
  apply List.ext_getElem
  · simp [singleton]
  · intro i inside _
    have zero : i = 0 := by simp [singleton] at inside; omega
    subst i
    simpa only [singleton,OccurrenceBlock.edgeList,List.getElem_ofFn,List.getElem_cons_zero] using
      (ClassDirectory.empty base classify).push_last stays edge

private theorem power_double (r : Nat) : 2^r+2^r = 2^(r+1) := by
  rw [Nat.pow_succ,Nat.mul_two]

private structure Merge (older newer : RankedBlock base) where
  block : RankedBlock base
  next : BridgeMemo base
  reads : Nat
  bridgeBits : Nat
  rank : block.rank = newer.rank+1
  ordered : block.summary.edgeList = older.summary.edgeList ++ newer.summary.edgeList

private def merge (older newer : RankedBlock base) (equal : older.rank = newer.rank)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) : Merge older newer :=
  match older,newer,equal with
  | ⟨r,left,before⟩,⟨.(r),right,after⟩,rfl =>
    let bridge := left.join right stays memo
    let summary := cast (congrArg (OccurrenceBlock base) (power_double r)) bridge.block
    have order : summary.edgeList = left.edgeList ++ right.edgeList :=
      (cast_edgeList (power_double r) bridge.block).trans bridge.edgeList
    ⟨⟨r+1,summary,.node before after summary order⟩,bridge.scan.next,bridge.scan.reads,bridge.linkBits,rfl,order⟩

end RankedBlock

/-- Newest root first. Increasing ranks encode the distinct set bits of the current width. -/
private def increasing (blocks : List (RankedBlock base)) : Prop :=
  blocks.Pairwise (fun a b => a.rank < b.rank)

private def follows (incoming : RankedBlock base) (older : List (RankedBlock base)) : Prop :=
  ∀ b ∈ older, incoming.rank ≤ b.rank

private def forestEdges : List (RankedBlock base) → List (Edge k)
  | [] => []
  | block :: older => forestEdges older ++ block.summary.edgeList

structure ForestWork where
  joins : Nat := 0
  baseReads : Nat := 0
  bridgeBits : Nat := 0

private def ForestWork.add (work : ForestWork) (reads bridgeBits : Nat) : ForestWork :=
  ⟨work.joins+1,work.baseReads+reads,work.bridgeBits+bridgeBits⟩

private structure Carry (older : List (RankedBlock base)) (incoming : RankedBlock base) where
  blocks : List (RankedBlock base)
  next : BridgeMemo base
  work : ForestWork
  sorted : increasing blocks
  order : forestEdges blocks = forestEdges older ++ incoming.summary.edgeList
  accounting : blocks.length+work.joins = older.length+1

private def carry (stays : base.PreservesClasses classify) :
    (older : List (RankedBlock base)) → (incoming : RankedBlock base) →
    increasing older → follows incoming older → BridgeMemo base → Carry older incoming
  | [], incoming, _, _, memo =>
    ⟨[incoming],memo,{},by simp [increasing],rfl,rfl⟩
  | head :: rest, incoming, sorted, followsBefore, memo =>
    if eq : head.rank = incoming.rank then
      let joined := head.merge incoming eq stays memo
      have prior := List.pairwise_cons.mp sorted
      let filled := carry stays rest joined.block prior.2 (fun b present => by
        rw [joined.rank,← eq]
        exact prior.1 b present) joined.next
      ⟨filled.blocks,filled.next,filled.work.add joined.reads joined.bridgeBits,filled.sorted,
        by rw [filled.order,joined.ordered,forestEdges,List.append_assoc],
        by have size := filled.accounting; simp only [ForestWork.add,List.length_cons]; omega⟩
    else
      ⟨incoming :: head :: rest,memo,{},by
        apply List.pairwise_cons.mpr
        refine ⟨?_,sorted⟩
        intro b present
        rcases List.mem_cons.mp present with rfl | other
        · exact Nat.lt_of_le_of_ne (followsBefore _ (List.mem_cons_self ..)) (Ne.symm eq)
        · exact Nat.lt_of_le_of_lt (followsBefore _ (List.mem_cons_self ..))
            ((List.pairwise_cons.mp sorted).1 b other),
        rfl,rfl⟩

/-- A persistent binary forest for an ordered append history. -/
structure OccurrenceForest (base : ClosedView k) (width : Nat) where
  private blocks : List (RankedBlock base)
  private sorted : increasing blocks
  private size_exact : (forestEdges blocks).length = width

def OccurrenceForest.empty (base : ClosedView k) : OccurrenceForest base 0 :=
  ⟨[],.nil,rfl⟩

def OccurrenceForest.ranks (forest : OccurrenceForest base n) : List Nat :=
  forest.blocks.map (·.rank)

def OccurrenceForest.rootCount (forest : OccurrenceForest base n) : Nat :=
  forest.blocks.length

/-- Specification for the original ordinal order. This list is used only in correctness proofs. -/
def OccurrenceForest.edges (forest : OccurrenceForest base n) : List (Edge k) :=
  forestEdges forest.blocks

theorem OccurrenceForest.edges_length (forest : OccurrenceForest base n) : forest.edges.length = n :=
  forest.size_exact

structure OccurrenceForest.Push (forest : OccurrenceForest base n) (edge : Edge k) where
  forestNext : OccurrenceForest base (n+1)
  next : BridgeMemo base
  work : ForestWork
  order : forestNext.edges = forest.edges ++ [edge]
  accounting : forestNext.rootCount+work.joins = forest.rootCount+1

/-- Add one singleton, merging only the consecutive equal-rank roots at the newest end. -/
def OccurrenceForest.push (forest : OccurrenceForest base n) (edge : Edge k)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) : forest.Push edge :=
  let singleton := RankedBlock.singleton edge stays
  let added := carry stays forest.blocks singleton forest.sorted (fun _ _ => Nat.zero_le _) memo
  have order : forestEdges added.blocks = forest.edges ++ [edge] :=
    added.order.trans (congrArg (forest.edges ++ ·) (RankedBlock.singleton_edges edge stays))
  ⟨⟨added.blocks,added.sorted,by rw [order,List.length_append,forest.edges_length]; rfl⟩,
    added.next,added.work,order,added.accounting⟩

private theorem forestWeight (blocks : List (RankedBlock base)) :
    (blocks.map (fun root => 2^root.rank)).sum = (forestEdges blocks).length := by
  induction blocks with
  | nil => rfl
  | cons newest older ih =>
    simp [forestEdges,ih,Nat.add_comm]

/-- The distinct ranks are a binary decomposition of the original width. -/
theorem OccurrenceForest.rankWeight (forest : OccurrenceForest base n) :
    (forest.ranks.map (2^·)).sum = n := by
  unfold ranks
  simp only [List.map_map,Function.comp_def]
  exact (forestWeight forest.blocks).trans forest.edges_length

private theorem rank_fits {blocks : List (RankedBlock base)} {root : RankedBlock base}
    (stored : root ∈ blocks) : 2^root.rank ≤ (forestEdges blocks).length := by
  induction blocks with
  | nil => simp at stored
  | cons head rest ih =>
    rw [forestEdges,List.length_append,OccurrenceBlock.edgeList_length]
    rcases List.mem_cons.mp stored with rfl | inRest
    · exact Nat.le_add_left _ _
    · exact Nat.le_trans (ih inRest) (Nat.le_add_right _ _)

/-- The number of retained roots is logarithmic in the inventory width. -/
theorem OccurrenceForest.rootCount_le (forest : OccurrenceForest base n) :
    forest.rootCount ≤ n.log2+1 := by
  have distinct : forest.ranks.Nodup := by
    unfold ranks List.Nodup
    rw [List.pairwise_map]
    exact forest.sorted.imp (fun less equal => (Nat.ne_of_lt less) equal)
  have contained (rank : Nat) (stored : rank ∈ forest.ranks) : rank ∈ List.range (n.log2+1) := by
    obtain ⟨root,present,rfl⟩ := List.mem_map.mp stored
    have fits := rank_fits present
    change 2^root.rank ≤ forest.edges.length at fits
    rw [forest.edges_length] at fits
    have positive : 0 < 2^root.rank := Nat.pow_pos Nat.zero_lt_two
    exact List.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le positive fits))).mpr fits))
  simpa [ranks,rootCount] using CVLab.nodup_length_of_subset forest.ranks (List.range (n.log2+1)) distinct contained

theorem OccurrenceForest.Push.joins_le {forest : OccurrenceForest base n} {edge : Edge k}
    (added : forest.Push edge) : added.work.joins ≤ forest.rootCount := by
  have positive : 0 < added.forestNext.rootCount := by
    cases h : added.forestNext.blocks with
    | nil =>
      have impossible := added.forestNext.edges_length
      simp [OccurrenceForest.edges,forestEdges,h] at impossible
    | cons b rest => simp [rootCount,h]
  have count := added.accounting
  omega

private structure RootCompilation (blocks : List (RankedBlock base)) where
  width : Nat
  block : OccurrenceBlock base width
  next : BridgeMemo base
  work : ForestWork
  order : block.edgeList = forestEdges blocks
  joins_exact : work.joins = blocks.length-1

/-- The newest-first representation is composed in the original order. A lone root
is returned directly, with no bridge compilation. -/
private def compileRoots (stays : base.PreservesClasses classify) :
    (blocks : List (RankedBlock base)) → BridgeMemo base → RootCompilation blocks
  | [], memo =>
    let block := (ClassDirectory.empty base classify).occurrenceBlock
    ⟨0,block,memo,{},by simp [OccurrenceBlock.edgeList,forestEdges],rfl⟩
  | [root], memo => ⟨2^root.rank,root.summary,memo,{},rfl,rfl⟩
  | newest :: prior :: rest, memo =>
    let earlier := compileRoots stays (prior :: rest) memo
    let joined := earlier.block.join newest.summary stays earlier.next
    ⟨earlier.width+2^newest.rank,joined.block,joined.scan.next,
      earlier.work.add joined.scan.reads joined.linkBits,
      by rw [joined.edgeList,earlier.order]; rfl,
      by simp [ForestWork.add,earlier.joins_exact]⟩

structure OccurrenceForest.Compilation (forest : OccurrenceForest base n) where
  block : OccurrenceBlock base n
  next : BridgeMemo base
  work : ForestWork
  order : block.edgeList = forest.edges
  joins_exact : work.joins = forest.rootCount-1

/-- Prepare the whole-history reader on demand by joining only the retained roots. -/
def OccurrenceForest.compileWhole (forest : OccurrenceForest base n)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) : forest.Compilation :=
  let built := compileRoots stays forest.blocks memo
  have equal : built.width = n := by
    rw [← built.block.edgeList_length,built.order]
    exact forest.edges_length
  ⟨cast (congrArg (OccurrenceBlock base) equal) built.block,built.next,built.work,
    (cast_edgeList equal built.block).trans built.order,built.joins_exact⟩

private theorem block_read_exact (block : OccurrenceBlock base n) (cold : Index k n)
    (sameBase : cold.base = base) (sameOrder : ∀ i, block.ports.edge i = cold.edges.get i) :
    block.closure.reaches = cold.link := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  constructor
  · apply block.least cold.link cold.link_refl cold.link_trans
    intro a b edge
    apply cold.link_step
    simpa only [sameBase,sameOrder] using edge
  · apply cold.link_least block.closure.reaches block.closure.refl block.closure.trans
    intro a b edge
    apply block.step
    simpa only [sameBase,sameOrder] using edge

/-- The composed reader agrees with any cold index for the same original occurrence order. -/
theorem OccurrenceForest.Compilation.read_exact {forest : OccurrenceForest base n}
    (compiled : forest.Compilation) (cold : Index k n) (sameBase : cold.base = base)
    (sameOrder : forest.edges = List.ofFn cold.edges.get) :
    compiled.block.closure.reaches = cold.link := by
  have edges := compiled.order.trans sameOrder
  have atOrdinal (i : Fin n) : compiled.block.ports.edge i = cold.edges.get i := by
    have equal := congrArg (fun l : List (Edge k) => l[i.val]?) edges
    simpa [OccurrenceBlock.edgeList,List.getElem?_ofFn,i.isLt] using equal
  exact block_read_exact compiled.block cold sameBase atOrdinal

@[inline] private def AlignedBlock.retag {original nextOriginal : List (Edge k)} {offset newOffset count : Nat}
    (found : AlignedBlock base original offset count) (same : original = nextOriginal)
    (sameOffset : offset = newOffset) : AlignedBlock base nextOriginal newOffset count := by
  cases same
  cases sameOffset
  exact found

@[inline] private def AlignedBlock.withLater {original : List (Edge k)} {offset count : Nat}
    (found : AlignedBlock base original offset count) (later : List (Edge k))
    (within : offset+count ≤ original.length) : AlignedBlock base (original ++ later) offset count :=
  ⟨found.block,fun i => by
    rw [List.getElem?_append_left (by have fits := i.isLt; omega)]
    exact found.order i⟩

@[inline] private def AlignedBlock.withEarlier {original : List (Edge k)} {offset count width : Nat}
    (found : AlignedBlock base original offset count) (earlier : List (Edge k))
    (size : earlier.length = width) : AlignedBlock base (earlier ++ original) (width+offset) count :=
  ⟨found.block,fun i => by
    rw [List.getElem?_append_right (by omega)]
    have same : width+offset+i.val-earlier.length = offset+i.val := by omega
    rw [same]
    exact found.order i⟩

private def AlignedBlock.atRoot (block : OccurrenceBlock base n) (count : Nat) (width : n = count) :
    AlignedBlock base block.edgeList 0 count := by
  cases width
  exact ⟨block,fun i => by simp [OccurrenceBlock.edgeList,List.getElem?_ofFn,i.isLt]⟩

/-- Locate a retained complete subinterval by its offset and width.
Descent chooses at most one child at each node. -/
def RankedInterval.findAligned :
    {rank : Nat} → {block : OccurrenceBlock base (2^rank)} →
    (tree : RankedInterval base rank block) → (offset count : Nat) →
    offset+count ≤ 2^rank → Option (AlignedBlock base block.edgeList offset count)
  | rank, block, tree, offset, count, within =>
    if full : offset = 0 ∧ count = 2^rank then
      some ((AlignedBlock.atRoot block count full.2.symm).retag rfl full.1.symm)
    else
      match tree with
      | .leaf _ => none
      | .node (rank := r) (left := left) (right := right) older newer _ ordered =>
        if fitsLeft : offset+count ≤ 2^r then
          (findAligned older offset count fitsLeft).map fun selected =>
            (selected.withLater right.edgeList (by simpa using fitsLeft)).retag ordered.symm rfl
        else if fitsRight : 2^r ≤ offset then
          have localFit : offset-2^r+count ≤ 2^r := by rw [← RankedBlock.power_double] at within; omega
          (findAligned newer (offset-2^r) count localFit).map fun selected =>
            (selected.withEarlier left.edgeList left.edgeList_length).retag ordered.symm (by omega)
        else none
termination_by structural _ _ tree => tree

private def findRoots :
    (blocks : List (RankedBlock base)) → (width : Nat) → (forestEdges blocks).length = width →
    (offset count : Nat) → offset+count ≤ width → Option (AlignedBlock base (forestEdges blocks) offset count)
  | [], _, _, _, _, _ => none
  | newest :: older, width, size, offset, count, within =>
    let newestWidth := 2^newest.rank
    let cut := width-newestWidth
    have olderWidth : (forestEdges older).length = cut := by
      simp only [forestEdges,List.length_append,OccurrenceBlock.edgeList_length] at size
      dsimp [cut,newestWidth]
      omega
    have sum : cut+newestWidth = width := by
      simp only [forestEdges,List.length_append,OccurrenceBlock.edgeList_length] at size
      rw [← olderWidth]
      exact size
    if fitsLeft : offset+count ≤ cut then
      (findRoots older cut olderWidth offset count fitsLeft).map fun selected =>
        selected.withLater newest.summary.edgeList (olderWidth.symm ▸ fitsLeft)
    else if fitsRight : cut ≤ offset then
      (newest.tree.findAligned (offset-cut) count (by omega)).map fun selected =>
        (selected.withEarlier (forestEdges older) olderWidth).retag rfl (by omega)
    else none

/-- Read an already compiled, aligned block without compiling a physical path or bridge.
A range crossing two retained subtrees requires a different query plan. -/
def OccurrenceForest.findAligned (forest : OccurrenceForest base n) (offset count : Nat)
    (within : offset+count ≤ n) : Option (AlignedBlock base forest.edges offset count) :=
  findRoots forest.blocks n forest.edges_length offset count within

/-- Costs of preparing a window from retained blocks. Bridge bits count new auxiliary entries. -/
structure ForestWindowWork where
  rootVisits : Nat := 0
  treeVisits : Nat := 0
  reusedBlocks : Nat := 0
  joins : Nat := 0
  baseReads : Nat := 0
  bridgeBits : Nat := 0
  joinCacheHits : Nat := 0

private def ForestWindowWork.combine (left right : ForestWindowWork) (reads bits : Nat) : ForestWindowWork :=
  ⟨left.rootVisits+right.rootVisits,left.treeVisits+right.treeVisits,
    left.reusedBlocks+right.reusedBlocks,left.joins+right.joins+1,
    left.baseReads+right.baseReads+reads,left.bridgeBits+right.bridgeBits+bits,
    left.joinCacheHits+right.joinCacheHits⟩

/-- An exact window and the cache after constructing its crossing bridges.
The whole inventory is suspended so recursion can pass its specification without generating a list. -/
structure ForestWindow (base : ClosedView k) (whole : Unit → List (Edge k)) (original : List (Edge k)) (offset count : Nat) where
  aligned : AlignedBlock base original offset count
  next : BridgeMemo base
  saved : Option (WindowJoinCache base (whole ()))
  work : ForestWindowWork
  assembly : work.joins+(if count = 0 then 0 else 1) = work.reusedBlocks

namespace ForestWindow

variable {whole : Unit → List (Edge k)} {original nextOriginal : List (Edge k)} {offset count start length width : Nat}

@[inline] private def retag (window : ForestWindow base whole original offset count)
    (same : original = nextOriginal) (sameOffset : offset = start) (sameWidth : count = length) :
    ForestWindow base whole nextOriginal start length := by
  cases same
  cases sameOffset
  cases sameWidth
  exact window

@[simp] private theorem retag_work (window : ForestWindow base whole original offset count)
    (same : original = nextOriginal) (sameOffset : offset = start) (sameWidth : count = length) :
    (window.retag same sameOffset sameWidth).work = window.work := by
  cases same
  cases sameOffset
  cases sameWidth
  rfl

@[inline] private def withLater (window : ForestWindow base whole original offset count)
    {later : List (Edge k)} (within : offset+count ≤ original.length) :
    ForestWindow base whole (original ++ later) offset count :=
  ⟨window.aligned.withLater later within,window.next,window.saved,window.work,window.assembly⟩

@[simp] private theorem withLater_work (window : ForestWindow base whole original offset count)
    {later : List (Edge k)} (within : offset+count ≤ original.length) :
    (window.withLater (later := later) within).work = window.work := rfl

@[inline] private def withEarlier (window : ForestWindow base whole original offset count)
    {earlier : List (Edge k)} (size : earlier.length = width) :
    ForestWindow base whole (earlier ++ original) (width+offset) count :=
  ⟨window.aligned.withEarlier earlier size,window.next,window.saved,window.work,window.assembly⟩

@[simp] private theorem withEarlier_work (window : ForestWindow base whole original offset count)
    {earlier : List (Edge k)} (size : earlier.length = width) :
    (window.withEarlier size).work = window.work := rfl

-- Inline the work updates and glue so the edge-list index is erased before a runtime call.
@[inline] private def visitTree (selected : ForestWindow base whole original offset count) : ForestWindow base whole original offset count :=
  { selected with work := { selected.work with treeVisits := selected.work.treeVisits+1 } }

@[inline] private def visitRoot (selected : ForestWindow base whole original offset count) : ForestWindow base whole original offset count :=
  { selected with work := { selected.work with rootVisits := selected.work.rootVisits+1 } }

private def hit (block : OccurrenceBlock base count) (positive : 0 < count) (memo : BridgeMemo base)
    (saved : Option (WindowJoinCache base (whole ()))) : ForestWindow base whole block.edgeList 0 count :=
  ⟨AlignedBlock.atRoot block count rfl,memo,saved,{treeVisits := 1,reusedBlocks := 1},
    by simp [Nat.ne_of_gt positive]⟩

@[inline] private def glue (older : ForestWindow base whole original offset n)
    (newer : ForestWindow base whole original (offset+n) m)
    (leftPositive : 0 < n) (rightPositive : 0 < m) (stays : base.PreservesClasses classify) :
    ForestWindow base whole original offset (n+m) :=
  let connected := older.aligned.block.join newer.aligned.block stays newer.next
  let work := older.work.combine newer.work connected.scan.reads connected.linkBits
  ⟨older.aligned.stitch newer.aligned connected,connected.scan.next,newer.saved,work,by
      have oldCount := older.assembly
      have newCount := newer.assembly
      simp only [Nat.ne_of_gt leftPositive,Nat.ne_of_gt rightPositive,if_false] at oldCount newCount
      simp only [work,ForestWindowWork.combine,Nat.ne_of_gt (by omega : 0 < n+m),if_false]
      omega⟩

/-- Look up a stitched interval by global coordinates before recursing into its parts. -/
@[inline] private def cachedJoin {anchor : Nat} (embed : InventoryOffset (whole ()) original anchor)
    (within : offset+count ≤ original.length) (positive : 0 < count) (memo : BridgeMemo base)
    (saved : Option (WindowJoinCache base (whole ()))) :
    Option (ForestWindow base whole original offset count) := do
  let cache ← saved
  let hit ← cache.lookup (anchor+offset) count
  pure ⟨hit.restrict embed within,memo,saved,{reusedBlocks := 1,joinCacheHits := 1},
    by simp [Nat.ne_of_gt positive]⟩

private theorem cachedJoin_work {anchor : Nat} (embed : InventoryOffset (whole ()) original anchor)
    (within : offset+count ≤ original.length) (positive : 0 < count) (memo : BridgeMemo base)
    (saved : Option (WindowJoinCache base (whole ()))) (found : ForestWindow base whole original offset count)
    (hit : cachedJoin embed within positive memo saved = some found) :
    found.work = {reusedBlocks := 1,joinCacheHits := 1} := by
  cases saved with
  | none => simp [cachedJoin] at hit
  | some cache =>
    cases reply : cache.lookup (anchor+offset) count with
    | none => simp [cachedJoin,reply] at hit
    | some yes =>
      simp [cachedJoin,reply] at hit
      cases hit
      rfl

@[inline] private def saveJoin (window : ForestWindow base whole original offset count)
    {anchor : Nat} (embed : InventoryOffset (whole ()) original anchor) : ForestWindow base whole original offset count :=
  { window with saved := window.saved.map fun cache => cache.record (window.aligned.place embed) }

@[simp] private theorem retag_saved (window : ForestWindow base whole original offset count)
    (same : original = nextOriginal) (sameOffset : offset = start) (sameWidth : count = length) :
    (window.retag same sameOffset sameWidth).saved = window.saved := by
  cases same
  cases sameOffset
  cases sameWidth
  rfl

@[simp] private theorem withLater_saved (window : ForestWindow base whole original offset count)
    {later : List (Edge k)} (within : offset+count ≤ original.length) :
    (window.withLater (later := later) within).saved = window.saved := rfl

@[simp] private theorem withEarlier_saved (window : ForestWindow base whole original offset count)
    {earlier : List (Edge k)} (size : earlier.length = width) :
    (window.withEarlier size).saved = window.saved := rfl

@[simp] private theorem saveJoin_work (window : ForestWindow base whole original offset count)
    {anchor : Nat} (embed : InventoryOffset (whole ()) original anchor) :
    (window.saveJoin embed).work = window.work := rfl

@[simp] private theorem saveJoin_saved (window : ForestWindow base whole original offset count)
    {anchor : Nat} (embed : InventoryOffset (whole ()) original anchor) :
    (window.saveJoin embed).saved = window.saved.map (fun cache => cache.record (window.aligned.place embed)) := rfl

@[simp] private theorem visitTree_saved (window : ForestWindow base whole original offset count) :
    window.visitTree.saved = window.saved := rfl

@[simp] private theorem visitRoot_saved (window : ForestWindow base whole original offset count) :
    window.visitRoot.saved = window.saved := rfl

@[simp] private theorem glue_saved (left : ForestWindow base whole original offset count)
    (right : ForestWindow base whole original (offset+count) length) (a : 0 < count) (b : 0 < length)
    (stays : base.PreservesClasses classify) : (left.glue right a b stays).saved = right.saved := rfl

end ForestWindow

/-- Selector work determined by interval coordinates and shape with the stitched-window cache disabled. -/
structure WindowGeometry where
  rootVisits : Nat := 0
  treeVisits : Nat := 0
  joins : Nat := 0
  deriving DecidableEq, Repr

def ForestWindowWork.geometry (work : ForestWindowWork) : WindowGeometry :=
  ⟨work.rootVisits,work.treeVisits,work.joins⟩

def WindowGeometry.add (a b : WindowGeometry) : WindowGeometry :=
  ⟨a.rootVisits+b.rootVisits,a.treeVisits+b.treeVisits,a.joins+b.joins⟩

private def WindowGeometry.visitTree (work : WindowGeometry) : WindowGeometry :=
  {work with treeVisits := work.treeVisits+1}

private def WindowGeometry.visitRoot (work : WindowGeometry) : WindowGeometry :=
  {work with rootVisits := work.rootVisits+1}

private def WindowGeometry.join (a b : WindowGeometry) : WindowGeometry :=
  let work := a.add b
  {work with joins := work.joins+1}

private def rankedGeometry (rank offset count : Nat) : WindowGeometry :=
  if offset = 0 ∧ count = 2^rank then {treeVisits := 1}
  else
    match rank with
    | 0 => {treeVisits := 1}
    | r+1 =>
      let cut := 2^r
      if offset+count ≤ cut then (rankedGeometry r offset count).visitTree
      else if cut ≤ offset then (rankedGeometry r (offset-cut) count).visitTree
      else
        let left := cut-offset
        ((rankedGeometry r offset left).join (rankedGeometry r 0 (count-left))).visitTree

private def rootGeometry : List Nat → Nat → Nat → Nat → WindowGeometry
  | [], _, _, _ => {}
  | rank :: older, width, offset, count =>
    let cut := width-2^rank
    if offset+count ≤ cut then (rootGeometry older cut offset count).visitRoot
    else if cut ≤ offset then (rankedGeometry rank (offset-cut) count).visitRoot
    else
      let left := cut-offset
      ((rootGeometry older cut offset left).join (rankedGeometry rank 0 (count-left))).visitRoot

/-- Dry-run the structural portion using only the occupied ranks. No endpoint readers,
bridges or compiled path matrices are used by this calculation. -/
def OccurrenceForest.windowGeometry (forest : OccurrenceForest base n) (offset count : Nat) :
    WindowGeometry :=
  if count = 0 then {} else rootGeometry forest.ranks n offset count

@[simp] theorem OccurrenceForest.windowGeometry_empty (forest : OccurrenceForest base n) (offset : Nat) :
    forest.windowGeometry offset 0 = {} := rfl

private theorem geometry_visitRoot {whole : Unit → List (Edge k)} {original : List (Edge k)}
    {offset count : Nat} (window : ForestWindow base whole original offset count) :
    window.visitRoot.work.geometry = window.work.geometry.visitRoot := rfl

private theorem geometry_visitTree {whole : Unit → List (Edge k)} {original : List (Edge k)}
    {offset count : Nat} (window : ForestWindow base whole original offset count) :
    window.visitTree.work.geometry = window.work.geometry.visitTree := rfl

private theorem geometry_glue {whole : Unit → List (Edge k)} {original : List (Edge k)} {offset : Nat}
    (left : ForestWindow base whole original offset n) (right : ForestWindow base whole original (offset+n) m)
    (a : 0 < n) (b : 0 < m) (stays : base.PreservesClasses classify) :
    (left.glue right a b stays).work.geometry = left.work.geometry.join right.work.geometry := rfl

private structure RankedSelection (whole : Unit → List (Edge k)) (block : OccurrenceBlock base (2^n))
    (offset count : Nat) (saved : Option (WindowJoinCache base (whole ()))) where
  result : ForestWindow base whole block.edgeList offset count
  rootsFree : result.work.rootVisits = 0
  bounded : result.work.treeVisits ≤ 1+2*n*fringes (2^n) offset count
  uncached : saved = none → result.saved = none ∧ result.work.geometry = rankedGeometry n offset count

private def selectRanked (stays : base.PreservesClasses classify) {whole : Unit → List (Edge k)} :
    {rank : Nat} → {block : OccurrenceBlock base (2^rank)} →
    (tree : RankedInterval base rank block) → (anchor offset count : Nat) →
    InventoryOffset (whole ()) block.edgeList anchor → offset+count ≤ 2^rank → 0 < count →
    BridgeMemo base → (saved : Option (WindowJoinCache base (whole ()))) → RankedSelection whole block offset count saved
  | rank, block, tree, anchor, offset, count, embed, within, positive, memo, saved =>
    if full : offset = 0 ∧ count = 2^rank then
      ⟨(ForestWindow.hit block (by omega) memo saved).retag rfl full.1.symm full.2.symm,
        by simp [ForestWindow.hit],by simp [ForestWindow.hit],by
          intro absent
          rw [rankedGeometry.eq_def,if_pos full]
          simp [ForestWindow.hit,ForestWindowWork.geometry,absent]⟩
    else
      match tree with
      | .leaf _ => by
        have one : count = 1 := by simpa using (show count = 2^0 by omega)
        exact (full ⟨by omega,one⟩).elim
      | .node (rank := r) (left := left) (right := right) older newer _ order =>
        have total := RankedBlock.power_double r
        have boundary := positive_fringe full
        have leftEmbed := embed.left order
        have rightEmbed := embed.right order left.edgeList_length
        if fitsLeft : offset+count ≤ 2^r then
          let child := selectRanked stays older anchor offset count leftEmbed fitsLeft positive memo saved
          let found := (child.result.withLater (later := right.edgeList) (by simpa using fitsLeft)).retag order.symm rfl rfl
          ⟨found.visitTree,by simpa [found,ForestWindow.visitTree] using child.rootsFree,by
            have routed := fringes_left (r := 2^r) fitsLeft
            rw [total] at routed
            simpa [found,ForestWindow.visitTree] using visits_one_child (Nat.le_refl r) routed boundary child.bounded,by
            intro absent
            have exactWork := child.uncached absent
            rw [rankedGeometry,if_neg full,if_pos fitsLeft]
            simpa only [found,ForestWindow.visitTree_saved,ForestWindow.retag_saved,ForestWindow.withLater_saved,
              geometry_visitTree,ForestWindow.retag_work,ForestWindow.withLater_work] using
              And.intro exactWork.1 (congrArg WindowGeometry.visitTree exactWork.2)⟩
        else if fitsRight : 2^r ≤ offset then
          have localFit : offset-2^r+count ≤ 2^r := by omega
          let child := selectRanked stays newer (anchor+2^r) (offset-2^r) count rightEmbed localFit positive memo saved
          let found := (child.result.withEarlier left.edgeList_length).retag order.symm (by omega) rfl
          ⟨found.visitTree,by simpa [found,ForestWindow.visitTree] using child.rootsFree,by
            have routed := fringes_right (r := 2^r) (count := count) fitsRight
            rw [total] at routed
            simpa [found,ForestWindow.visitTree] using visits_one_child (Nat.le_refl r) routed boundary child.bounded,by
            intro absent
            have exactWork := child.uncached absent
            rw [rankedGeometry,if_neg full,if_neg fitsLeft,if_pos fitsRight]
            simpa only [found,ForestWindow.visitTree_saved,ForestWindow.retag_saved,ForestWindow.withEarlier_saved,
              geometry_visitTree,ForestWindow.retag_work,ForestWindow.withEarlier_work] using
              And.intro exactWork.1 (congrArg WindowGeometry.visitTree exactWork.2)⟩
        else
          match kept : ForestWindow.cachedJoin embed (by simpa using within) positive memo saved with
          | some found =>
            have work := ForestWindow.cachedJoin_work _ _ _ _ _ _ kept
            ⟨found.visitTree,by simp [ForestWindow.visitTree,work],
              by simp [ForestWindow.visitTree,work],by
                intro absent
                rw [absent] at kept
                cases kept⟩
          | none =>
            let a := 2^r-offset
            let b := count-a
            have aPositive : 0 < a := by dsimp [a]; omega
            have bPositive : 0 < b := by dsimp [b,a]; omega
            let first := selectRanked stays older anchor offset a leftEmbed (by dsimp [a]; omega) aPositive memo saved
            let last := selectRanked stays newer (anchor+2^r) 0 b rightEmbed (by dsimp [b,a]; omega) bPositive
              first.result.next first.result.saved
            let firstPart := first.result.withLater (later := right.edgeList) (by simp [a]; omega)
            let lastPart := (last.result.withEarlier left.edgeList_length).retag rfl (by dsimp [a]; omega) rfl
            let found := (firstPart.glue lastPart aPositive bPositive stays).retag order.symm rfl (by dsimp [a,b]; omega)
            ⟨(found.saveJoin embed).visitTree,by
              simp [found,firstPart,lastPart,ForestWindow.glue,ForestWindowWork.combine,
                ForestWindow.visitTree,ForestWindow.saveJoin,first.rootsFree,last.rootsFree],by
              have same : fringes (2^r) offset a + fringes (2^r) 0 b = fringes (2^(r+1)) offset count := by
                dsimp [a,b]
                rw [← total]
                exact fringes_cross (by omega) (by omega)
              have nonempty : 0 < fringes (2^r) offset a + fringes (2^r) 0 b := same.symm ▸ boundary
              have steps := visits_two_children first.bounded last.bounded nonempty
              simpa [found,firstPart,lastPart,ForestWindow.glue,ForestWindowWork.combine,
                ForestWindow.visitTree,ForestWindow.saveJoin,same] using steps,by
              intro absent
              have leftDone := first.uncached absent
              have rightDone := last.uncached leftDone.1
              rw [rankedGeometry,if_neg full,if_neg fitsLeft,if_neg fitsRight]
              simp only [found,firstPart,lastPart,ForestWindow.visitTree_saved,ForestWindow.saveJoin_saved,
                ForestWindow.retag_saved,ForestWindow.glue_saved,ForestWindow.withEarlier_saved,rightDone.1,
                Option.map_none,true_and,geometry_visitTree,ForestWindow.saveJoin_work,ForestWindow.retag_work,
                geometry_glue,ForestWindow.withLater_work,ForestWindow.withEarlier_work,leftDone.2,rightDone.2]
              exact ⟨rfl,rfl⟩⟩
termination_by structural _ _ tree => tree

private structure RootSelection (whole : Unit → List (Edge k)) (blocks : List (RankedBlock base))
    (width rankBound offset count : Nat) (saved : Option (WindowJoinCache base (whole ()))) where
  result : ForestWindow base whole (forestEdges blocks) offset count
  rootsBounded : result.work.rootVisits ≤ blocks.length
  treesBounded : result.work.treeVisits ≤ blocks.length+2*rankBound*fringes width offset count
  uncached : saved = none → result.saved = none ∧
    result.work.geometry = rootGeometry (blocks.map RankedBlock.rank) width offset count

private theorem fringe_cost_mono {r s a b : Nat} (rank : r ≤ s) (fringe : a ≤ b) :
    2*r*a ≤ 2*s*b :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ rank) fringe

/-- Visit roots from the newest end, joining selected fragments in ordinal order. -/
private def selectRoots (stays : base.PreservesClasses classify) (rankBound : Nat) {whole : Unit → List (Edge k)} :
    (blocks : List (RankedBlock base)) → (width : Nat) → (forestEdges blocks).length = width →
    (∀ root ∈ blocks, root.rank ≤ rankBound) →
    (anchor offset count : Nat) → InventoryOffset (whole ()) (forestEdges blocks) anchor →
    offset+count ≤ width → 0 < count →
    BridgeMemo base → (saved : Option (WindowJoinCache base (whole ()))) →
    RootSelection whole blocks width rankBound offset count saved
  | [], width, size, _, _, _, _, _, within, positive, _, _ => by simp [forestEdges] at size; omega
  | newest :: older, width, size, rankFits, anchor, offset, count, embed, within, positive, memo, saved =>
    let newestWidth := 2^newest.rank
    let cut := width-newestWidth
    have olderWidth : (forestEdges older).length = cut := by
      simp only [forestEdges,List.length_append,OccurrenceBlock.edgeList_length] at size
      dsimp [cut,newestWidth]
      omega
    have sum : cut+newestWidth = width := by
      simp only [forestEdges,List.length_append,OccurrenceBlock.edgeList_length] at size
      rw [← olderWidth]
      exact size
    have olderRanks : ∀ root ∈ older, root.rank ≤ rankBound :=
      fun root mem => rankFits root (List.mem_cons_of_mem _ mem)
    have newestRank := rankFits newest (List.mem_cons_self ..)
    have leftEmbed := embed.left (forestEdges.eq_2 _ _)
    have rightEmbed := embed.right (forestEdges.eq_2 _ _) olderWidth
    if fitsLeft : offset+count ≤ cut then
      let child := selectRoots stays rankBound older cut olderWidth olderRanks anchor offset count leftEmbed fitsLeft positive memo saved
      let found := child.result.withLater (later := newest.summary.edgeList) (olderWidth.symm ▸ fitsLeft)
      ⟨found.visitRoot,by simpa [found,ForestWindow.visitRoot] using Nat.succ_le_succ child.rootsBounded,by
        have routed := fringes_left (r := newestWidth) fitsLeft
        rw [sum] at routed
        have bound := Nat.le_trans child.treesBounded
          (Nat.add_le_add_left (fringe_cost_mono (Nat.le_refl rankBound) routed) older.length)
        simp only [found,ForestWindow.visitRoot,ForestWindow.withLater_work,List.length_cons]
        omega,by
        intro absent
        have exactWork := child.uncached absent
        dsimp only [cut,newestWidth] at fitsLeft
        simp only [List.map_cons,rootGeometry,if_pos fitsLeft,found,
          ForestWindow.visitRoot_saved,ForestWindow.withLater_saved,geometry_visitRoot,ForestWindow.withLater_work]
        exact ⟨exactWork.1,congrArg WindowGeometry.visitRoot exactWork.2⟩⟩
    else if fitsRight : cut ≤ offset then
      let child := selectRanked stays newest.tree (anchor+cut) (offset-cut) count rightEmbed (by omega) positive memo saved
      let found := (child.result.withEarlier olderWidth).retag rfl (by omega) rfl
      ⟨found.visitRoot,by simp [found,ForestWindow.visitRoot,child.rootsFree],by
        have routed := fringes_right (r := newestWidth) (count := count) fitsRight
        rw [sum] at routed
        have bound := Nat.le_trans child.bounded (Nat.add_le_add_left (fringe_cost_mono newestRank routed) 1)
        simp only [found,ForestWindow.visitRoot,ForestWindow.retag_work,ForestWindow.withEarlier_work,List.length_cons]
        omega,by
        intro absent
        have exactWork := child.uncached absent
        dsimp only [cut,newestWidth] at fitsLeft fitsRight
        simp only [List.map_cons,rootGeometry,if_neg fitsLeft,if_pos fitsRight,found,
          ForestWindow.visitRoot_saved,ForestWindow.retag_saved,ForestWindow.withEarlier_saved,geometry_visitRoot,
          ForestWindow.retag_work,ForestWindow.withEarlier_work]
        exact ⟨exactWork.1,congrArg WindowGeometry.visitRoot exactWork.2⟩⟩
    else
      match kept : ForestWindow.cachedJoin embed (size.symm ▸ within) positive memo saved with
      | some found =>
        have work := ForestWindow.cachedJoin_work _ _ _ _ _ _ kept
        ⟨found.visitRoot,by simp [ForestWindow.visitRoot,work],by simp [ForestWindow.visitRoot,work],by
          intro absent
          rw [absent] at kept
          cases kept⟩
      | none =>
        let a := cut-offset
        let b := count-a
        have aPositive : 0 < a := by dsimp [a]; omega
        have bPositive : 0 < b := by dsimp [b,a]; omega
        let first := selectRoots stays rankBound older cut olderWidth olderRanks anchor offset a leftEmbed
          (by dsimp [a]; omega) aPositive memo saved
        let last := selectRanked stays newest.tree (anchor+cut) 0 b rightEmbed
          (by dsimp [b,a]; omega) bPositive first.result.next first.result.saved
        let firstPart := first.result.withLater (later := newest.summary.edgeList) (by rw [olderWidth]; dsimp [a]; omega)
        let lastPart := (last.result.withEarlier olderWidth).retag rfl (by dsimp [a]; omega) rfl
        let found := (firstPart.glue lastPart aPositive bPositive stays).retag rfl rfl (by dsimp [a,b]; omega)
        ⟨(found.saveJoin embed).visitRoot,by
          simpa [found,firstPart,lastPart,ForestWindow.glue,ForestWindowWork.combine,
            ForestWindow.visitRoot,ForestWindow.saveJoin,last.rootsFree] using Nat.succ_le_succ first.rootsBounded,by
          have same : fringes cut offset a + fringes newestWidth 0 b = fringes width offset count := by
            dsimp [a,b]
            rw [← sum]
            exact fringes_cross (by omega) (by omega)
          have latest := Nat.le_trans last.bounded
            (Nat.add_le_add_left (fringe_cost_mono newestRank (Nat.le_refl (fringes newestWidth 0 b))) 1)
          have combine := Nat.add_le_add first.treesBounded latest
          have distribute : 2*rankBound*fringes width offset count =
              2*rankBound*fringes cut offset a + 2*rankBound*fringes newestWidth 0 b := by
            rw [← same,Nat.mul_add]
          simp only [found,firstPart,lastPart,ForestWindow.glue,ForestWindowWork.combine,ForestWindow.visitRoot,
            ForestWindow.saveJoin,ForestWindow.retag_work,ForestWindow.withLater_work,ForestWindow.withEarlier_work,List.length_cons]
          omega,by
          intro absent
          have leftDone := first.uncached absent
          have rightDone := last.uncached leftDone.1
          dsimp only [cut,newestWidth] at fitsLeft fitsRight
          simp only [List.map_cons,rootGeometry,if_neg fitsLeft,if_neg fitsRight,
            found,firstPart,lastPart,ForestWindow.visitRoot_saved,ForestWindow.saveJoin_saved,
            ForestWindow.retag_saved,ForestWindow.glue_saved,ForestWindow.withEarlier_saved,rightDone.1,
            Option.map_none,true_and,geometry_visitRoot,ForestWindow.saveJoin_work,ForestWindow.retag_work,
            geometry_glue,ForestWindow.withLater_work,ForestWindow.withEarlier_work,leftDone.2,rightDone.2]
          exact ⟨rfl,rfl⟩⟩

structure OccurrenceForest.Window (forest : OccurrenceForest base n) (offset count : Nat) where
  result : ForestWindow base (fun _ => forest.edges) forest.edges offset count
  rootsBounded : result.work.rootVisits ≤ forest.rootCount
  treesBounded : result.work.treeVisits ≤ forest.rootCount+4*n.log2

private def OccurrenceForest.compileWindowWith (forest : OccurrenceForest base n) (offset count : Nat)
    (within : offset+count ≤ n) (stays : base.PreservesClasses classify) (memo : BridgeMemo base)
    (saved : Option (WindowJoinCache base forest.edges)) : forest.Window offset count :=
  if empty : count = 0 then by
    subst count
    exact ⟨⟨⟨(ClassDirectory.empty base classify).occurrenceBlock,fun i => i.elim0⟩,memo,saved,{},rfl⟩,
      Nat.zero_le _,Nat.zero_le _⟩
  else
    have rankFits (root : RankedBlock base) (stored : root ∈ forest.blocks) : root.rank ≤ n.log2 := by
      have fits := rank_fits stored
      change 2^root.rank ≤ forest.edges.length at fits
      rw [forest.edges_length] at fits
      exact (Nat.le_log2 (by omega)).mpr fits
    let selected := selectRoots stays n.log2 (whole := fun _ => forest.edges) forest.blocks n forest.edges_length rankFits
      0 offset count (InventoryOffset.root _) within (Nat.zero_lt_of_ne_zero empty) memo saved
    ⟨selected.result,selected.rootsBounded,by
      apply Nat.le_trans selected.treesBounded
      apply Nat.add_le_add_left
      calc 2*n.log2*fringes n offset count ≤ (2*n.log2)*2 :=
            Nat.mul_le_mul_left _ (fringes_le_two _ _ _)
        _ = 4*n.log2 := by omega⟩

/-- Compile a valid window directly from the persistent forest. -/
def OccurrenceForest.compileWindow (forest : OccurrenceForest base n) (offset count : Nat)
    (within : offset+count ≤ n) (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    forest.Window offset count :=
  forest.compileWindowWith offset count within stays memo none

/-- Initialize a join cache for the forest without reading its inventory. -/
@[inline] def OccurrenceForest.emptyWindowCache (forest : OccurrenceForest base n) :
    WindowJoinCache base forest.edges :=
  WindowJoinCache.empty base forest.edges

structure OccurrenceForest.CachedWindow (forest : OccurrenceForest base n) (offset count : Nat) where
  window : forest.Window offset count
  cache : WindowJoinCache base forest.edges

/-- Use and retain exact stitched spans. Cached joins can terminate a crossing lookup without
re-scanning its bridge candidates or rebuilding an auxiliary matrix. -/
def OccurrenceForest.compileWindowCached (forest : OccurrenceForest base n) (offset count : Nat)
    (within : offset+count ≤ n) (stays : base.PreservesClasses classify) (memo : BridgeMemo base)
    (cache : WindowJoinCache base forest.edges) : forest.CachedWindow offset count :=
  let window := forest.compileWindowWith offset count within stays memo (some cache)
  ⟨window,window.result.saved.getD cache⟩

/-- Advance a retained window cache across exactly one certified append. -/
@[inline] def OccurrenceForest.Push.advanceCache {forest : OccurrenceForest base n} {edge : Edge k}
    (added : forest.Push edge) (cache : WindowJoinCache base forest.edges) :
    WindowJoinCache base added.forestNext.edges :=
  cast (congrArg (WindowJoinCache base) added.order.symm) (cache.extend [edge])

@[simp] theorem OccurrenceForest.Push.advanceCache_size {forest : OccurrenceForest base n} {edge : Edge k}
    (added : forest.Push edge) (cache : WindowJoinCache base forest.edges) :
    (added.advanceCache cache).size = cache.size := by
  have invariant {first second : List (Edge k)} (same : first = second)
      (kept : WindowJoinCache base first) :
      (cast (congrArg (WindowJoinCache base) same) kept).size = kept.size := by
    cases same
    rfl
  exact invariant added.order.symm (cache.extend [edge])

@[simp] theorem OccurrenceForest.Push.advanceCache_contains {forest : OccurrenceForest base n} {edge : Edge k}
    (added : forest.Push edge) (cache : WindowJoinCache base forest.edges) (offset count : Nat) :
    (added.advanceCache cache).contains offset count = cache.contains offset count := by
  have invariant {first second : List (Edge k)} (same : first = second)
      (kept : WindowJoinCache base first) :
      (cast (congrArg (WindowJoinCache base) same) kept).contains offset count = kept.contains offset count := by
    cases same
    rfl
  exact invariant added.order.symm (cache.extend [edge])

theorem OccurrenceForest.compileWindow_empty (forest : OccurrenceForest base n) (offset : Nat)
    (within : offset ≤ n) (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    let empty := forest.compileWindow offset 0 (by simpa using within) stays memo
    empty.result.work = {} ∧ empty.result.next = memo := by
  simp [compileWindow,compileWindowWith]

/-- The dry run predicts the structural counters exactly when there is no stitched-window cache.
The contents of the physical bridge memo do not change these counters. -/
theorem OccurrenceForest.compileWindow_geometry (forest : OccurrenceForest base n) (offset count : Nat)
    (within : offset+count ≤ n) (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    (forest.compileWindow offset count within stays memo).result.work.geometry = forest.windowGeometry offset count := by
  by_cases empty : count = 0
  · subst count
    rw [(forest.compileWindow_empty offset (by simpa using within) stays memo).1]
    rfl
  simp only [compileWindow,compileWindowWith,empty,dif_neg,windowGeometry,if_false]
  exact (RootSelection.uncached _ rfl).2

/-- The new window reader agrees with a cold index for its slice of the original inventory. -/
theorem ForestWindow.read_exact {original : List (Edge k)} {offset count : Nat}
    (window : ForestWindow base whole original offset count) (cold : Index k count)
    (sameBase : cold.base = base) (sameOrder : ∀ i : Fin count, original[offset+i.val]? = some (cold.edges.get i)) :
    window.aligned.block.closure.reaches = cold.link := by
  have atOrdinal (i : Fin count) : window.aligned.block.ports.edge i = cold.edges.get i :=
    Option.some.inj ((window.aligned.order i).symm.trans (sameOrder i))
  exact block_read_exact window.aligned.block cold sameBase atOrdinal

/-- A window directory carries the original occurrence order with no closure payload. -/
structure AlignedPorts (original : List (Edge k)) (offset count : Nat) where
  ports : OccurrencePorts k count
  order : ∀ i : Fin count, original[offset+i.val]? = some (ports.edge i)

@[inline] private def AlignedPorts.retag {original : List (Edge k)} {offset nextOffset count nextCount : Nat}
    (slice : AlignedPorts original offset count) (sameOffset : offset = nextOffset) (sameCount : count = nextCount) :
    AlignedPorts original nextOffset nextCount := by
  cases sameOffset
  cases sameCount
  exact slice

@[inline] private def AlignedPorts.atRoot {original : List (Edge k)} {anchor : Nat}
    (block : OccurrenceBlock base n) (embed : InventoryOffset original block.edgeList anchor) :
    AlignedPorts original anchor n :=
  ⟨block.ports,fun i => embed i.val _ (by simp [OccurrenceBlock.edgeList,List.getElem?_ofFn,i.isLt])⟩

@[inline] private def AlignedPorts.stitch {original : List (Edge k)} {offset : Nat}
    (left : AlignedPorts original offset n) (right : AlignedPorts original (offset+n) m) :
    AlignedPorts original offset (n+m) :=
  ⟨left.ports.append right.ports,fun i => by
    induction i using Fin.addCases with
    | left j => simpa using left.order j
    | right j => simpa [Nat.add_assoc] using right.order j⟩

private structure PortSelection (whole : Unit → List (Edge k)) (offset count : Nat) (shape : WindowGeometry) where
  aligned : AlignedPorts (whole ()) offset count
  work : WindowGeometry
  exactWork : work = shape

private def selectRankedPorts {whole : Unit → List (Edge k)} :
    {rank : Nat} → {block : OccurrenceBlock base (2^rank)} → RankedInterval base rank block →
    (anchor offset count : Nat) → InventoryOffset (whole ()) block.edgeList anchor →
    offset+count ≤ 2^rank → 0 < count → PortSelection whole (anchor+offset) count (rankedGeometry rank offset count)
  | rank, block, tree, anchor, offset, count, embed, within, positive =>
    if full : offset = 0 ∧ count = 2^rank then
      ⟨(AlignedPorts.atRoot block embed).retag (by rw [full.1,Nat.add_zero]) full.2.symm,
        {treeVisits := 1},by rw [rankedGeometry.eq_def,if_pos full]⟩
    else
      match tree with
      | .leaf _ => by
        exact (full ⟨by omega,by omega⟩).elim
      | .node (rank := r) (left := left) older newer _ order =>
        have total := RankedBlock.power_double r
        let leftEmbed := embed.left order
        let rightEmbed := embed.right order left.edgeList_length
        if fitsLeft : offset+count ≤ 2^r then
          let child := selectRankedPorts older anchor offset count leftEmbed fitsLeft positive
          ⟨child.aligned,child.work.visitTree,by rw [rankedGeometry,if_neg full,if_pos fitsLeft,child.exactWork]⟩
        else if fitsRight : 2^r ≤ offset then
          let child := selectRankedPorts newer (anchor+2^r) (offset-2^r) count rightEmbed (by omega) positive
          ⟨child.aligned.retag (by omega) rfl,child.work.visitTree,by
            rw [rankedGeometry,if_neg full,if_neg fitsLeft,if_pos fitsRight,child.exactWork]⟩
        else
          let a := 2^r-offset
          let b := count-a
          let first := selectRankedPorts older anchor offset a leftEmbed (by dsimp [a]; omega) (by dsimp [a]; omega)
          let last := selectRankedPorts newer (anchor+2^r) 0 b rightEmbed
            (by dsimp [a,b]; omega) (by dsimp [a,b]; omega)
          let merged := first.aligned.stitch (last.aligned.retag (by dsimp [a]; omega) rfl)
          ⟨merged.retag rfl (by dsimp [a,b]; omega),(first.work.join last.work).visitTree,by
            rw [rankedGeometry,if_neg full,if_neg fitsLeft,if_neg fitsRight,first.exactWork,last.exactWork]⟩
termination_by structural _ _ tree => tree

private def selectRootPorts {whole : Unit → List (Edge k)} :
    (blocks : List (RankedBlock base)) → (width : Nat) → (forestEdges blocks).length = width →
    (anchor offset count : Nat) → InventoryOffset (whole ()) (forestEdges blocks) anchor →
    offset+count ≤ width → 0 < count →
    PortSelection whole (anchor+offset) count (rootGeometry (blocks.map RankedBlock.rank) width offset count)
  | [], _, size, _, _, _, _, within, positive => by simp [forestEdges] at size; omega
  | newest :: older, width, size, anchor, offset, count, embed, within, positive =>
    let cut := width-2^newest.rank
    have olderWidth : (forestEdges older).length = cut := by
      simp only [forestEdges,List.length_append,OccurrenceBlock.edgeList_length] at size
      dsimp [cut]
      omega
    have sum : cut+2^newest.rank = width := by
      simp only [forestEdges,List.length_append,OccurrenceBlock.edgeList_length] at size
      rwa [← olderWidth]
    let leftEmbed := embed.left (forestEdges.eq_2 _ _)
    let rightEmbed := embed.right (forestEdges.eq_2 _ _) olderWidth
    if fitsLeft : offset+count ≤ cut then
      let child := selectRootPorts older cut olderWidth anchor offset count leftEmbed fitsLeft positive
      ⟨child.aligned,child.work.visitRoot,by
        dsimp only [cut] at fitsLeft
        simp only [List.map_cons,rootGeometry,if_pos fitsLeft,child.exactWork]
        rfl⟩
    else if fitsRight : cut ≤ offset then
      let child := selectRankedPorts newest.tree (anchor+cut) (offset-cut) count rightEmbed (by omega) positive
      ⟨child.aligned.retag (by omega) rfl,child.work.visitRoot,by
        dsimp only [cut] at fitsLeft fitsRight
        simp only [List.map_cons,rootGeometry,if_neg fitsLeft,if_pos fitsRight,child.exactWork]
        rfl⟩
    else
      let a := cut-offset
      let b := count-a
      let first := selectRootPorts older cut olderWidth anchor offset a leftEmbed (by dsimp [a]; omega) (by dsimp [a]; omega)
      let last := selectRankedPorts newest.tree (anchor+cut) 0 b rightEmbed
        (by dsimp [a,b]; omega) (by dsimp [a,b]; omega)
      let merged := first.aligned.stitch (last.aligned.retag (by dsimp [a]; omega) rfl)
      ⟨merged.retag rfl (by dsimp [a,b]; omega),(first.work.join last.work).visitRoot,by
        dsimp only [cut] at fitsLeft fitsRight
        simp only [List.map_cons,rootGeometry,if_neg fitsLeft,if_neg fitsRight,first.exactWork,last.exactWork]
        rfl⟩

structure OccurrenceForest.PortWindow (forest : OccurrenceForest base n) (offset count : Nat) where
  aligned : AlignedPorts forest.edges offset count
  work : WindowGeometry
  exactWork : work = forest.windowGeometry offset count

/-- Select a directory without evaluating the base or building a new bridge.
The `joins` counter counts only endpoint-directory merges. -/
def OccurrenceForest.windowPorts (forest : OccurrenceForest base n) (offset count : Nat)
    (within : offset+count ≤ n) : forest.PortWindow offset count :=
  if zero : count = 0 then by
    subst count
    exact ⟨⟨OccurrencePorts.empty k,fun i => i.elim0⟩,{},rfl⟩
  else
    let selected := selectRootPorts (whole := fun _ => forest.edges) forest.blocks n forest.edges_length
      0 offset count (InventoryOffset.root _) within (Nat.zero_lt_of_ne_zero zero)
    ⟨selected.aligned.retag (Nat.zero_add _) rfl,selected.work,by
      simpa only [windowGeometry,if_neg zero] using selected.exactWork⟩

theorem OccurrenceForest.PortWindow.sameEdges {forest : OccurrenceForest base n} {offset count : Nat}
    (dir : forest.PortWindow offset count) (compiled : AlignedBlock base forest.edges offset count) (i : Fin count) :
    dir.aligned.ports.edge i = compiled.block.ports.edge i :=
  Option.some.inj ((dir.aligned.order i).symm.trans (compiled.order i))

theorem OccurrenceForest.PortWindow.visitBounds {forest : OccurrenceForest base n} {offset count : Nat}
    (dir : forest.PortWindow offset count) (within : offset+count ≤ n) :
    dir.work.rootVisits ≤ forest.rootCount ∧ dir.work.treeVisits ≤ forest.rootCount+4*n.log2 := by
  have stays : base.PreservesClasses (fun _ => 0) := fun _ _ _ => rfl
  let reference := forest.compileWindow offset count within stays (SourceMemo.empty _)
  have same : dir.work = reference.result.work.geometry :=
    dir.exactWork.trans (forest.compileWindow_geometry offset count within stays _).symm
  rw [same]
  exact ⟨reference.rootsBounded,reference.treesBounded⟩

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
