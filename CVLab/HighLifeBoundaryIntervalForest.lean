import CVLab.HighLifeBoundaryBlocks

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

open CVLab.FiniteReachability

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

theorem OccurrenceBlock.Join.edgeList {left : OccurrenceBlock base n} {right : OccurrenceBlock base m}
    {memo : BridgeMemo base} (joined : left.Join right classify memo) :
    joined.block.edgeList = left.edgeList ++ right.edgeList := by
  unfold OccurrenceBlock.edgeList
  apply ofFn_concatenate
  · intro i
    rw [joined.portOrder,OccurrencePorts.append_edge_left]
  · intro j
    rw [joined.portOrder,OccurrencePorts.append_edge_right]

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

/-- The composed reader agrees with any cold index for the same original occurrence order. -/
theorem OccurrenceForest.Compilation.read_exact {forest : OccurrenceForest base n}
    (compiled : forest.Compilation) (cold : Index k n) (sameBase : cold.base = base)
    (sameOrder : forest.edges = List.ofFn cold.edges.get) :
    compiled.block.closure.reaches = cold.link := by
  have edges := compiled.order.trans sameOrder
  have atOrdinal (i : Fin n) : compiled.block.ports.edge i = cold.edges.get i := by
    have equal := congrArg (fun l : List (Edge k) => l[i.val]?) edges
    simpa [OccurrenceBlock.edgeList,List.getElem?_ofFn,i.isLt] using equal
  funext i j
  apply Bool.eq_iff_iff.mpr
  constructor
  · apply compiled.block.least cold.link cold.link_refl cold.link_trans
    intro a b edge
    apply cold.link_step
    simpa only [sameBase,atOrdinal] using edge
  · apply cold.link_least compiled.block.closure.reaches compiled.block.closure.refl compiled.block.closure.trans
    intro a b edge
    apply compiled.block.step
    simpa only [sameBase,atOrdinal] using edge

/-- A cached block aligned with a slice of the original ordinal inventory. -/
structure AlignedBlock (base : ClosedView k) (original : List (Edge k)) (offset count : Nat) where
  block : OccurrenceBlock base count
  order : ∀ i : Fin count, original[offset+i.val]? = some (block.ports.edge i)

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

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
