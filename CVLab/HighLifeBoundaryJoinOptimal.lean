import CVLab.HighLifeBoundaryJoinPlan
import CVLab.IntervalBracketing

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

namespace JoinPlan

variable {k n m start length slots : Nat} {base : ClosedView k}

/-- Each slot preserves the identity and width of its compiled leaf. -/
abbrev Leaf (base : ClosedView k) := Sigma (OccurrenceBlock base)

def inventory : {n : Nat} → JoinPlan base n → List (Leaf base)
  | _, .leaf block => [⟨_,block⟩]
  | _, .join left right => left.inventory ++ right.inventory

def Leaf.endpoints (leaf : Leaf base) : LeafPorts k :=
  ⟨leaf.2.ports.startPorts,leaf.2.ports.endPorts⟩

theorem leafPorts_inventory (plan : JoinPlan base n) : plan.leafPorts = plan.inventory.map Leaf.endpoints := by
  induction plan with
  | leaf => rfl
  | join _ _ left right => simp only [inventory,leafPorts,List.map_append,left,right]

theorem edges_inventory (plan : JoinPlan base n) :
    List.ofFn plan.ports.edge = plan.inventory.flatMap (fun leaf => leaf.2.edgeList) := by
  induction plan with
  | leaf => simp [ports,inventory,OccurrenceBlock.edgeList]
  | join _ _ left right => simp only [ports,OccurrencePorts.append_edgeList,inventory,List.flatMap_append,left,right]

theorem compile_edge_paths (first : JoinPlan base n) (second : JoinPlan base m)
    (edges : List.ofFn first.ports.edge = List.ofFn second.ports.edge) {classify : Fin k → Nat}
    (stays : base.PreservesClasses classify) (firstMemo secondMemo : BridgeMemo base) :
    ∃ width : n = m, ∀ i j : Fin n, (first.compile stays firstMemo).block.closure.reaches i j =
      (second.compile stays secondMemo).block.closure.reaches (i.cast width) (j.cast width) := by
  have width : n = m := by simpa using congrArg List.length edges
  refine ⟨width,fun i j => OccurrenceBlock.sameReader width ?_ i j⟩
  intro t
  rw [(first.compile stays firstMemo).samePorts,(second.compile stays secondMemo).samePorts]
  have entry := congrArg (fun xs : List (Edge k) => xs[t.val]?) edges
  have bound : t.val < m := width ▸ t.isLt
  exact Option.some.inj (by simpa only [List.getElem?_ofFn,t.isLt,bound,dif_pos] using entry)

theorem compile_inventory_paths (first : JoinPlan base n) (second : JoinPlan base m)
    (same : first.inventory = second.inventory) {classify : Fin k → Nat}
    (stays : base.PreservesClasses classify) (firstMemo secondMemo : BridgeMemo base) :
    ∃ width : n = m, ∀ i j : Fin n, (first.compile stays firstMemo).block.closure.reaches i j =
      (second.compile stays secondMemo).block.closure.reaches (i.cast width) (j.cast width) :=
  first.compile_edge_paths second (by rw [edges_inventory,edges_inventory,same]) stays firstMemo secondMemo

def slice (leaves : List α) (start length : Nat) : List α := (leaves.drop start).take length

private theorem take_split (leaves : List α) (l r : Nat) :
    leaves.take (l+r) = leaves.take l ++ (leaves.drop l).take r := by
  induction l generalizing leaves with
  | zero => simp
  | succ l ih =>
    cases leaves with
    | nil => simp
    | cons a as => simp only [Nat.succ_add,List.take_succ_cons,List.drop_succ_cons,List.cons_append,ih as]

theorem slice_split (leaves : List α) (start l r : Nat) :
    slice leaves start (l+r) = slice leaves start l ++ slice leaves (start+l) r := by
  unfold slice
  rw [take_split,List.drop_drop]

theorem slice_leaf (leaves : Vector α slots) (i : Fin slots) :
    slice leaves.toList i.val 1 = [leaves.get i] := by
  apply List.ext_getElem
  · have valid := i.isLt
    simp only [slice,List.length_take,List.length_drop,Vector.length_toList,List.length_singleton]
    omega
  · intro j here _
    have zero : j = 0 := by simp [slice] at here; omega
    subst j
    simp only [slice,List.getElem_take,List.getElem_drop,Nat.add_zero,Vector.getElem_toList,List.getElem_cons_zero]
    rfl

def summarize (leaves : List (Leaf base)) : LeafPorts k :=
  ⟨(Std.TreeSet.ofList (leaves.flatMap fun leaf => leaf.endpoints.starts)).toList,
    (Std.TreeSet.ofList (leaves.flatMap fun leaf => leaf.endpoints.ends)).toList⟩

private theorem summarize_ports (plan : JoinPlan base n) :
    summarize plan.inventory = ⟨plan.ports.startPorts,plan.ports.endPorts⟩ := by
  unfold summarize
  congr 1
  · refine endpointLists_eq _ _ ?_ plan.ports.startOrder ?_
    · exact (Std.TreeSet.ordered_toList (t := Std.TreeSet.ofList
        (plan.inventory.flatMap fun leaf => leaf.endpoints.starts))).imp (fun h => Nat.compare_eq_lt.mp h)
    · intro x
      simp only [Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,
        mem_start_leaf,leafPorts_inventory,List.mem_map]
      constructor
      · rintro ⟨leaf,found,seen⟩
        exact ⟨leaf.endpoints,⟨leaf,found,rfl⟩,seen⟩
      · rintro ⟨_,⟨leaf,found,rfl⟩,seen⟩
        exact ⟨leaf,found,seen⟩
  · refine endpointLists_eq _ _ ?_ plan.ports.endOrder ?_
    · exact (Std.TreeSet.ordered_toList (t := Std.TreeSet.ofList
        (plan.inventory.flatMap fun leaf => leaf.endpoints.ends))).imp (fun h => Nat.compare_eq_lt.mp h)
    · intro x
      simp only [Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,
        mem_end_leaf,leafPorts_inventory,List.mem_map]
      constructor
      · rintro ⟨leaf,found,seen⟩
        exact ⟨leaf.endpoints,⟨leaf,found,rfl⟩,seen⟩
      · rintro ⟨_,⟨leaf,found,rfl⟩,seen⟩
        exact ⟨leaf,found,seen⟩

/-- Give each interval one stored endpoint summary, with no new bridge matrix. -/
private def summaryTable (leaves : Vector (Leaf base) slots) : Vector (Vector (LeafPorts k) (slots+1)) (slots+1) :=
  let ordered := leaves.toList
  .ofFn fun start =>
    let suffix := ordered.drop start.val
    .ofFn fun width => summarize (suffix.take width.val)

def spanKeys (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat) (start left right : Nat) :
    List (Edge k) :=
  let a := summarize (slice leaves.toList start left)
  let b := summarize (slice leaves.toList (start+left) right)
  productProbeKeysFrom classify a.ends b.starts ++ productProbeKeysFrom classify b.ends a.starts

structure MatrixPrices (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat) where
  price : Nat → Nat → Nat → Nat
  exactPrice : ∀ start left right, start+left+right ≤ slots →
    let groups := (spanKeys leaves classify start left right).countP (fun key => base.reaches key.1 key.2)
    price start left right = groups*groups

/-- The endpoint directory for each span is computed once. Each split can then
generate its physical candidate keys against these two directories. -/
structure SpanProbeTable (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat) where
  directory : Nat → Nat → LeafPorts k
  exactDirectory : ∀ start width, start+width ≤ slots →
    directory start width = summarize (slice leaves.toList start width)
  keys : Nat → Nat → Nat → List (Edge k)
  exactKeys : ∀ start left right, start+left+right ≤ slots →
    keys start left right = spanKeys leaves classify start left right

def spanProbeTable (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat) : SpanProbeTable leaves classify :=
  let summaries := summaryTable leaves
  let get (start width : Nat) : LeafPorts k :=
    if hs : start < slots+1 then
      if hw : width < slots+1 then summaries[start][width] else ⟨[],[]⟩
    else ⟨[],[]⟩
  let keys (start left right : Nat) :=
    let a := get start left
    let b := get (start+left) right
    productProbeKeysFrom classify a.ends b.starts ++ productProbeKeysFrom classify b.ends a.starts
  have same (s w : Nat) (within : s+w ≤ slots) :
      get s w = summarize (slice leaves.toList s w) := by
    simp only [get,show s < slots+1 by omega,show w < slots+1 by omega,
      dif_pos,summaries,summaryTable,Vector.getElem_ofFn]
    rfl
  ⟨get,same,keys,fun start left right fits => by
    dsimp only [keys]
    rw [same start left (by omega),same (start+left) right fits]
    rfl⟩

def SpanProbeTable.price {leaves : Vector (Leaf base) slots} {classify : Fin k → Nat}
    (table : SpanProbeTable leaves classify) (read : Edge k → Bool) (s l r : Nat) : Nat :=
  let count := (table.keys s l r).countP read
  count*count

def SpanProbeTable.exactPrices {leaves : Vector (Leaf base) slots} {classify : Fin k → Nat}
    (table : SpanProbeTable leaves classify) (read : Edge k → Bool)
    (sound : ∀ start left right, start+left+right ≤ slots →
      ∀ key ∈ spanKeys leaves classify start left right, read key = base.reaches key.1 key.2) :
    MatrixPrices leaves classify :=
  ⟨table.price read,fun start left right fits => by
    simp only [SpanProbeTable.price,table.exactKeys start left right fits]
    have count : (spanKeys leaves classify start left right).countP read =
        (spanKeys leaves classify start left right).countP (fun key => base.reaches key.1 key.2) :=
      List.countP_congr fun key used => Bool.eq_iff_iff.mp (sound start left right fits key used)
    exact congrArg (fun count => count*count) count⟩

private def matrixPricesUsing (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat)
    (read : Edge k → Bool) (sound : ∀ start left right, start+left+right ≤ slots →
      ∀ key ∈ spanKeys leaves classify start left right, read key = base.reaches key.1 key.2) :
    MatrixPrices leaves classify :=
  (spanProbeTable leaves classify).exactPrices read sound

/-- Price from the exact reader when no certified warm cache is supplied. -/
def matrixPrices (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat) : MatrixPrices leaves classify :=
  matrixPricesUsing leaves classify (fun key => base.reaches key.1 key.2) (fun _ _ _ _ _ _ => rfl)

structure Rendered (leaves : Vector (Leaf base) slots) (start length : Nat) where
  width : Nat
  plan : JoinPlan base width
  ordered : plan.inventory = slice leaves.toList start length

/-- Interpret a bracketing over the original vector of compiled leaves. -/
def render (leaves : Vector (Leaf base) slots) :
    {start length : Nat} → IntervalBracketing start length → start+length ≤ slots → Rendered leaves start length
  | start, _, .leaf _, fits =>
    let i : Fin slots := ⟨start,by omega⟩
    let leaf := leaves.get i
    ⟨leaf.1,.leaf leaf.2,(slice_leaf leaves i).symm⟩
  | start, _, .join (left := l) (right := r) a b, fits =>
    let left := render leaves a (by omega)
    let right := render leaves b (by omega)
    ⟨left.width+right.width,left.plan.join right.plan,by
      rw [inventory,left.ordered,right.ordered,slice_split]⟩

private theorem join_price {leaves : Vector (Leaf base) slots} {classify : Fin k → Nat}
    (prices : MatrixPrices leaves classify) (left : JoinPlan base n) (right : JoinPlan base m)
    (atLeft : left.inventory = slice leaves.toList start l)
    (atRight : right.inventory = slice leaves.toList (start+l) r)
    (fits : start+l+r ≤ slots) :
    prices.price start l r =
      let groups := (bridgeKeys classify left.ports right.ports).countP (fun key => base.reaches key.1 key.2)
      groups*groups := by
  have a : summarize (slice leaves.toList start l) = _ := atLeft ▸ summarize_ports left
  have b : summarize (slice leaves.toList (start+l) r) = _ := atRight ▸ summarize_ports right
  have rule := prices.exactPrice start l r fits
  simp only [spanKeys] at rule
  rw [a,b] at rule
  exact rule

theorem render_cost {leaves : Vector (Leaf base) slots} {classify : Fin k → Nat}
    (prices : MatrixPrices leaves classify) (tree : IntervalBracketing start length) (fits : start+length ≤ slots) :
    (render leaves tree fits).plan.matrixBits classify = tree.cost prices.price := by
  induction tree with
  | leaf => rfl
  | @join start l r a b ihLeft ihRight =>
    let left := render leaves a (by omega)
    let right := render leaves b (by omega)
    simp only [render,matrixBits,IntervalBracketing.cost,ihLeft,ihRight]
    rw [join_price prices left.plan right.plan left.ordered right.ordered (by omega)]

def shape (start : Nat) : {n : Nat} → (plan : JoinPlan base n) → IntervalBracketing start plan.inventory.length
  | _, .leaf _ => .leaf start
  | _, .join left right =>
    cast (congrArg (IntervalBracketing start) (List.length_append (as := left.inventory) (bs := right.inventory)).symm)
      ((left.shape start).join (right.shape (start+left.inventory.length)))

private theorem splitInventory {leaves a b : List α} (same : a ++ b = slice leaves start (a.length+b.length)) :
    a = slice leaves start a.length ∧ b = slice leaves (start+a.length) b.length := by
  have lengthLeft : (slice leaves start a.length).length = a.length := by
    have total := congrArg List.length same
    simp only [slice,List.length_take,List.length_drop,List.length_append] at total ⊢
    omega
  rw [slice_split] at same
  constructor
  · have first := congrArg (List.take a.length) same
    simpa [List.take_append_of_le_length,lengthLeft] using first
  · have second := congrArg (List.drop a.length) same
    simpa [List.drop_append,lengthLeft] using second

theorem shape_cost {leaves : Vector (Leaf base) slots} {classify : Fin k → Nat} (prices : MatrixPrices leaves classify)
    (plan : JoinPlan base n) (start : Nat) (within : start+plan.inventory.length ≤ slots)
    (same : plan.inventory = slice leaves.toList start plan.inventory.length) :
    (plan.shape start).cost prices.price = plan.matrixBits classify := by
  induction plan generalizing start with
  | leaf => rfl
  | join left right ihLeft ihRight =>
    have inside : start+left.inventory.length+right.inventory.length ≤ slots := by
      simpa only [inventory,List.length_append,Nat.add_assoc] using within
    have order := splitInventory (by simpa only [inventory,List.length_append] using same :
      left.inventory ++ right.inventory =
        slice leaves.toList start (left.inventory.length+right.inventory.length))
    have transport {a b c : Nat} (shape : IntervalBracketing a b) (eq : b = c) :
        (cast (congrArg (IntervalBracketing a) eq) shape).cost prices.price = shape.cost prices.price := by
      cases eq
      rfl
    rw [shape]
    change (cast (congrArg (IntervalBracketing start) (by
      exact (List.length_append (as := left.inventory) (bs := right.inventory)).symm))
      ((left.shape start).join (right.shape (start+left.inventory.length)))).cost prices.price = _
    rw [transport _ (List.length_append (as := left.inventory) (bs := right.inventory)).symm]
    simp only [IntervalBracketing.cost,matrixBits,ihLeft start (by omega) order.1,
      ihRight (start+left.inventory.length) (by omega) order.2,
      join_price prices left right order.1 order.2 inside]

/-- The chosen plan preserves all ordered leaf slots and minimizes the new matrix
entries among every plan with that inventory. -/
structure MatrixMinimum (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat) where
  width : Nat
  plan : JoinPlan base width
  value : Nat
  ordered : plan.inventory = leaves.toList
  exactCost : value = plan.matrixBits classify
  minimal : ∀ {m}, (other : JoinPlan base m) → other.inventory = leaves.toList → value ≤ other.matrixBits classify

def minimizeMatricesWith (leaves : Vector (Leaf base) (slots+1)) (classify : Fin k → Nat)
    (prices : MatrixPrices leaves classify) : MatrixMinimum leaves classify :=
  let best := IntervalBracketing.minimize prices.price slots
  let result := render leaves best.tree (by omega)
  ⟨result.width,result.plan,best.value,by
    simpa only [slice,List.drop_zero,List.take_of_length_le (by simp : leaves.toList.length ≤ slots+1)] using
      result.ordered,
    best.exactCost.trans (render_cost prices best.tree (by omega)).symm,fun other same => by
      have size : other.inventory.length = slots+1 := by simp [same]
      have order : other.inventory = slice leaves.toList 0 other.inventory.length := by simp only [same,slice,List.drop_zero,List.take_length]
      let aligned := other.shape 0
      have optimal := best.minimal (cast (congrArg (IntervalBracketing 0) size) aligned)
      have unchanged {a b : Nat} (tree : IntervalBracketing 0 a) (eq : a = b) :
          (cast (congrArg (IntervalBracketing 0) eq) tree).cost prices.price = tree.cost prices.price := by
        cases eq
        rfl
      rw [unchanged aligned size] at optimal
      dsimp only [aligned] at optimal
      rw [shape_cost prices other 0 (by omega) order] at optimal
      exact optimal⟩

def minimizeMatrices (leaves : Vector (Leaf base) (slots+1)) (classify : Fin k → Nat) :
    MatrixMinimum leaves classify :=
  minimizeMatricesWith leaves classify (matrixPrices leaves classify)

/-- With two fixed slots all possible bracketings have the same single root cost. -/
theorem matrixBits_two_slots (first : JoinPlan base n) (second : JoinPlan base m) {classify : Fin k → Nat}
    (same : first.inventory = second.inventory) (two : first.inventory.length = 2) :
    first.matrixBits classify = second.matrixBits classify := by
  let leaves : Vector (Leaf base) 2 := ⟨first.inventory.toArray,by simpa using two⟩
  let prices := matrixPrices leaves classify
  have written : leaves.toList = first.inventory := by simp [leaves]
  have firstSlice : first.inventory = slice leaves.toList 0 first.inventory.length := by
    simp only [slice,List.drop_zero,written,List.take_length]
  have secondSlice : second.inventory = slice leaves.toList 0 second.inventory.length := by
    simp only [slice,List.drop_zero,written,same,List.take_length]
  have secondSize : second.inventory.length = 2 := same ▸ two
  rw [← shape_cost prices first 0 (by omega) firstSlice,← shape_cost prices second 0 (by omega) secondSlice]
  rw [IntervalBracketing.cost_two _ _ two,IntervalBracketing.cost_two _ _ secondSize]

theorem MatrixMinimum.compile_minimal {leaves : Vector (Leaf base) slots} {classify : Fin k → Nat}
    (minimum : MatrixMinimum leaves classify) (other : JoinPlan base m) (same : other.inventory = leaves.toList)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    (minimum.plan.compile stays memo).work.bridgeBits ≤ (other.compile stays memo).work.bridgeBits ∧
      (minimum.plan.compile stays memo).work.baseReads = (other.compile stays memo).work.baseReads := by
  constructor
  · rw [(minimum.plan.compile stays memo).bits_exact,(other.compile stays memo).bits_exact,← minimum.exactCost]
    exact minimum.minimal other same
  · apply compile_reads_congr _ stays memo
    rw [leafPorts_inventory,leafPorts_inventory,minimum.ordered,same]

theorem spanKeys_subset {leaves : Vector (Leaf base) slots} (baseline : JoinPlan base n)
    (same : baseline.inventory = leaves.toList) (classify : Fin k → Nat) (s l r : Nat) (key : Edge k) :
    key ∈ spanKeys leaves classify s l r → key ∈ baseline.probeKeys classify := by
  classical
  intro selected
  by_cases present : key ∈ baseline.probeKeys classify
  · exact present
  · exfalso
    have separated := (baseline.not_mem_probeKeys_iff classify key).mp present
    let first := slice leaves.toList s l
    let second := slice leaves.toList (s+l) r
    have parts : leaves.toList =
        leaves.toList.take s ++ (first ++ (second ++ leaves.toList.drop (s+l+r))) := by
      unfold first second slice
      rw [← List.drop_drop (i := r) (j := s+l),List.take_append_drop,
        ← List.drop_drop (i := l) (j := s),List.take_append_drop,List.take_append_drop]
    rw [leafPorts_inventory,same,parts,List.map_append,List.map_append,List.map_append] at separated
    have ordered := (List.pairwise_append.mp (List.pairwise_append.mp separated).2.1).2.2
    have never (a b : Leaf base) (ha : a ∈ first) (hb : b ∈ second) :
        ¬ a.endpoints.crosses b.endpoints classify key :=
      ordered _ (List.mem_map.mpr ⟨a,ha,rfl⟩) _
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨b,hb,rfl⟩)))
    rcases key with ⟨x,y⟩
    change (x,y) ∈ productProbeKeysFrom classify (summarize first).ends (summarize second).starts ++
      productProbeKeysFrom classify (summarize second).ends (summarize first).starts at selected
    simp only [List.mem_append,mem_productProbeKeysFrom,summarize,Std.TreeSet.mem_toList,
      Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap] at selected
    rcases selected with (⟨⟨a,ha,source⟩,⟨b,hb,target⟩,category⟩ | ⟨⟨b,hb,source⟩,⟨a,ha,target⟩,category⟩)
    · exact never a b ha hb ⟨.inl ⟨source,target⟩,category⟩
    · exact never a b ha hb ⟨.inr ⟨source,target⟩,category⟩

/-- Price all splits of the same leaf inventory from a completely covered physical cache. -/
def matrixPricesCached (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat)
    (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList) (memo : BridgeMemo base)
    (covered : ∀ key ∈ baseline.probeKeys classify, memo.contains key = true) : MatrixPrices leaves classify :=
  matrixPricesUsing leaves classify (fun key => (memo.lookup key).elim false Subtype.val) (by
    intro s l r _ key selected
    have present := covered key (spanKeys_subset baseline same classify s l r key selected)
    cases hit : memo.lookup key with
    | none =>
      have absent := (memo.lookup_none key).mp hit
      rw [present] at absent
      contradiction
    | some bit => simpa only [hit,Option.elim] using bit.property)

/-- Pay for the baseline candidate keys once, and reuse those same bits for every candidate split. -/
def optimizeMatrices (baseline : JoinPlan base n) (leaves : Vector (Leaf base) (slots+1))
    (same : baseline.inventory = leaves.toList) (classify : Fin k → Nat) (memo : BridgeMemo base) :
    MatrixMinimum leaves classify × BridgeMemo base × Nat :=
  let keys := (baseline.footprint classify).toList
  let warmed := memo.batch keys
  let prices := matrixPricesCached leaves classify baseline same warmed.next
    (fun key used => (warmed.membership key).mpr (.inr (Std.TreeSet.mem_toList.mpr ((baseline.mem_footprint classify key).mpr used))))
  ⟨minimizeMatricesWith leaves classify prices,warmed.next,warmed.reads⟩

theorem optimizeMatrices_reads (baseline : JoinPlan base n) (leaves : Vector (Leaf base) (slots+1))
    (same : baseline.inventory = leaves.toList) {classify : Fin k → Nat} (memo : BridgeMemo base)
    (stays : base.PreservesClasses classify) :
    let result := optimizeMatrices baseline leaves same classify memo
    result.2.2 = (baseline.compile stays memo).work.baseReads ∧
      (result.1.plan.compile stays result.2.1).work.baseReads = 0 := by
  let keys := (baseline.footprint classify).toList
  let warmed := memo.batch keys
  have footprint : memo.forecastReads keys = memo.forecastReads (baseline.probeKeys classify) :=
    memo.forecastReads_congr _ _ (fun key => Std.TreeSet.mem_toList.trans (baseline.mem_footprint classify key))
  constructor
  · exact (memo.batch_reads_eq_forecast keys).trans (footprint.trans (SourceMemo.freshReads_eq_forecast
      (baseline.compile stays memo).fresh).symm)
  · let result := optimizeMatrices baseline leaves same classify memo
    have orders : result.1.plan.leafPorts = baseline.leafPorts := by
      rw [leafPorts_inventory,leafPorts_inventory,result.1.ordered,same]
    change (result.1.plan.compile stays warmed.next).work.baseReads = 0
    rw [compile_reads,forecastReads_eq,SourceMemo.forecastReads_zero]
    intro key used
    exact (warmed.membership key).mpr (.inr (Std.TreeSet.mem_toList.mpr
      ((baseline.mem_footprint classify key).mpr ((probeKeys_congr orders classify key).mp used))))

end JoinPlan
end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
