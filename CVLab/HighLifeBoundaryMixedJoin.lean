import CVLab.HighLifeBoundaryJoinReuse

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
namespace JoinPlan

variable {k n offset start length slots : Nat} {base : ClosedView k} {classify : Fin k → Nat}

private def spanEdges (leaves : Vector (Leaf base) slots) (start length : Nat) : List (Edge k) :=
  (slice leaves.toList start length).flatMap (fun leaf => leaf.2.edgeList)

private theorem mem_summarize (leaves : List (Leaf base)) (x : Fin k) (side : Bool) :
    x ∈ (if side then (summarize leaves).starts else (summarize leaves).ends) ↔
      ∃ edge ∈ leaves.flatMap (fun leaf => leaf.2.edgeList), (if side then edge.1 else edge.2) = x := by
  cases side <;>
    simp only [Bool.true_eq, Bool.false_eq_true, if_true, if_false,summarize,Std.TreeSet.mem_toList,
      Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,Leaf.endpoints,
      OccurrencePorts.mem_startPorts,OccurrencePorts.mem_endPorts,OccurrenceBlock.edgeList,List.mem_ofFn]
  all_goals
    constructor
    · rintro ⟨leaf,listed,i,h⟩
      exact ⟨leaf.2.ports.edge i,⟨leaf,listed,i,rfl⟩,h⟩
    · rintro ⟨edge,⟨leaf,listed,i,rfl⟩,h⟩
      exact ⟨leaf,listed,i,h⟩

private theorem summarize_ordered (leaves : List (Leaf base)) (side : Bool) :
    (if side then (summarize leaves).starts else (summarize leaves).ends).Pairwise (· < ·) := by
  cases side
  · exact (Std.TreeSet.ordered_toList (t := Std.TreeSet.ofList
      (leaves.flatMap fun leaf => leaf.endpoints.ends))).imp (fun h => Nat.compare_eq_lt.mp h)
  · exact (Std.TreeSet.ordered_toList (t := Std.TreeSet.ofList
      (leaves.flatMap fun leaf => leaf.endpoints.starts))).imp (fun h => Nat.compare_eq_lt.mp h)

private theorem summarize_of_edges (leaves : List (Leaf base)) (ports : OccurrencePorts k n)
    (same : List.ofFn ports.edge = leaves.flatMap (fun leaf => leaf.2.edgeList)) :
    summarize leaves = ⟨ports.startPorts,ports.endPorts⟩ := by
  have startsEq : (summarize leaves).starts = ports.startPorts := by
    refine endpointLists_eq _ _ (summarize_ordered leaves true) ports.startOrder ?_
    intro x
    have listed := mem_summarize leaves x true
    rw [← same] at listed
    simp only [if_true,List.mem_ofFn,ports.mem_startPorts] at listed ⊢
    exact listed.trans ⟨fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨_,⟨i,rfl⟩,h⟩⟩
  have endsEq : (summarize leaves).ends = ports.endPorts := by
    refine endpointLists_eq _ _ (summarize_ordered leaves false) ports.endOrder ?_
    intro x
    have listed := mem_summarize leaves x false
    rw [← same] at listed
    simp only [Bool.false_eq_true,if_false,List.mem_ofFn,ports.mem_endPorts] at listed ⊢
    exact listed.trans ⟨fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨_,⟨i,rfl⟩,h⟩⟩
  cases seen : summarize leaves
  simp only [seen] at startsEq endsEq
  rw [startsEq,endsEq]

/-- An optional compiled leaf for a span of reference slots. Its width counts
occurrences, and its certificate preserves their entire order. -/
structure CacheOffer (leaves : Vector (Leaf base) slots) (start length : Nat) where
  width : Nat
  block : OccurrenceBlock base width
  ordered : block.edgeList = spanEdges leaves start length

/-- Lift an exact window-cache entry into a candidate for the same ordered slots. -/
def CacheOffer.fromCache {leaves : Vector (Leaf base) slots} {whole : Unit → List (Edge k)}
    (reference : Aligned base whole offset n)
    (sameSlots : reference.plan.inventory = slice leaves.toList start length)
    (cache : WindowJoinCache base (whole ())) : Option (CacheOffer leaves start length) :=
  (cache.lookup offset n).map fun cached =>
    ⟨n,cached.block,by
      have same (i : Fin n) : cached.block.ports.edge i = reference.plan.ports.edge i :=
        Option.some.inj ((cached.order i).symm.trans (reference.order i))
      rw [OccurrenceBlock.edgeList,funext same,edges_inventory,sameSlots]
      rfl⟩

/-- Fixed cache offers and a certified upper bound on the number of
original slots one offered leaf can cover. -/
structure CacheOffers (leaves : Vector (Leaf base) slots) where
  lookup : (start length : Nat) → Option (CacheOffer leaves start length)
  atomCap : Nat
  capPositive : 0 < atomCap
  capSound : ∀ s w, s+w ≤ slots → (lookup s w).isSome = true → w ≤ atomCap
  spans : List (Nat × Nat)
  listed : ∀ s w, s+w ≤ slots → (lookup s w).isSome = true → ∃ a b, (a,b) ∈ spans ∧ a ≤ s ∧ s+w ≤ b
  recordsExact : Bool
  exactListed : recordsExact = true → ∀ s w, s+w ≤ slots → (lookup s w).isSome = true → (s,s+w) ∈ spans

instance {leaves : Vector (Leaf base) slots} :
    CoeFun (CacheOffers leaves) (fun _ => (start length : Nat) → Option (CacheOffer leaves start length)) where
  coe := CacheOffers.lookup

def CacheOffers.available {leaves : Vector (Leaf base) slots} (offers : CacheOffers leaves) (start length : Nat) :
    Prop := (offers start length).isSome = true

/-- An arbitrary lookup has the full input width as a safe capacity. -/
def CacheOffers.ofFn {leaves : Vector (Leaf base) slots}
    (lookup : (start length : Nat) → Option (CacheOffer leaves start length)) : CacheOffers leaves :=
  ⟨lookup,max 1 slots,by omega,fun _ _ fits _ => by omega,
    [(0,slots)],(fun s w fits _ => ⟨0,slots,by simp,Nat.zero_le _,fits⟩),false,fun impossible => by contradiction⟩

def CacheOffers.empty (leaves : Vector (Leaf base) slots) : CacheOffers leaves :=
  ⟨fun _ _ => none,1,by decide,fun _ _ _ impossible => by contradiction,
    [],(fun _ _ _ impossible => by contradiction),true,fun _ _ _ _ impossible => by contradiction⟩

def CacheOffers.withEntry {leaves : Vector (Leaf base) slots} (offers : CacheOffers leaves)
    (start length : Nat) (candidate : Option (CacheOffer leaves start length)) : CacheOffers leaves :=
  let lookup (s w : Nat) :=
    if h : s = start ∧ w = length then h.1.symm ▸ h.2.symm ▸ candidate
    else offers s w
  let add := candidate.isSome && decide (start+length ≤ slots)
  let cap := if add then max offers.atomCap length else offers.atomCap
  let spans := if add then (start,start+length) :: offers.spans else offers.spans
  have staysListed (span : Nat × Nat) (listed : span ∈ offers.spans) : span ∈ spans := by
    unfold spans
    split
    · exact List.mem_cons_of_mem _ listed
    · exact listed
  ⟨lookup,cap,by have := offers.capPositive; dsimp [cap]; split <;> omega,
    (fun s w fits present => by
      change (lookup s w).isSome = true at present
      by_cases same : s = start ∧ w = length
      · obtain ⟨rfl,rfl⟩ := same
        have candidatePresent : candidate.isSome = true := by simpa [lookup] using present
        simpa [cap,add,candidatePresent,fits] using Nat.le_max_right offers.atomCap w
      · simp only [lookup,dif_neg same] at present
        have kept := offers.capSound s w fits present
        dsimp [cap]
        split <;> omega),
    spans,(fun s w fits present => by
      change (lookup s w).isSome = true at present
      by_cases same : s = start ∧ w = length
      · obtain ⟨rfl,rfl⟩ := same
        have candidatePresent : candidate.isSome = true := by simpa [lookup] using present
        exact ⟨s,s+w,by simp [spans,add,candidatePresent,fits],Nat.le_refl _,Nat.le_refl _⟩
      · simp only [lookup,dif_neg same] at present
        obtain ⟨a,b,listed,lo,hi⟩ := offers.listed s w fits present
        exact ⟨a,b,staysListed (a,b) listed,lo,hi⟩),
    offers.recordsExact,fun precise s w fits present => by
      change (lookup s w).isSome = true at present
      by_cases same : s = start ∧ w = length
      · obtain ⟨rfl,rfl⟩ := same
        have candidatePresent : candidate.isSome = true := by simpa [lookup] using present
        simp [spans,add,candidatePresent,fits]
      · simp only [lookup,dif_neg same] at present
        exact staysListed (s,s+w) (offers.exactListed precise s w fits present)⟩

structure Covered (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat)
    (start length : Nat) (price : Nat) where
  width : Nat
  plan : JoinPlan base width
  ordered : List.ofFn plan.ports.edge = spanEdges leaves start length
  bits : plan.matrixBits classify = price
  keys : ∀ key ∈ plan.probeKeys classify, ∃ s l r, start ≤ s ∧ s+l+r ≤ start+length ∧
    key ∈ spanKeys leaves classify s l r

private theorem covered_bridgeKeys {leaves : Vector (Leaf base) slots}
    (left : Covered leaves classify start l before) (right : Covered leaves classify (start+l) r after) :
    bridgeKeys classify left.plan.ports right.plan.ports = spanKeys leaves classify start l r := by
  have a := summarize_of_edges _ left.plan.ports left.ordered
  have b := summarize_of_edges _ right.plan.ports right.ordered
  simp only [bridgeKeys,spanKeys,OccurrencePorts.productProbeKeys,a,b]

/-- Turn a legal mixed cover into a compiled-leaf plan, without executing its joins. -/
def buildCovered {leaves : Vector (Leaf base) slots} (offers : CacheOffers leaves)
    (prices : MatrixPrices leaves classify) :
    {start length : Nat} → (tree : IntervalCover offers.available start length) → start+length ≤ slots →
    Covered leaves classify start length (tree.cost prices.price)
  | start, _, .leaf _, fits =>
    let i : Fin slots := ⟨start,by omega⟩
    let leaf := leaves.get i
    ⟨leaf.1,.leaf leaf.2,by
      have same := slice_leaf leaves i
      change slice leaves.toList start 1 = [leaf] at same
      simp only [ports,spanEdges,same,List.flatMap_cons,List.flatMap_nil,List.append_nil,OccurrenceBlock.edgeList,leaf],
      rfl,fun _ used => by simp [probeKeys] at used⟩
  | start, length, .cached _ hit, _ =>
    let selected := (offers start length).get hit
    ⟨selected.width,.leaf selected.block,selected.ordered,rfl,fun _ used => by simp [probeKeys] at used⟩
  | start, _, .join (left := l) (right := r) a b, fits =>
    let left := buildCovered offers prices a (by omega)
    let right := buildCovered offers prices b (by omega)
    ⟨left.width+right.width,left.plan.join right.plan,by
      rw [ports,OccurrencePorts.append_edgeList,left.ordered,right.ordered]
      simp only [spanEdges,slice_split,List.flatMap_append],
      by
        simp only [matrixBits,IntervalCover.cost,left.bits,right.bits,covered_bridgeKeys left right]
        rw [prices.exactPrice start l r (by omega)],
      fun key used => by
        simp only [probeKeys,List.mem_append,covered_bridgeKeys left right] at used
        rcases used with (fromLeft | fromRight) | crossing
        · obtain ⟨s,l',r',begin,endAt,seen⟩ := left.keys key fromLeft
          exact ⟨s,l',r',begin,by omega,seen⟩
        · obtain ⟨s,l',r',begin,endAt,seen⟩ := right.keys key fromRight
          exact ⟨s,l',r',by omega,by omega,seen⟩
        · exact ⟨start,l,r,Nat.le_refl _,by omega,crossing⟩⟩

structure MixedMinimum (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat)
    (offers : CacheOffers leaves) (prices : MatrixPrices leaves classify) where
  value : Nat
  result : Covered leaves classify 0 slots value
  minimal : ∀ other : IntervalCover offers.available 0 slots, value ≤ other.cost prices.price

/-- Allow cached leaves and ordinary splits in the same interval table. -/
def minimizeMixedWith (leaves : Vector (Leaf base) (slots+1)) (classify : Fin k → Nat)
    (offers : CacheOffers leaves) (prices : MatrixPrices leaves classify) : MixedMinimum leaves classify offers prices :=
  let best := IntervalCover.minimize (allowed := offers.available) prices.price
    (fun start length => inferInstanceAs (Decidable ((offers start length).isSome = true))) slots
  let built := buildCovered offers prices best.tree (by omega)
  ⟨best.value,best.exactCost ▸ built,best.minimal⟩

theorem MixedMinimum.compile_minimal {leaves : Vector (Leaf base) slots}
    {offers : CacheOffers leaves} {prices : MatrixPrices leaves classify}
    (minimum : MixedMinimum leaves classify offers prices) (other : IntervalCover offers.available 0 slots)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    (minimum.result.plan.compile stays memo).work.bridgeBits ≤
      ((buildCovered offers prices other (by omega)).plan.compile stays memo).work.bridgeBits := by
  let built := buildCovered offers prices other (by omega)
  change (minimum.result.plan.compile stays memo).work.bridgeBits ≤ (built.plan.compile stays memo).work.bridgeBits
  rw [(minimum.result.plan.compile stays memo).bits_exact,(built.plan.compile stays memo).bits_exact,
    minimum.result.bits,built.bits]
  exact minimum.minimal other

/-- All cold keys for the chosen cover can be forecast exactly after selection,
and they form a subset of any fine bracketing's keys. -/
theorem MixedMinimum.compile_reads_le {leaves : Vector (Leaf base) slots}
    {offers : CacheOffers leaves} {prices : MatrixPrices leaves classify}
    (minimum : MixedMinimum leaves classify offers prices) (fine : JoinPlan base n)
    (same : fine.inventory = leaves.toList) (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    (minimum.result.plan.compile stays memo).work.baseReads ≤ (fine.compile stays memo).work.baseReads := by
  have drops := memo.forecastReads_subset (minimum.result.plan.probeKeys classify) (fine.probeKeys classify) (by
    intro key used
    obtain ⟨s,l,r,_,_,listed⟩ := minimum.result.keys key used
    exact spanKeys_subset fine same classify s l r key listed)
  simp only [compile_reads,forecastReads_eq]
  omega

theorem MixedMinimum.compile_paths {leaves : Vector (Leaf base) slots}
    {offers : CacheOffers leaves} {prices : MatrixPrices leaves classify}
    (minimum : MixedMinimum leaves classify offers prices) (fine : JoinPlan base n)
    (same : fine.inventory = leaves.toList) (stays : base.PreservesClasses classify)
    (first second : BridgeMemo base) :
    ∃ width : minimum.result.width = n, ∀ i j : Fin minimum.result.width,
      (minimum.result.plan.compile stays first).block.closure.reaches i j =
        (fine.compile stays second).block.closure.reaches (i.cast width) (j.cast width) := by
  apply minimum.result.plan.compile_edge_paths fine _ stays first second
  rw [minimum.result.ordered,edges_inventory,same]
  simp only [spanEdges,slice,List.drop_zero,List.take_of_length_le (by simp : leaves.toList.length ≤ slots)]

structure PreparedMixed (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat)
    (offers : CacheOffers leaves) (baseline : JoinPlan base n) (memo : BridgeMemo base) where
  next : BridgeMemo base
  reads : Nat
  prices : MatrixPrices leaves classify
  minimum : MixedMinimum leaves classify offers prices
  budget : reads ≤ baseline.forecastReads classify memo
  covered : ∀ key ∈ minimum.result.plan.probeKeys classify, next.contains key = true

private def prepareMixedByPricing (leaves : Vector (Leaf base) (slots+1)) (classify : Fin k → Nat)
    (offers : CacheOffers leaves) (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList)
    (memo : BridgeMemo base) : PreparedMixed leaves classify offers baseline memo :=
  let footprint := baseline.footprint classify
  let warmed := memo.batch footprint.toList
  have known : ∀ key ∈ baseline.probeKeys classify, warmed.next.contains key = true := fun key used =>
    (warmed.membership key).mpr (.inr (Std.TreeSet.mem_toList.mpr ((baseline.mem_footprint classify key).mpr used)))
  let prices := matrixPricesCached leaves classify baseline same warmed.next known
  let chosen := minimizeMixedWith leaves classify offers prices
  ⟨warmed.next,warmed.reads,prices,chosen,by
    have exactReads := (memo.batch_reads_eq_forecast footprint.toList).trans
      (memo.forecastReads_congr _ _ (fun key => Std.TreeSet.mem_toList.trans (baseline.mem_footprint classify key)))
    exact Nat.le_of_eq (exactReads.trans (baseline.forecastReads_eq classify memo).symm),
    fun key used => by
      obtain ⟨s,l,r,_,_,listed⟩ := chosen.result.keys key used
      exact known key (spanKeys_subset baseline same classify s l r key listed)⟩

/-- If the whole request is cached, return it directly. Otherwise price all
splits from the bits needed by a fine bracketing. -/
def prepareMixed (leaves : Vector (Leaf base) (slots+1)) (classify : Fin k → Nat)
    (offers : CacheOffers leaves) (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList)
    (memo : BridgeMemo base) : PreparedMixed leaves classify offers baseline memo :=
  match offers 0 (slots+1) with
  | none => prepareMixedByPricing leaves classify offers baseline same memo
  | some root =>
    let prices : MatrixPrices leaves classify := ⟨fun start left right =>
      let groups := (spanKeys leaves classify start left right).countP (fun key => base.reaches key.1 key.2)
      groups*groups,fun _ _ _ _ => rfl⟩
    let entire : Covered leaves classify 0 (slots+1) 0 :=
      ⟨root.width,.leaf root.block,root.ordered,rfl,fun _ used => by simp [probeKeys] at used⟩
    ⟨memo,0,prices,⟨0,entire,fun _ => Nat.zero_le _⟩,Nat.zero_le _,fun _ used => by simp [entire,probeKeys] at used⟩

theorem prepareMixed_root {leaves : Vector (Leaf base) (slots+1)} {offers : CacheOffers leaves}
    (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList)
    (memo : BridgeMemo base) (root : CacheOffer leaves 0 (slots+1)) (hit : offers 0 (slots+1) = some root) :
    let out := prepareMixed leaves classify offers baseline same memo
    out.reads = 0 ∧ out.next = memo ∧ out.minimum.value = 0 := by
  dsimp only
  rw [prepareMixed,hit]
  exact ⟨rfl,rfl,rfl⟩

theorem PreparedMixed.compile_zero {leaves : Vector (Leaf base) slots}
    {offers : CacheOffers leaves} {baseline : JoinPlan base n} {memo : BridgeMemo base}
    (prepared : PreparedMixed leaves classify offers baseline memo) (stays : base.PreservesClasses classify) :
    (prepared.minimum.result.plan.compile stays prepared.next).work.baseReads = 0 := by
  rw [compile_reads,forecastReads_eq,SourceMemo.forecastReads_zero]
  exact prepared.covered

end JoinPlan
end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
