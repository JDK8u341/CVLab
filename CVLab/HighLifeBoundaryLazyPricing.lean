import CVLab.HighLifeBoundaryMixedJoin

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
namespace JoinPlan

variable {k n slots : Nat} {base : ClosedView k} {classify : Fin k → Nat}

/-- Two optimal tables sandwich the true minimum. The optimistic witness
is used to choose which unresolved physical key to read next. -/
structure MixedBounds (allowed : Nat → Nat → Prop) (price : Nat → Nat → Nat → Nat) (slots : Nat) where
  lower : Nat
  upper : Nat
  optimistic : IntervalCover allowed 0 slots
  conservative : IntervalCover allowed 0 slots
  lowerValid : ∀ other : IntervalCover allowed 0 slots, lower ≤ other.cost price
  upperValid : conservative.cost price ≤ upper

def mixedBounds {leaves : Vector (Leaf base) (slots+1)} (table : SpanProbeTable leaves classify)
    (prices : MatrixPrices leaves classify) (offers : CacheOffers leaves) (memo : BridgeMemo base) :
    MixedBounds offers.available prices.price (slots+1) :=
  let lower := table.price memo.cachedTrue
  let upper := table.price memo.cachedPossible
  let available (s l : Nat) := inferInstanceAs (Decidable ((offers s l).isSome = true))
  let optimistic := IntervalCover.minimize (allowed := offers.available) lower available slots
  let conservative := IntervalCover.minimize (allowed := offers.available) upper available slots
  have compare (s l r : Nat) (fits : s+l+r ≤ slots+1) :
      lower s l r ≤ prices.price s l r ∧ prices.price s l r ≤ upper s l r := by
    have first : (table.keys s l r).countP memo.cachedTrue ≤
        (table.keys s l r).countP (fun key => base.reaches key.1 key.2) :=
      List.countP_mono_left fun key _ hit => memo.cachedTrue_sound key hit
    have last : (table.keys s l r).countP (fun key => base.reaches key.1 key.2) ≤
        (table.keys s l r).countP memo.cachedPossible :=
      List.countP_mono_left fun key _ hit => memo.cachedPossible_complete key hit
    simp only [lower,upper,SpanProbeTable.price,prices.exactPrice s l r fits,← table.exactKeys s l r fits]
    exact ⟨Nat.mul_le_mul first first,Nat.mul_le_mul last last⟩
  ⟨optimistic.value,conservative.value,optimistic.tree,conservative.tree,
    fun other => Nat.le_trans (optimistic.minimal other)
      (other.cost_mono lower prices.price (by omega) (fun s l r bound => (compare s l r bound).1)),
    by
      rw [conservative.exactCost]
      exact conservative.tree.cost_mono prices.price upper (by omega) (fun s l r bound => (compare s l r bound).2)⟩

/-- Meeting bounds certify a minimum without querying any of the unknown bits. -/
def MixedBounds.finish {leaves : Vector (Leaf base) slots} {offers : CacheOffers leaves}
    {prices : MatrixPrices leaves classify} (bounds : MixedBounds offers.available prices.price slots)
    (closed : bounds.lower = bounds.upper) : MixedMinimum leaves classify offers prices :=
  let built := buildCovered offers prices bounds.conservative (by omega)
  have exactCost : bounds.conservative.cost prices.price = bounds.lower :=
    Nat.le_antisymm (closed ▸ bounds.upperValid) (bounds.lowerValid _)
  ⟨bounds.lower,exactCost ▸ built,bounds.lowerValid⟩

structure BoundedPricing (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat)
    (offers : CacheOffers leaves) (baseline : JoinPlan base n) (memo : BridgeMemo base) where
  prices : MatrixPrices leaves classify
  minimum : MixedMinimum leaves classify offers prices
  next : BridgeMemo base
  pricedReads : Nat
  remainingReads : Nat
  refinements : Nat
  fallback : Bool
  refinementReads : refinements ≤ pricedReads
  exactRemaining : remainingReads = minimum.result.plan.forecastReads classify next
  budget : pricedReads+remainingReads ≤ baseline.forecastReads classify memo

private theorem Covered.baselineKeys {leaves : Vector (Leaf base) slots} {s w value : Nat}
    (covered : Covered leaves classify s w value) (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList)
    (key : Edge k) (used : key ∈ covered.plan.probeKeys classify) : key ∈ baseline.probeKeys classify := by
  obtain ⟨a,l,r,_,_,member⟩ := covered.keys key used
  exact spanKeys_subset baseline same classify a l r key member

private def chooseCold (plan : JoinPlan base n) (classify : Fin k → Nat) (memo : BridgeMemo base) :
    Option {key : Edge k // key ∈ plan.probeKeys classify ∧ memo.contains key = false} :=
  let keys := (plan.footprint classify).toList
  match found : keys.find? (fun key => !(memo.contains key)) with
  | none => none
  | some key =>
    let member := List.mem_of_find?_eq_some found
    let cold := List.find?_some found
    some ⟨key,(plan.mem_footprint classify key).mp (Std.TreeSet.mem_toList.mp member),by
      cases hit : memo.contains key with
      | false => rfl
      | true => simp [hit] at cold⟩

private theorem oneKeyBudget (baseline : JoinPlan base n) (classify : Fin k → Nat)
    (memo : BridgeMemo base) (key : Edge k) (used : key ∈ baseline.probeKeys classify) :
    let probe := memo.batch [key]
    probe.reads + baseline.forecastReads classify probe.next = baseline.forecastReads classify memo := by
  have total := memo.batch_append_reads [key] (baseline.probeKeys classify)
  rw [SourceMemo.batch_reads_eq_forecast,SourceMemo.batch_reads_eq_forecast (memo.batch [key]).next] at total
  simp only [forecastReads_eq]
  rw [← total]
  exact memo.forecastReads_congr _ _ (fun other => by
    simp only [List.mem_append,List.mem_singleton]
    exact ⟨fun seen => seen.elim (fun h => h.symm ▸ used) id,Or.inr⟩)

private def fallbackPricing (leaves : Vector (Leaf base) (slots+1)) (classify : Fin k → Nat)
    (offers : CacheOffers leaves) (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList)
    (memo : BridgeMemo base) : BoundedPricing leaves classify offers baseline memo :=
  let prepared := prepareMixed leaves classify offers baseline same memo
  ⟨prepared.prices,prepared.minimum,prepared.next,prepared.reads,0,0,true,Nat.zero_le _,by
    rw [forecastReads_eq]
    exact ((prepared.next.forecastReads_zero _).mpr prepared.covered).symm,
    by simpa using prepared.budget⟩

private def finishedPricing {leaves : Vector (Leaf base) slots} {offers : CacheOffers leaves}
    (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList)
    (prices : MatrixPrices leaves classify) (minimum : MixedMinimum leaves classify offers prices)
    (memo : BridgeMemo base) : BoundedPricing leaves classify offers baseline memo :=
  ⟨prices,minimum,memo,0,minimum.result.plan.forecastReads classify memo,0,false,Nat.le_refl _,rfl,by
    rw [Nat.zero_add,forecastReads_eq,forecastReads_eq]
    have part := memo.forecastReads_subset (minimum.result.plan.probeKeys classify) (baseline.probeKeys classify)
      (minimum.result.baselineKeys baseline same)
    rw [part]
    exact Nat.le_add_right _ _⟩

private def addPricingRead {leaves : Vector (Leaf base) slots} {offers : CacheOffers leaves}
    {baseline : JoinPlan base n} {memo : BridgeMemo base} (key : Edge k) (used : key ∈ baseline.probeKeys classify)
    (cold : memo.contains key = false)
    (next : BoundedPricing leaves classify offers baseline (memo.batch [key]).next) :
    BoundedPricing leaves classify offers baseline memo :=
  ⟨next.prices,next.minimum,next.next,(memo.batch [key]).reads+next.pricedReads,next.remainingReads,
    next.refinements+1,next.fallback,by
      rw [memo.batch_reads_eq_forecast,memo.forecastReads_singleton,cold]
      simpa only [Bool.false_eq_true,if_false,Nat.one_add,Nat.add_one] using Nat.succ_le_succ next.refinementReads,
    next.exactRemaining,by
      rw [Nat.add_assoc,← oneKeyBudget baseline classify memo key used]
      exact Nat.add_le_add_left next.budget _⟩

private def refinePricing (leaves : Vector (Leaf base) (slots+1)) (classify : Fin k → Nat)
    (offers : CacheOffers leaves) (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList)
    (table : SpanProbeTable leaves classify) (prices : MatrixPrices leaves classify) :
    (fuel : Nat) → (memo : BridgeMemo base) → BoundedPricing leaves classify offers baseline memo
  | fuel, memo =>
    let bounds := mixedBounds table prices offers memo
    if closed : bounds.lower = bounds.upper then
      finishedPricing baseline same prices (bounds.finish closed) memo
    else
      match fuel with
      | 0 => fallbackPricing leaves classify offers baseline same memo
      | remaining+1 =>
        let candidate := buildCovered offers prices bounds.optimistic (by omega)
        match chooseCold candidate.plan classify memo with
        | none => fallbackPricing leaves classify offers baseline same memo
        | some selected =>
          let probe := memo.batch [selected.val]
          let next := refinePricing leaves classify offers baseline same table prices remaining probe.next
          addPricingRead selected.val (candidate.baselineKeys baseline same selected.val selected.property.1)
            selected.property.2 next
termination_by structural fuel _ => fuel

/-- Try to close the gap with at most the chosen number of single-key
refinements. The full-price fallback preserves optimality and the read budget. -/
def prepareBoundedMixed (leaves : Vector (Leaf base) (slots+1)) (classify : Fin k → Nat)
    (offers : CacheOffers leaves) (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList)
    (fuel : Nat) (memo : BridgeMemo base) : BoundedPricing leaves classify offers baseline memo :=
  if (offers 0 (slots+1)).isSome then
    { fallbackPricing leaves classify offers baseline same memo with fallback := false }
  else
    let table := spanProbeTable leaves classify
    let prices := table.exactPrices (fun key => base.reaches key.1 key.2) (fun _ _ _ _ _ _ => rfl)
    refinePricing leaves classify offers baseline same table prices fuel memo

theorem BoundedPricing.compile_budget {leaves : Vector (Leaf base) slots}
    {offers : CacheOffers leaves} {baseline : JoinPlan base n} {memo : BridgeMemo base}
    (prepared : BoundedPricing leaves classify offers baseline memo) (stays : base.PreservesClasses classify) :
    prepared.pricedReads + (prepared.minimum.result.plan.compile stays prepared.next).work.baseReads ≤
      (baseline.compile stays memo).work.baseReads := by
  simp only [compile_reads,← prepared.exactRemaining]
  exact prepared.budget

end JoinPlan
end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
