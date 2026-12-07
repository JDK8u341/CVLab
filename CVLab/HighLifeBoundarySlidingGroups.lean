import CVLab.HighLifeBoundarySlidingCosts

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

variable {k n start width requests : Nat}
variable {base : ClosedView k} {classify : Fin k → Nat}
variable {forest : OccurrenceForest base n}

/-- Program only over the request coordinates and the forest ranks. -/
def OccurrenceForest.partitionSliding (forest : OccurrenceForest base n) (start width requests : Nat)
    (positive : 0 < width) (prices : WindowPrices) :
    SlidingPartition.Minimum width (forest.slidingGroupPrice start width requests prices) requests :=
  SlidingPartition.minimizeWith width positive (forest.slidingGroupPrice start width requests prices) requests
    (forest.slidingPriceSource start width requests prices)

/-- Reusing geometry counts preserves the exact optimum and the chosen partition. -/
theorem OccurrenceForest.partitionSliding_eq_independentPrices (forest : OccurrenceForest base n)
    (start width requests : Nat) (positive : 0 < width) (prices : WindowPrices) :
    forest.partitionSliding start width requests positive prices =
      SlidingPartition.minimize width positive (forest.slidingGroupPrice start width requests prices) requests := by
  apply SlidingPartition.minimizeWith_eq_minimize

/-- A consecutive list of compiled plans. The indices track exactly the
offset of each group and the number of window requests it covers. -/
inductive OccurrenceForest.GroupedPlan (forest : OccurrenceForest base n) (width : Nat) : Nat → Nat → Type
  | done {start : Nat} : forest.GroupedPlan width start 0
  | take {start remaining : Nat} (moves : Fin (remaining+1)) (head : forest.SlidingPlan start width moves.val)
      (tail : forest.GroupedPlan width (start+moves.val+1) (remaining-moves.val)) :
      forest.GroupedPlan width start (remaining+1)

def OccurrenceForest.GroupedPlan.groups :
    {start requests : Nat} → forest.GroupedPlan width start requests → List Nat
  | _, _, .done => []
  | _, _, .take moves _ tail => (moves.val+1) :: tail.groups

def OccurrenceForest.GroupedPlan.modelCost (prices : WindowPrices) :
    {start requests : Nat} → forest.GroupedPlan width start requests → Nat
  | _, _, .done => 0
  | start, _, .take moves head tail =>
    let estimate := forest.slidingEstimate start width moves.val
    let work := if head.overlap.isSome then estimate.shared else estimate.direct
    work.cost prices + tail.modelCost prices

structure OccurrenceForest.CompiledGroups (forest : OccurrenceForest base n) (start : Nat) (prices : WindowPrices)
    (partition : SlidingPartition width requests) where
  plan : forest.GroupedPlan width start requests
  next : BridgeMemo base
  cache : WindowJoinCache base forest.edges
  work : WindowGeometry
  reads : Nat
  bridgeBits : Nat
  groups_exact : plan.groups = partition.groups
  cost_exact : plan.modelCost prices = partition.cost (forest.slidingGroupPrice start width requests prices)

/-- Compile only the groups of the chosen partition and carry the persistent
caches forward. Every chosen common interval is compiled once. -/
def OccurrenceForest.compileSlidingGroups (forest : OccurrenceForest base n) (prices : WindowPrices)
    (stays : base.PreservesClasses classify) :
    {start requests : Nat} → (partition : SlidingPartition width requests) →
    start+width+requests ≤ n+1 → BridgeMemo base → WindowJoinCache base forest.edges →
    forest.CompiledGroups start prices partition
  | _, _, .done, _, memo, cache => ⟨.done,memo,cache,{},0,0,rfl,rfl⟩
  | start, remaining+1, .take moves bounded tail, fits, memo, cache =>
    have valid := moves.isLt
    let head := forest.prepareSliding start width moves.val (by omega) bounded prices stays memo cache
    let rest := forest.compileSlidingGroups prices stays (start := start+moves.val+1) tail (by omega)
      head.next head.cache
    ⟨.take moves head.plan rest.plan,rest.next,rest.cache,head.work.geometry.add rest.work,
      head.work.baseReads+rest.reads,head.work.bridgeBits+rest.bridgeBits,by
        simp only [GroupedPlan.groups,SlidingPartition.groups,rest.groups_exact],by
        have tailCosts := tail.cost_congr
          (forest.slidingGroupPrice (start+moves.val+1) width (remaining-moves.val) prices)
          (forest.slidingGroupPrice start width (remaining+1) prices) (by
            intro left bound shifts
            have offset : (start+moves.val+1)+(remaining-moves.val-left) = start+(remaining+1-left) := by omega
            simp only [slidingGroupPrice,offset])
        simp only [GroupedPlan.modelCost,SlidingPartition.cost,head.chosen,rest.cost_exact,tailCosts]
        have same := forest.prepareSliding_estimate start width moves.val (by omega) bounded prices stays memo cache
        change head.estimate = _ at same
        simp only [same,slidingGroupPrice,Nat.sub_self,Nat.add_zero,SlidingEstimate.chosenCost]
        split <;> rfl⟩
termination_by structural _ _ partition => partition

/-- Prepare the minimum-cost partition from the stated model, then compile only
its plans. A span may cover more windows than fit in one common interval. -/
def OccurrenceForest.prepareSlidingGroups (forest : OccurrenceForest base n) (start width requests : Nat)
    (positive : 0 < width) (fits : start+width+requests ≤ n+1) (prices : WindowPrices)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) (cache : WindowJoinCache base forest.edges) :
    (optimum : SlidingPartition.Minimum width (forest.slidingGroupPrice start width requests prices) requests) ×
      forest.CompiledGroups start prices optimum.partition :=
  let optimum := forest.partitionSliding start width requests positive prices
  ⟨optimum,forest.compileSlidingGroups prices stays optimum.partition fits memo cache⟩

/-- Route a global shift to exactly one compiled group. The result retains its global ordinal. -/
def OccurrenceForest.GroupedPlan.windowAt (stays : base.PreservesClasses classify) :
    {start requests : Nat} → forest.GroupedPlan width start requests → (shift : Fin requests) →
    BridgeMemo base → WindowJoinCache base forest.edges → forest.ScheduledWindow (start+shift.val) width
  | _, _, .done, shift, _, _ => shift.elim0
  | start, remaining+1, .take moves head tail, shift, memo, cache =>
    if first : shift.val < moves.val+1 then
      head.windowAt ⟨shift.val,first⟩ stays memo cache
    else
      have inside : shift.val-(moves.val+1) < remaining-moves.val := by
        have slot := shift.isLt
        have bound := moves.isLt
        omega
      let relative := shift.val-(moves.val+1)
      let found := OccurrenceForest.GroupedPlan.windowAt stays tail ⟨relative,inside⟩ memo cache
      have offset : (start+moves.val+1)+relative = start+shift.val := by dsimp [relative]; omega
      cast (congrArg (forest.ScheduledWindow · width) offset) found
termination_by structural _ _ plan => plan

theorem OccurrenceForest.GroupedPlan.windowAt_exact (plan : forest.GroupedPlan width start requests)
    (shift : Fin requests) (fits : start+width+requests ≤ n+1) (stays : base.PreservesClasses classify)
    (memo : BridgeMemo base) (cache : WindowJoinCache base forest.edges) :
    let direct := forest.compileWindow (start+shift.val) width (by have slot := shift.isLt; omega) stays memo
    (plan.windowAt stays shift memo cache).aligned.block.closure.reaches =
      direct.result.aligned.block.closure.reaches :=
  (plan.windowAt stays shift memo cache).aligned.sameRead _

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
