import CVLab.HighLifeBoundarySlidingWindows

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

variable {k n start width moves : Nat}
variable {base : ClosedView k} {classify : Fin k → Nat}
variable {forest : OccurrenceForest base n}

/-- Prices for the structural work of selecting and joining intervals.
A join price is supplied by the caller so that workloads may use different prices. -/
structure WindowPrices where
  rootVisit : Nat
  treeVisit : Nat
  join : Nat

def WindowGeometry.cost (shape : WindowGeometry) (prices : WindowPrices) : Nat :=
  shape.rootVisits*prices.rootVisit+shape.treeVisits*prices.treeVisit+shape.joins*prices.join

structure SlidingEstimate where
  direct : WindowGeometry
  shared : WindowGeometry

/-- Compute both structural estimates without building either candidate schedule. -/
def OccurrenceForest.slidingEstimate (forest : OccurrenceForest base n) (start width moves : Nat) :
    SlidingEstimate :=
  let shifts := List.finRange (moves+1)
  let direct := shifts.foldl (fun work i => work.add (forest.windowGeometry (start+i.val) width)) {}
  let core := forest.windowGeometry (start+moves) (width-moves)
  let fringes := shifts.foldl (fun work i =>
    (work.add (forest.windowGeometry (start+i.val) (moves-i.val))).add
      (forest.windowGeometry (start+width) i.val)) core
  ⟨direct,{ fringes with joins := fringes.joins+2*moves }⟩

/-- Use the common interval when it has strictly lower structural cost. -/
def SlidingEstimate.preferShared (estimate : SlidingEstimate) (prices : WindowPrices) : Bool :=
  decide (estimate.shared.cost prices < estimate.direct.cost prices)

def SlidingEstimate.chosenCost (estimate : SlidingEstimate) (prices : WindowPrices) : Nat :=
  if estimate.preferShared prices then estimate.shared.cost prices else estimate.direct.cost prices

theorem SlidingEstimate.chosenCost_eq_min (estimate : SlidingEstimate) (prices : WindowPrices) :
    estimate.chosenCost prices = min (estimate.direct.cost prices) (estimate.shared.cost prices) := by
  by_cases cheaper : estimate.shared.cost prices < estimate.direct.cost prices
  · simp [chosenCost,preferShared,cheaper,Nat.min_eq_right (Nat.le_of_lt cheaper)]
  · simp [chosenCost,preferShared,cheaper,Nat.min_eq_left (Nat.le_of_not_gt cheaper)]

/-- There is no compiled common interval in the direct alternative. -/
structure OccurrenceForest.SlidingPlan (forest : OccurrenceForest base n) (start width moves : Nat) where
  fits : start+width+moves ≤ n
  overlap : Option (forest.OverlapPlan start width moves)

structure OccurrenceForest.SlidingPreparation (forest : OccurrenceForest base n) (start width moves : Nat)
    (prices : WindowPrices) where
  plan : forest.SlidingPlan start width moves
  estimate : SlidingEstimate
  next : BridgeMemo base
  cache : WindowJoinCache base forest.edges
  work : ForestWindowWork
  chosen : plan.overlap.isSome = estimate.preferShared prices

/-- Run the structural comparison first; only a winning shared schedule compiles its common interval. -/
def OccurrenceForest.prepareSliding (forest : OccurrenceForest base n) (start width moves : Nat)
    (fits : start+width+moves ≤ n) (nonempty : moves < width) (prices : WindowPrices)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base)
    (cache : WindowJoinCache base forest.edges) : forest.SlidingPreparation start width moves prices :=
  let estimate := forest.slidingEstimate start width moves
  if h : estimate.preferShared prices then
    let shared := forest.prepareOverlap start width moves fits nonempty stays memo cache
    ⟨⟨fits,some shared.plan⟩,estimate,shared.next,shared.cache,shared.work,by simpa using h.symm⟩
  else
    ⟨⟨fits,none⟩,estimate,memo,cache,{},by simpa using h⟩

theorem OccurrenceForest.prepareSliding_estimate (forest : OccurrenceForest base n) (start width moves : Nat)
    (fits : start+width+moves ≤ n) (nonempty : moves < width) (prices : WindowPrices)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base)
    (cache : WindowJoinCache base forest.edges) :
    (forest.prepareSliding start width moves fits nonempty prices stays memo cache).estimate =
      forest.slidingEstimate start width moves := by
  simp only [prepareSliding]
  split <;> rfl

theorem OccurrenceForest.prepareSliding_direct (forest : OccurrenceForest base n) (start width moves : Nat)
    (fits : start+width+moves ≤ n) (nonempty : moves < width) (prices : WindowPrices)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base)
    (cache : WindowJoinCache base forest.edges)
    (direct : (forest.slidingEstimate start width moves).preferShared prices = false) :
    let scheduled := forest.prepareSliding start width moves fits nonempty prices stays memo cache
    scheduled.plan.overlap = none ∧ scheduled.work = {} ∧ scheduled.next = memo ∧ scheduled.cache = cache := by
  simp [prepareSliding,direct]

structure OccurrenceForest.ScheduledWindow (forest : OccurrenceForest base n) (offset width : Nat) where
  aligned : AlignedBlock base forest.edges offset width
  next : BridgeMemo base
  cache : WindowJoinCache base forest.edges
  work : WindowGeometry
  reads : Nat
  bridgeBits : Nat

abbrev OccurrenceForest.SlidingWindow (forest : OccurrenceForest base n) (start width moves : Nat)
    (shift : Fin (moves+1)) := forest.ScheduledWindow (start+shift.val) width

/-- Both scheduling choices return a certified reader for the same original span. -/
def OccurrenceForest.SlidingPlan.windowAt (plan : forest.SlidingPlan start width moves)
    (shift : Fin (moves+1)) (stays : base.PreservesClasses classify)
    (memo : BridgeMemo base) (cache : WindowJoinCache base forest.edges) :
    forest.SlidingWindow start width moves shift :=
  match plan.overlap with
  | none =>
    let direct := forest.compileWindowCached (start+shift.val) width
      (by have bound := plan.fits; have slot := shift.isLt; omega) stays memo cache
    let result := direct.window.result
    ⟨result.aligned,result.next,direct.cache,result.work.geometry,result.work.baseReads,result.work.bridgeBits⟩
  | some shared =>
    let result := shared.windowAt shift stays memo cache
    let fringes := result.leftWork.geometry.add result.rightWork.geometry
    ⟨result.aligned,result.next,result.cache,{ fringes with joins := fringes.joins+result.outer.joins },
      result.leftWork.baseReads+result.rightWork.baseReads+result.outer.baseReads,
      result.leftWork.bridgeBits+result.rightWork.bridgeBits+result.outer.bridgeBits⟩

theorem OccurrenceForest.SlidingPlan.windowAt_exact (plan : forest.SlidingPlan start width moves)
    (shift : Fin (moves+1)) (stays : base.PreservesClasses classify)
    (memo : BridgeMemo base) (cache : WindowJoinCache base forest.edges) :
    let direct := forest.compileWindow (start+shift.val) width
      (by have bound := plan.fits; have slot := shift.isLt; omega) stays memo
    (plan.windowAt shift stays memo cache).aligned.block.closure.reaches = direct.result.aligned.block.closure.reaches :=
  (plan.windowAt shift stays memo cache).aligned.sameRead _

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
