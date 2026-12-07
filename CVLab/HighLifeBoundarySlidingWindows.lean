import CVLab.HighLifeBoundaryIntervalForest

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

variable {k n start width moves : Nat}
variable {base : ClosedView k} {classify : Fin k → Nat}
variable {forest : OccurrenceForest base n}

/-- A run of windows of one width, starting at offsets `start` through `start+moves`.
Their common interval is compiled independently and may be shared by every window. -/
structure OccurrenceForest.OverlapPlan (forest : OccurrenceForest base n) (start width moves : Nat) where
  fits : start+width+moves ≤ n
  nonempty : moves < width
  core : AlignedBlock base forest.edges (start+moves) (width-moves)

structure OccurrenceForest.OverlapPreparation (forest : OccurrenceForest base n) (start width moves : Nat) where
  plan : forest.OverlapPlan start width moves
  next : BridgeMemo base
  cache : WindowJoinCache base forest.edges
  work : ForestWindowWork

/-- Pay for the common interval once, with the existing exact-window cache. -/
def OccurrenceForest.prepareOverlap (forest : OccurrenceForest base n) (start width moves : Nat)
    (fits : start+width+moves ≤ n) (nonempty : moves < width)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base)
    (cache : WindowJoinCache base forest.edges) : forest.OverlapPreparation start width moves :=
  let middle := forest.compileWindowCached (start+moves) (width-moves) (by omega) stays memo cache
  ⟨⟨fits,nonempty,middle.window.result.aligned⟩,middle.window.result.next,middle.cache,middle.window.result.work⟩

@[inline] private def retagSlice {original : List (Edge k)} {a b l r : Nat}
    (piece : AlignedBlock base original a l) (offset : a = b) (length : l = r) :
    AlignedBlock base original b r := by
  cases offset
  cases length
  exact piece

/-- Charge both fringe selections and outer joins separately from preparation of the core. -/
structure OccurrenceForest.OverlapWindow (forest : OccurrenceForest base n) (start width moves : Nat)
    (step : Fin (moves+1)) where
  aligned : AlignedBlock base forest.edges (start+step.val) width
  next : BridgeMemo base
  cache : WindowJoinCache base forest.edges
  leftWork : ForestWindowWork
  rightWork : ForestWindowWork
  outer : ForestWork
  outer_exact : outer.joins = (if step.val = moves then 0 else 1)+(if step.val = 0 then 0 else 1)

private structure LeftAndCore (forest : OccurrenceForest base n) (start width moves : Nat)
    (step : Fin (moves+1)) where
  aligned : AlignedBlock base forest.edges (start+step.val) ((moves-step.val)+(width-moves))
  next : BridgeMemo base
  cache : WindowJoinCache base forest.edges
  leftWork : ForestWindowWork
  outer : ForestWork
  outer_exact : outer.joins = if step.val = moves then 0 else 1

private def attachLeft (plan : forest.OverlapPlan start width moves) (step : Fin (moves+1))
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base)
    (cache : WindowJoinCache base forest.edges) : LeftAndCore forest start width moves step :=
  have shiftBound := step.isLt
  if empty : step.val = moves then
    ⟨retagSlice plan.core (by rw [empty]) (by omega),memo,cache,{},{},by simp [empty]⟩
  else
    have fits := plan.fits
    let head := forest.compileWindowCached (start+step.val) (moves-step.val) (by omega) stays memo cache
    let left := head.window.result.aligned
    let core := retagSlice plan.core (by omega : start+moves = (start+step.val)+(moves-step.val)) rfl
    let joined := left.block.join core.block stays head.window.result.next
    ⟨left.stitch core joined,joined.scan.next,head.cache,head.window.result.work,
      ⟨1,joined.scan.reads,joined.linkBits⟩,by simp [empty]⟩

/-- Join the common block to the two exact fringes of the requested window.
Empty fringes incur no forest lookup or bridge construction. -/
def OccurrenceForest.OverlapPlan.windowAt (plan : forest.OverlapPlan start width moves)
    (step : Fin (moves+1)) (stays : base.PreservesClasses classify)
    (memo : BridgeMemo base) (cache : WindowJoinCache base forest.edges) :
    forest.OverlapWindow start width moves step :=
  let first := attachLeft plan step stays memo cache
  have shiftBound := step.isLt
  have common := plan.nonempty
  if empty : step.val = 0 then
    ⟨retagSlice first.aligned rfl (by omega),first.next,first.cache,first.leftWork,{},first.outer,
      by rw [first.outer_exact]; simp [empty]⟩
  else
    have fits := plan.fits
    let tail := forest.compileWindowCached (start+width) step.val (by omega) stays first.next first.cache
    let right := retagSlice tail.window.result.aligned
      (by omega : start+width = (start+step.val)+((moves-step.val)+(width-moves))) rfl
    let joined := first.aligned.block.join right.block stays tail.window.result.next
    let assembled := first.aligned.stitch right joined
    ⟨retagSlice assembled rfl (by omega),joined.scan.next,tail.cache,first.leftWork,tail.window.result.work,
      ⟨first.outer.joins+1,first.outer.baseReads+joined.scan.reads,first.outer.bridgeBits+joined.linkBits⟩,
      by rw [first.outer_exact]; simp [empty]⟩

/-- The common interval contains precisely the positions present in every window of the run. -/
theorem OccurrenceForest.OverlapPlan.common_exact (_plan : forest.OverlapPlan start width moves) (i : Nat) :
    start+moves ≤ i ∧ i < start+width ↔
      ∀ step : Fin (moves+1), start+step.val ≤ i ∧ i < start+step.val+width := by
  constructor
  · intro member step
    have bound := step.isLt
    omega
  · intro all
    have right := all (Fin.last moves)
    have left := all ⟨0,by omega⟩
    exact ⟨right.1,left.2⟩

/-- Only the one or two nonempty fringes need new outer joins. -/
theorem OccurrenceForest.OverlapWindow.outer_le {step : Fin (moves+1)}
    (result : forest.OverlapWindow start width moves step) :
    result.outer.joins ≤ 2 := by
  rw [result.outer_exact]
  split <;> split <;> decide

private theorem sum_map_plus {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x+g x)).sum = (xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

/-- The full run makes two outer joins per shift in aggregate, including the
one-sided initial and final windows. Fringe selection costs are separate. -/
theorem OccurrenceForest.OverlapWindow.run_outer
    (windows : ∀ i : Fin (moves+1), forest.OverlapWindow start width moves i) :
    ((List.finRange (moves+1)).map (fun i => (windows i).outer.joins)).sum = 2*moves := by
  let left := fun i : Fin (moves+1) => if i.val = moves then 0 else 1
  let right := fun i : Fin (moves+1) => if i.val = 0 then 0 else 1
  have sum_snoc (xs : List Nat) (x : Nat) : (xs ++ [x]).sum = xs.sum+x := by
    induction xs with
    | nil => simp
    | cons a rest ih => simp [ih,Nat.add_assoc]
  have leftSum : ((List.finRange (moves+1)).map left).sum = moves := by
    rw [List.finRange_succ_last,List.map_append,List.map_cons,List.map_nil,sum_snoc,List.map_map]
    have ones : (List.finRange moves).map (left ∘ Fin.castSucc) =
        (List.finRange moves).map (fun _ => 1) := by
      apply List.map_congr_left
      intro i _
      simp [left,Function.comp_def,Nat.ne_of_lt i.isLt]
    simp [ones,left,List.map_const']
  have rightSum : ((List.finRange (moves+1)).map right).sum = moves := by
    rw [List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
    have ones : (List.finRange moves).map (right ∘ Fin.succ) =
        (List.finRange moves).map (fun _ => 1) := by
      apply List.map_congr_left
      intro i _
      simp [right,Function.comp_def]
    simp [ones,right,List.map_const']
  simp only [OverlapWindow.outer_exact]
  change ((List.finRange (moves+1)).map (fun i => left i+right i)).sum = _
  rw [sum_map_plus,leftSum,rightSum,Nat.two_mul]

/-- Reuse of a common subwindow yields the same reader as independent window compilation. -/
theorem OccurrenceForest.OverlapPlan.windowAt_exact (plan : forest.OverlapPlan start width moves)
    (step : Fin (moves+1)) (stays : base.PreservesClasses classify) (memo : BridgeMemo base)
    (cache : WindowJoinCache base forest.edges) :
    let direct := forest.compileWindow (start+step.val) width
      (by have fit := plan.fits; have bound := step.isLt; omega) stays memo
    (plan.windowAt step stays memo cache).aligned.block.closure.reaches =
      direct.result.aligned.block.closure.reaches :=
  (plan.windowAt step stays memo cache).aligned.sameRead _

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
