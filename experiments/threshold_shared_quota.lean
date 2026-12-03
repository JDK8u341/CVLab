import CVLab.ThresholdPieceCompatibility

open CVLab CVLab.ThresholdSeamClosure
open CVLab.ThresholdSeamClosure.GroupBudget
open CVLab.ThresholdSeamClosure.EndpointSignatures (supported portName denseRoot denseRoot_closed)
open CVLab.IndependentChainConditionalBudget (Port Layout)
open CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

private abbrev smallWidths : Fin 2 → Nat := fun _ => 9

private def examples : List (Seam smallWidths) :=
  [⟨0,3,1,2⟩,⟨0,6,0,1⟩,⟨1,5,1,2⟩,⟨1,2,0,3⟩,⟨1,7,0,7⟩,⟨0,8,1,5⟩]

private def intervals (seams : List (Seam smallWidths)) : List (FixedEnds smallWidths) :=
  (List.finRange 2).flatMap fun i =>
    (supported seams [] i).attach.filterMap fun entry =>
      let r := entry.val
      if fits : r.lo+2 < r.hi then
        some ⟨i,r,(EndpointSignatures.supported_range seams [] entry.property).2,r.lo,r.hi-2,
          ⟨Nat.le_refl _,by omega⟩,⟨by omega,by omega⟩,by omega⟩
      else none

private def small : IO Unit := do
  let layout := Layout.build smallWidths
  let ports := List.finRange layout.size
  let mut denseCases := 0
  let mut cases := 0
  let mut largestFamily := 0
  for mask in [:2^examples.length] do
    let seams := examples.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
    let items := intervals seams
    let outer : List (Port smallWidths) := [⟨0,8⟩]
    if items.length < 3 || !SharedQuota.valid seams items outer then continue
    largestFamily := max largestFamily items.length
    let root := denseRoot seams layout
    let choices := items.foldr (fun s acc =>
      (List.range s.capacity).flatMap (fun n => acc.map (fun tail => (n+1)::tail))) [[]]
    let mut dense := []
    for qs in choices do
      let reads := (SharedQuota.groups items qs).flatMap Group.markers ++ outer
      let ids := reads.filterMap fun p => ports.find? fun i => layout.name i == portName p
      unless ids.length == reads.length do throw (IO.userError "the dense reference lost a read")
      let reference := (root.widthCertificate (denseRoot_closed seams layout) ids).val.chains.length
      dense := (qs,reference)::dense
      denseCases := denseCases+1
    for budget in [:(items.map FixedEnds.capacity).sum+2] do
      let funded := dense.filter fun c => c.1.sum ≤ budget
      let expected := (LeastScore.select funded).map Prod.snd
      let result := SharedQuota.optimize seams items outer budget
      unless result.map SharedQuota.Optimum.width == expected do
        throw (IO.userError s!"shared allocation differed at mask {mask} and budget {budget}")
      if let some best := result then
        unless funded.contains (best.quotas,best.width) do
          throw (IO.userError "returned a quota vector with a wrong dense score or budget")
      for target in [0,1,3,7] do
        let some trial := SharedQuota.search seams items outer budget target
          | throw (IO.userError "rejected an admitted family")
        unless trial.point.isSome == (funded.any fun c => c.2 ≤ target) &&
            trial.calls ≤ 2*trial.visited do
          throw (IO.userError s!"incorrect feasibility or counters at mask {mask}, budget {budget}, target {target}")
        if let some qs := trial.point then
          unless funded.any (fun c => c.1 == qs && c.2 ≤ target) do
            throw (IO.userError "returned an invalid witness")
      cases := cases+1
  unless cases > 0 do throw (IO.userError "no admitted three-group family in the dense reference")
  IO.println s!"Dense comparison: {denseCases} allocations and {cases} budgets, up to {largestFamily} groups."

private abbrev physicalWidths : Fin 3 → Nat := fun _ => 3

private def physicalEnds (lane : Fin 3) : FixedEnds physicalWidths :=
  ⟨lane,⟨0,4⟩,Nat.le_refl _,0,2,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩

private def worstSecond {n : Nat} (ports : List (Fin n)) (rows : List (Vector Bool n))
    (first : List (Fin n)) : Nat :=
  let unread := ports.filter fun p => !first.contains p
  let keys := (List.range (2^unread.length)).map fun bits =>
    unread.zipIdx.filterMap fun (p,i) => if bits.testBit i then some p else none
  let answers := (rows.map fun row => first.map row.get).eraseDups
  answers.foldl (fun largest answer =>
    let fiber := rows.filter fun row => first.map row.get == answer
    let needed := keys.foldl (fun least key =>
      if key.length < least && (fiber.map (fun row => key.map row.get)).eraseDups.length == fiber.length
      then key.length else least) ports.length
    max largest needed) 0

private def physical : IO Unit := do
  let layout := Layout.build physicalWidths
  let items := (List.finRange 3).map physicalEnds
  let ports := List.finRange layout.size
  let chosen := SharedQuota.optimize [] items [] 4
  let some best := chosen | throw (IO.userError "no physical budget")
  for rule in [life,highLife] do
    let mut rows : List (Vector Bool layout.size) := []
    for x in List.finRange 4 do
      for y in List.finRange 4 do
        for z in List.finRange 4 do
          let t : IndependentGliderQueries.Thresholds physicalWidths := fun lane =>
            if lane.val == 0 then x else if lane.val == 1 then y else z
          let evolved := evolve rule 3 ((IndependentGliderQueries.grid physicalWidths t).decode 0)
          rows := (Vector.ofFn fun i =>
            let name := layout.name i
            evolved (Glider.marker 3 name.1.val name.2))::rows
    let worst := fun qs =>
      let read := (SharedQuota.groups items qs).flatMap Group.markers
      let first := read.filterMap fun p => ports.find? fun i => layout.name i == portName p
      worstSecond ports rows first
    let minimum := [[1,1,1],[2,1,1],[1,2,1],[1,1,2]].foldl (fun a qs => min a (worst qs)) layout.size
    unless worst best.quotas == best.width && best.width == minimum && minimum == 2 do
      throw (IO.userError "the optimum differed from directly simulated physical markers")
  IO.println "All four admissible allocations checked against directly evolved generation-three markers in Life and HighLife."

private abbrev huge : Nat := 2^128
private abbrev wideWidths : Fin 3 → Nat := fun _ => huge+1

private def wideEnds (lane : Fin 3) : FixedEnds wideWidths :=
  ⟨lane,⟨0,huge+2⟩,Nat.le_refl _,0,huge,
    ⟨Nat.zero_le _,by decide⟩,⟨Nat.zero_le _,by decide⟩,by decide⟩

private def wide : IO Unit := do
  let items := (List.finRange 3).map wideEnds
  let target := 2*(huge-1)+(huge-1)/2
  let some cut := SharedQuota.search [] items [] 6 0
    | throw (IO.userError "rejected a valid wide family")
  let some hit := SharedQuota.search [] items [] 4 target
    | throw (IO.userError "rejected a valid wide target")
  let some best := SharedQuota.optimize [] items [] 4
    | throw (IO.userError "missed the wide minimax optimum")
  unless cut.point.isNone && cut.visited == 1 && cut.calls == 1 && cut.optimisticCuts == 1 &&
      hit.point.isSome && hit.visited ≤ 7 && best.width == target &&
      best.quotas.sum == 4 && best.quotas.count 2 == 1 do
    throw (IO.userError "failed to prune or solve the wide quota problem")
  unless (SharedQuota.search [] [wideEnds 0,wideEnds 0] [] 4 target).isNone do
    throw (IO.userError "admitted overlapping groups")
  IO.println s!"Three spans of 2^128: infeasible target pruned in {cut.calls} width call; feasible target used {hit.calls} width calls over {hit.visited} boxes."
  IO.println s!"Minimax used {best.comparisons} target comparisons and returned quotas {best.quotas}."

private def plateau : IO Unit := do
  let lo := huge/2
  let hi := huge-1
  let band : QuotaBoxSearch.Band := ⟨huge-1,lo,hi,by decide,by decide⟩
  let result := QuotaBoxSearch.solve (fun qs => (qs.map ((huge-1)/·)).sum) (3*hi) 3 [band,band,band]
  unless result.point == some [lo,lo,lo] && result.calls == 1 && result.visited == 1 do
    throw (IO.userError "expanded a constant quotient box")
  IO.println s!"One width call resolved a plateau of {(hi-lo+1)^3} quota vectors."

private theorem equal_of_ordered_sums (x y : List Nat) (order : QuotaBoxSearch.Le x y)
    (same : x.sum = y.sum) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons _ _ => exact False.elim order
  | cons a xs ih =>
    cases y with
    | nil => exact False.elim order
    | cons b ys =>
      have head : a ≤ b := order.1
      have tail := QuotaBoxSearch.sum_le _ _ order.2
      simp only [List.sum_cons] at same
      have headEq : a = b := by omega
      have tailEq : xs.sum = ys.sum := by omega
      rw [headEq,ih ys order.2 tailEq]

/-- An optimistic cut in the affine example covers at most one saturated quota vector. -/
private theorem saturated_cut_unique (limits : QuotaBoxSearch.Box) (budget : Nat) (x y : List Nat)
    (upper : (QuotaBoxSearch.highs limits).sum ≤ budget)
    (xFits : QuotaBoxSearch.Contains limits x) (yFits : QuotaBoxSearch.Contains limits y)
    (xSum : x.sum = budget) (ySum : y.sum = budget) : x = y := by
  have pinned (qs : List Nat) (fits : QuotaBoxSearch.Contains limits qs) (total : qs.sum = budget) :
      qs = QuotaBoxSearch.highs limits := by
    have before := QuotaBoxSearch.upper limits qs fits
    have bound := QuotaBoxSearch.sum_le _ _ before
    exact equal_of_ordered_sums _ _ before (by omega)
  exact (pinned x xFits xSum).trans (pinned y yFits ySum).symm

private abbrev center : Nat := 512
private abbrev spanSize : Nat := center*center+1
private abbrev closeWidths : Fin 3 → Nat := fun _ => spanSize+1

private def closeEnds (lane : Fin 3) : FixedEnds closeWidths :=
  ⟨lane,⟨0,spanSize+2⟩,Nat.le_refl _,0,spanSize,
    ⟨Nat.zero_le _,by decide⟩,⟨Nat.zero_le _,by decide⟩,by decide⟩

private def difficult : IO Unit := do
  let radius := 16
  let band : QuotaBoxSearch.Band := ⟨center*center,center,center+radius,by decide,Nat.le_add_right ..⟩
  let limits := [band,band,band]
  let budget := 3*center+radius
  let target := 3*center-radius-1
  let items := (List.finRange 3).map closeEnds
  let physical := QuotaBoxSearch.solve (SharedQuota.cost [] items []) budget target limits
  let additive := QuotaBoxSearch.solve (fun qs => (qs.map ((center*center)/·)).sum) budget target limits
  unless physical.point.isNone && additive.point.isNone && physical.calls == additive.calls &&
      physical.visited == additive.visited && physical.optimisticCuts ≥ 153 do
    throw (IO.userError "the tight shared budget did not follow the independent sum example")
  let some .jointCut := JointQuota.search [] items [] [center,center,center] budget target
    | throw (IO.userError "the certified joint bound failed on the physical instance")
  IO.println s!"A tight three-group budget within short quotient intervals used {physical.calls} width calls over {physical.visited} boxes, including {physical.optimisticCuts} optimistic cuts."
  IO.println "The certified joint lower bound rejected the entire physical quota domain before any width call."

private abbrev coupledWidths : Fin 2 → Nat := fun _ => 7

private def lowEnds (lane : Fin 2) : FixedEnds coupledWidths :=
  ⟨lane,⟨0,4⟩,by change 4 ≤ 8; decide,0,2,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩

private def highEnds (lane : Fin 2) : FixedEnds coupledWidths :=
  ⟨lane,⟨4,8⟩,Nat.le_refl _,4,6,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩

private def coupled : IO Unit := do
  let seams : List (Seam coupledWidths) := [⟨0,3,1,3⟩]
  let firstOuter : List (Port coupledWidths) := [⟨0,3⟩,⟨0,4⟩,⟨0,5⟩,⟨0,6⟩]
  let compatible := [lowEnds 0,lowEnds 1]
  let compatibleOuter : List (Port coupledWidths) := firstOuter ++ [⟨1,3⟩,⟨1,4⟩,⟨1,5⟩,⟨1,6⟩]
  let competing := [lowEnds 0,highEnds 1]
  let competingOuter : List (Port coupledWidths) := firstOuter ++ [⟨1,0⟩,⟨1,1⟩,⟨1,2⟩,⟨1,3⟩]
  let layout := Layout.build coupledWidths
  let root := denseRoot seams layout
  let ports := List.finRange layout.size
  let addresses := fun items outer => do
    let reads := (SharedQuota.groups items [1,1]).flatMap Group.markers ++ outer
    let ids := reads.filterMap fun p => ports.find? fun i => layout.name i == portName p
    unless ids.length == reads.length do throw (IO.userError "coupled dense reference lost a read")
    return ids
  let yesReads ← addresses compatible compatibleOuter
  let noReads ← addresses competing competingOuter
  let reference := fun ids => (root.widthCertificate (denseRoot_closed seams layout) ids).val.chains.length
  unless reference yesReads == 2 && reference noReads == 1 do
    throw (IO.userError "wrong dense cost for the shared and competing cases")
  for rule in [life,highLife] do
    let mut rows : List (Vector Bool layout.size) := []
    for x in List.finRange 8 do
      for y in List.finRange 8 do
        if x.val > 3 || y.val ≤ 3 then
          let t : IndependentGliderQueries.Thresholds coupledWidths := Fin.cases x (fun _ => y)
          let evolved := evolve rule 3 ((IndependentGliderQueries.grid coupledWidths t).decode 0)
          rows := (Vector.ofFn fun i =>
            let name := layout.name i
            evolved (Glider.marker 3 name.1.val name.2))::rows
    unless worstSecond ports rows yesReads == 2 && worstSecond ports rows noReads == 1 do
      throw (IO.userError "the coupled widths differed on directly simulated markers")
  unless (JointQuota.complete seams compatible).isSome && (JointQuota.complete seams competing).isNone &&
      (JointQuota.complete seams [lowEnds 0]).isSome && (JointQuota.complete seams [highEnds 1]).isSome do
    throw (IO.userError "the common-witness test did not distinguish individual and joint feasibility")
  let some (upper,lower) := PieceCompatibility.conflict seams competing
    | throw (IO.userError "failed to identify the conflicting endpoints")
  unless upper.lane == 0 && lower.lane == 1 && (PieceCompatibility.conflict seams compatible).isNone do
    throw (IO.userError "reported a conflict in the wrong direction")
  let some .jointCut := JointQuota.search seams compatible compatibleOuter [1,1] 2 1
    | throw (IO.userError "the joint certificate failed in the presence of a seam")
  let some (.searched kept) := JointQuota.search seams competing competingOuter [1,1] 2 1
    | throw (IO.userError "individual support incorrectly authorized a joint cut")
  let some (.searched invalidAnchors) := JointQuota.search seams compatible compatibleOuter [5,5] 2 2
    | throw (IO.userError "invalid accelerators did not fall back to the exact search")
  unless kept.point == some [1,1] && invalidAnchors.point == some [1,1] do
    throw (IO.userError "fallback failed to recover a feasible quota")
  IO.println "One seam gave different joint widths on compatible and competing pieces, checked after three generations in Life and HighLife."

private abbrev graphWidths : Fin 3 → Nat := fun _ => 5

private def smallBlock (lane : Fin 3) (upper : Bool) : FixedEnds graphWidths :=
  if upper then
    ⟨lane,⟨3,6⟩,Nat.le_refl _,3,4,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩
  else
    ⟨lane,⟨0,3⟩,by change 3 ≤ 6; decide,0,1,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩

private def assignments : List (IndependentGliderQueries.Thresholds graphWidths) :=
  (List.finRange 6).flatMap fun x => (List.finRange 6).flatMap fun y =>
    (List.finRange 6).map fun z lane => if lane.val == 0 then x else if lane.val == 1 then y else z

private def conflicts : IO Unit := do
  let edges : List (Seam graphWidths) :=
    [⟨0,2,1,2⟩,⟨1,2,0,2⟩,⟨1,2,2,2⟩,⟨2,2,1,2⟩,⟨2,2,0,2⟩,⟨0,2,2,2⟩]
  let mut rejected := 0
  for mask in [:2^edges.length] do
    let seams := edges.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
    let legal := assignments.filter fun t =>
      seams.all fun e => (t e.src).val > e.trigger.val || (t e.dst).val ≤ e.target.val
    let common := fun (items : List (FixedEnds graphWidths)) => legal.any fun t =>
      items.all fun a => a.piece.lo ≤ (t a.lane).val && (t a.lane).val < a.piece.hi
    for choices in [:8] do
      let items := (List.finRange 3).map fun i => smallBlock i (choices.testBit i.val)
      unless (JointQuota.complete seams items).isSome == common items do
        throw (IO.userError "bounded closure disagreed with explicit threshold assignments")
      match PieceCompatibility.conflict seams items with
      | none =>
        unless common items do throw (IO.userError "missed a conflicting pair")
      | some (a,b) =>
        unless !common [a,b] && !common items do
          throw (IO.userError "returned a feasible pair as a conflict")
        rejected := rejected+1
  IO.println s!"Compared 512 three-lane joint tests with explicit assignments; {rejected} returned a conflicting pair."

private def largeBlock (n : Nat) (lane : Fin 3) : FixedEnds (fun _ : Fin 3 => n*n+2) :=
  ⟨lane,⟨0,n*n+3⟩,by simp [Nat.add_assoc],0,n*n+1,
    ⟨Nat.zero_le _,by change 1 < n*n+3; omega⟩,
    ⟨Nat.zero_le _,by change n*n+1+1 < n*n+3; omega⟩,by omega⟩

private def largeCut : IO Unit := do
  let n := 2^120
  let r := 2^60-1
  let items := (List.finRange 3).map (largeBlock n)
  let some .jointCut := JointQuota.search [] items [] [n,n,n] (3*n+r) (3*n-r-1)
    | throw (IO.userError "the bit-length test did not use the certified cut")
  IO.println "Three spans of 2^240+1 with a tight 120-bit quota scale were rejected without a width call."

def main : IO Unit := do
  small
  physical
  wide
  plateau
  difficult
  coupled
  conflicts
  largeCut
