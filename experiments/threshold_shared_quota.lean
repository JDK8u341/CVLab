import CVLab.ThresholdCoveredWidth
import CVLab.ThresholdCutNetwork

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
      let complete := ports.all fun i =>
        let p := layout.port i
        outer.any (fun q => portName p == portName q) ||
          items.any (fun a => p.1 == a.lane && a.first ≤ p.2.val && p.2.val ≤ a.last)
      unless CoveredWidth.solve seams items outer qs == (if complete then some reference else none) do
        throw (IO.userError "coverage detection disagreed with the explicit port list")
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

private def atLeastQuotaWidth {m : Nat} {widths : Fin m → Nat} (seams : List (Seam widths))
    (items : List (FixedEnds widths)) (outer : List (Port widths)) : Option Nat :=
  let domain := SharedQuota.box items
  if checked : SharedQuota.valid seams items outer then
    some (PieceAntichain.interiorWidth seams items outer (QuotaBoxSearch.lows domain) (QuotaBoxSearch.lows_in domain) checked)
  else none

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
  unless atLeastQuotaWidth seams compatible compatibleOuter == some 2 &&
      atLeastQuotaWidth seams competing competingOuter == some 1 do
    throw (IO.userError "interior antichain did not compute the covered widths")
  for q in [[1,1],[2,1],[1,2],[2,2]] do
    unless CoveredWidth.solve seams compatible compatibleOuter q == some (SharedQuota.cost seams compatible compatibleOuter q) &&
        CoveredWidth.solve seams competing competingOuter q == some (SharedQuota.cost seams competing competingOuter q) do
      throw (IO.userError "the covered-width solver disagreed at an admissible quota")
  unless CoveredWidth.solve seams compatible (compatibleOuter++compatibleOuter) [1,1] == some 2 &&
      (CoveredWidth.solve seams compatible compatibleOuter [0,1]).isNone &&
      (CoveredWidth.solve seams compatible compatibleOuter [1]).isNone &&
      (CoveredWidth.solve seams compatible compatibleOuter.tail [1,1]).isNone do
    throw (IO.userError "coverage, duplicate-read, or quota validation failed")
  let reference := fun ids => (root.widthCertificate (denseRoot_closed seams layout) ids).val.chains.length
  unless reference yesReads == 2 && reference noReads == 1 do
    throw (IO.userError "wrong dense cost for the shared and competing cases")
  let quota := QuotaBoxSearch.lows (SharedQuota.box competing)
  unless quota == [1,1] do throw (IO.userError "the physical seam test expects the coarsest quota of one per group")
  let prizes := ThresholdCuts.quotaPrizes competing quota (QuotaBoxSearch.lows_in (SharedQuota.box competing))
  let edited := ThresholdCuts.prepareEditableHistory seams prizes
  let some relaxed := edited.eraseAt 0 | throw (IO.userError "the original competing seam should be editable")
  let some restored := relaxed.append seams | throw (IO.userError "the original competing seam should be re-addable")
  unless edited.value == 1 && relaxed.value == 2 && restored.value == 1 do
    throw (IO.userError "deleting the competing seam should admit joint occupancy of two")
  let offset : List (Seam coupledWidths) := [⟨0,4,1,3⟩]
  let anchor : List (Seam coupledWidths) := [⟨0,3,0,3⟩]
  let base := ThresholdCuts.prepareHistory anchor prizes
  let some gap := base.checkCutGap 0 5 4 8 | throw (IO.userError "the new physical trigger should lie between existing names")
  let inserted := base.refine gap
  let some shifted := inserted.append offset | throw (IO.userError "the new physical trigger should be addressable")
  let cold := CoveredWidth.solve (anchor++offset) competing competingOuter quota
  unless (base.append offset).isNone && inserted.value == 2 && shifted.value == 1 &&
      cold == some shifted.value do
    throw (IO.userError s!"the refined seam yielded {shifted.value} from {inserted.value}; covered solve returned {cold}")
  let named := ThresholdCuts.prepareIndexed anchor prizes
  let some outerGap := named.findGap 0 6 | throw (IO.userError "the physical outer gap should be present")
  let some staged := named.refineReplacing outerGap.val | throw (IO.userError "the physical track should have its outer shortcut")
  let some innerGap := staged.findGap 0 5 | throw (IO.userError "the physical inner gap should use its new neighbor")
  let some twiceIndexed := staged.refineReplacing innerGap.val | throw (IO.userError "the physical track should have its new shortcut")
  let twice := twiceIndexed.state
  let some shiftedIndexed := twiceIndexed.append offset | throw (IO.userError "a twice-refined physical trigger was lost")
  let shiftedTwice := shiftedIndexed.state
  unless outerGap.val.lower == 4 && outerGap.val.upper == 8 && innerGap.val.lower == 4 && innerGap.val.upper == 6 &&
      twice.value == base.value && twice.augmentations == 0 && shiftedTwice.value == shifted.value do
    throw (IO.userError "repeated refinement changed the covered width")
  for rule in [life,highLife] do
    let indexedSeed := (IndependentGliderQueries.grid coupledWidths shiftedTwice.threshold.val).decode 0
    let indexedReference := evolve rule 3 indexedSeed
    for id in ports do
      let p := layout.name id
      let marker := Glider.marker 3 p.1.val p.2
      unless shiftedIndexed.cellAt 3 marker == indexedReference marker do
        throw (IO.userError "an indexed point query differed from the direct evolution of its witness")
    let mut rows : List (Vector Bool layout.size) := []
    let mut allRows : List (Vector Bool layout.size) := []
    let mut offsetRows : List (Vector Bool layout.size) := []
    for x in List.finRange 8 do
      for y in List.finRange 8 do
        let t : IndependentGliderQueries.Thresholds coupledWidths := Fin.cases x (fun _ => y)
        let evolved := evolve rule 3 ((IndependentGliderQueries.grid coupledWidths t).decode 0)
        let row := Vector.ofFn fun i =>
          let name := layout.name i
          evolved (Glider.marker 3 name.1.val name.2)
        allRows := row::allRows
        if x.val > 3 || y.val ≤ 3 then
          rows := row::rows
        if x.val > 4 || y.val ≤ 3 then
          offsetRows := row::offsetRows
    unless worstSecond ports rows yesReads == 2 && worstSecond ports rows noReads == 1 do
      throw (IO.userError "the coupled widths differed on directly simulated markers")
    unless worstSecond ports allRows noReads == relaxed.value && worstSecond ports rows noReads == restored.value do
      throw (IO.userError "the deleted and reinserted seam disagreed with direct physical evolution")
    unless worstSecond ports offsetRows noReads == shiftedTwice.value do
      throw (IO.userError "the refined physical seam disagreed with directly evolved markers")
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
  let some cached := PieceAntichain.prepare seams competing competingOuter (fun _ => 1)
    | throw (IO.userError "rejected the individually supported competing pieces")
  unless cached.floor == 2 && (cached.search 2 1).point == some [1,1] do
    throw (IO.userError "antichain acceleration changed the competing instance's feasible target")
  IO.println "One seam gave different joint widths on compatible and competing pieces, checked after three generations in Life and HighLife."
  IO.println "Deleting an initial competing seam raised the physical width from 1 to 2 in Life and HighLife; re-adding it restored 1."
  IO.println "Two new cuts admitted an offset seam and reduced the width from 2 to 1. All 14 indexed marker queries matched direct evolution in each rule."

private abbrev graphWidths : Fin 3 → Nat := fun _ => 7

private def smallBlock (lane : Fin 3) (upper : Bool) : FixedEnds graphWidths :=
  if upper then
    ⟨lane,⟨4,8⟩,Nat.le_refl _,4,6,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩
  else
    ⟨lane,⟨0,4⟩,by change 4 ≤ 8; decide,0,2,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩

private def assignments : List (IndependentGliderQueries.Thresholds graphWidths) :=
  (List.finRange 8).flatMap fun x => (List.finRange 8).flatMap fun y =>
    (List.finRange 8).map fun z lane => if lane.val == 0 then x else if lane.val == 1 then y else z

private def conflicts : IO Unit := do
  let edges : List (Seam graphWidths) :=
    [⟨0,3,1,3⟩,⟨1,3,0,3⟩,⟨1,3,2,3⟩,⟨2,3,1,3⟩,⟨2,3,0,3⟩,⟨0,3,2,3⟩]
  let cuts : List (Seam graphWidths) := (List.finRange 3).map fun i => ⟨i,3,i,3⟩
  let mut rejected := 0
  for mask in [:2^edges.length] do
    let seams := cuts ++ (edges.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none)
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
      for weights in [:8] do
        let choose := fun (i : Fin items.length) => if weights.testBit i.val then 1 else 0
        let some plan := PieceAntichain.prepare seams items [] choose
          | throw (IO.userError "the three-lane pieces were not admitted")
        let optimum := (List.range 8).foldl (fun best subset =>
          let keep := fun (i : Fin items.length) => subset.testBit i.val
          if common (PieceAntichain.select items keep)
          then max best (WeightedAntichain.value (PieceAntichain.weight items choose) keep)
          else best) 0
        unless plan.floor == optimum && common (PieceAntichain.select items plan.optimum.keep) do
          throw (IO.userError "the maximum weighted antichain disagreed with exhaustive subsets")
  IO.println s!"Compared 512 joint tests and 4096 weighted selections with explicit assignments; {rejected} returned a conflicting pair."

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
  unless CoveredWidth.solve [] items [] [1,1,1] == some (3*n*n) do
    throw (IO.userError "the covered exact width failed on 240-bit spans")
  IO.println "Three spans of 2^240+1 with a tight 120-bit quota scale were rejected without a width call."
  IO.println "The interior antichain computed their exact width at one gap per group without expanding the marker spans."

private def unevenWidth (n : Nat) : Fin 3 → Nat := fun _ => n*n+6

private def unevenItems (n : Nat) : List (FixedEnds (unevenWidth n)) :=
  [⟨0,⟨0,n*n+3⟩,by change n*n+3 ≤ n*n+6+1; omega,0,n*n+1,
     ⟨Nat.zero_le _,by change 1 < n*n+3; omega⟩,
     ⟨Nat.zero_le _,by change n*n+1+1 < n*n+3; omega⟩,by omega⟩,
   ⟨1,⟨0,n*n+7⟩,Nat.le_refl _,0,n*n+1,
     ⟨Nat.zero_le _,by change 1 < n*n+7; omega⟩,
     ⟨Nat.zero_le _,by change n*n+1+1 < n*n+7; omega⟩,by omega⟩,
   ⟨2,⟨n*n+3,n*n+7⟩,Nat.le_refl _,n*n+3,n*n+5,
     ⟨Nat.le_refl _,by change n*n+3+1 < n*n+7; omega⟩,
     ⟨by change n*n+3 ≤ n*n+5; omega,by change n*n+5+1 < n*n+7; omega⟩,by omega⟩]

private def partialCut : IO Unit := do
  let n := 2^120
  let r := 2^60-1
  let seams : List (Seam (unevenWidth n)) :=
    [⟨0,⟨n*n+2,by change n*n+2 < n*n+6; omega⟩,2,⟨n*n+2,by change n*n+2 < n*n+6; omega⟩⟩]
  let items := unevenItems n
  unless JointQuota.floor seams items [n,n,1] == 0 do
    throw (IO.userError "the full family unexpectedly had a common witness")
  let some plan := PieceAntichain.prepare seams items [] (fun i => if i.val == 2 then 1 else n)
    | throw (IO.userError "the partial-cut family was not admitted")
  let lanes := (PieceAntichain.select items plan.optimum.keep).map (fun a => a.lane.val)
  unless plan.floor == 4*n && lanes == [0,1] do
    throw (IO.userError "missed the dominating compatible subfamily")
  let some zero := PieceAntichain.prepare seams items [] (fun _ => 4*n)
    | throw (IO.userError "inadmissible anchors should contribute zero")
  unless zero.floor == 0 do throw (IO.userError "accepted an inadmissible anchor weight")
  let .jointCut := plan.search (2*n+r+1) (2*n-r-2)
    | throw (IO.userError "did not use the prepared subfamily cut")
  let .jointCut := plan.search (2*n+1) (2*n-2)
    | throw (IO.userError "did not reuse the prepared subfamily cut")
  IO.println "A cached two-of-three subfamily rejected two 120-bit quota targets despite a conflict in the full family."

private def uncovered : IO Unit := do
  let widths : Fin 1 → Nat := fun _ => 101
  let a : FixedEnds widths := ⟨0,⟨0,102⟩,by decide,40,42,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩
  let some plan := PieceAntichain.prepare [] [a] [] (fun _ => 1)
    | throw (IO.userError "uncovered endpoint example was not admitted")
  unless plan.floor == 2 && atLeastQuotaWidth [] [a] [] == some 1 &&
      (CoveredWidth.solve [] [a] [] [1]).isNone && SharedQuota.cost [] [a] [] [1] == 58 do
    throw (IO.userError "widest interior gap was mistaken for the entire cost")
  IO.println "Uncovered tails make an interior gap of 1 coexist with true second-batch width 58."

private def largePoset : IO Unit := do
  let before (i j : Fin 24) := decide (i.val % 3 = j.val % 3 ∧ i.val < j.val)
  have order : WeightedChainDecomposition.Order before := by
    refine ⟨fun i => decide_eq_false (fun h => (Nat.lt_irrefl _ h.2)),?_⟩
    intro i j k left right
    have ij := of_decide_eq_true left
    have jk := of_decide_eq_true right
    exact decide_eq_true ⟨ij.1.trans jk.1,Nat.lt_trans ij.2 jk.2⟩
  let weight (i : Fin 24) := if i.val < 3 then 0 else (i.val+1)*2^240
  let best := WeightedAntichain.maximize before weight order
  let found := (List.finRange 24).filter best.keep
  unless found.map Fin.val == [21,22,23] &&
      WeightedAntichain.value weight best.keep == (22+23+24)*2^240 do
    throw (IO.userError "the large weighted comparison graph selected the wrong chain representatives")
  let emptyBefore (_ _ : Fin 0) := false
  let empty := WeightedAntichain.maximize emptyBefore (fun _ => 0) ⟨fun _ => rfl,by simp [emptyBefore]⟩
  unless WeightedAntichain.value (fun _ => 0) empty.keep == 0 do
    throw (IO.userError "the empty poset did not give value zero")
  IO.println s!"On 24 ordered elements with 240-bit weight scale the exact flow used {best.augmentations} augmentations."

def main : IO Unit := do
  small
  physical
  wide
  plateau
  difficult
  coupled
  conflicts
  largeCut
  partialCut
  uncovered
  largePoset
