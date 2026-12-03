import CVLab.ThresholdSharedQuota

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

private def physical : IO Unit := do
  let layout := Layout.build physicalWidths
  let items := (List.finRange 3).map physicalEnds
  let ports := List.finRange layout.size
  let keys := (List.range (2^layout.size)).map fun bits => ports.filter fun i => bits.testBit i.val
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
      let answers := (rows.map fun row => first.map row.get).eraseDups
      answers.foldl (fun largest answer =>
        let fiber := rows.filter fun row => first.map row.get == answer
        let needed := keys.foldl (fun least key =>
          if key.length < least && (fiber.map (fun row => key.map row.get)).eraseDups.length == fiber.length
          then key.length else least) layout.size
        max largest needed) 0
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

private theorem square_split (n k : Nat) (fits : k ≤ n) : n*n = (n+k)*(n-k)+k*k := by
  have parts : n-k+k = n := Nat.sub_add_cancel fits
  calc
    n*n = n*(n-k)+n*k := by rw [← Nat.mul_add,parts]
    _ = n*(n-k)+((n-k)*k+k*k) := by rw [← Nat.add_mul,parts]
    _ = (n+k)*(n-k)+k*k := by rw [Nat.add_mul,Nat.mul_comm k (n-k),Nat.add_assoc]

private theorem square_quotient (n k : Nat) (fits : k ≤ n) (remainder : k*k < n+k) :
    (n*n)/(n+k) = n-k := by
  have denom : 0 < n+k := Nat.zero_lt_of_lt remainder
  rw [square_split n k fits,Nat.mul_add_div denom,Nat.div_eq_of_lt remainder,Nat.add_zero]

private theorem square_support (n q : Nat) (positive : 0 < q) : 2*n ≤ q+(n*n)/q := by
  have product : (2*n-q)*q ≤ n*n := by
    by_cases order : q ≤ n
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
      have rest : 2*(q+k)-q = q+k+k := by omega
      rw [rest]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm k q]
      omega
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge order))
      have rest : 2*n-(n+k) = n-k := by omega
      rw [rest,Nat.mul_comm (n-k)]
      by_cases small : k ≤ n
      · have equal := square_split n k small
        omega
      · simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge small))]
  have bound := (Nat.le_div_iff_mul_le positive).mpr product
  omega

private theorem square_sum (n : Nat) (qs : List Nat) (positive : ∀ q ∈ qs, 0 < q) :
    (2*n)*qs.length ≤ qs.sum+(qs.map ((n*n)/·)).sum := by
  induction qs with
  | nil => exact Nat.le_refl 0
  | cons q rest ih =>
    have head := square_support n q (positive q List.mem_cons_self)
    have tail := ih (fun s used => positive s (List.mem_cons_of_mem _ used))
    simp only [List.length_cons,Nat.mul_succ,List.sum_cons,List.map_cons]
    omega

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
  unless budget+target < (2*center)*items.length do
    throw (IO.userError "the joint affine lower bound failed on the additive example")
  IO.println s!"A tight three-group budget within short quotient intervals used {physical.calls} width calls over {physical.visited} boxes, including {physical.optimisticCuts} optimistic cuts."
  IO.println "The additive model's joint affine lower bound rejected this target before any width call."

def main : IO Unit := do
  small
  physical
  wide
  plateau
  difficult
