import CVLab.ThresholdGroupQuota
import CVLab.ThresholdGroupCheck

open CVLab CVLab.ThresholdSeamClosure
open CVLab.ThresholdSeamClosure.EndpointSignatures (supported portName width denseRoot denseRoot_closed)
open CVLab.ThresholdSeamClosure.GroupBudget
open CVLab.IndependentChainConditionalBudget (Port Layout)

private abbrev narrow : Fin 2 → Nat := fun _ => 8
private def edges : List (Seam narrow) :=
  [⟨0,3,1,1⟩,⟨0,6,0,2⟩,⟨1,5,1,2⟩,⟨1,1,0,3⟩,⟨1,7,0,7⟩,⟨0,7,1,4⟩,⟨0,3,1,1⟩]

private def makeGroups (seams : List (Seam narrow)) (quota : Nat) : List (Group narrow) :=
  (List.finRange 2).flatMap fun lane =>
    (supported seams [] lane).attach.filterMap fun item => Id.run do
      let r := item.val
      if live : r.lo+2 < r.hi then
        let first := r.lo
        let last := r.hi-2
        let gaps := min (max 1 quota) (last-first)
        let positive : 0 < gaps := by
          have reaches := Nat.le_max_left 1 quota
          exact Nat.lt_min.mpr ⟨by omega,by dsimp [first,last]; omega⟩
        return some (Group.fromEnds lane r (EndpointSignatures.supported_range seams [] item.property).2
          gaps first last positive (Nat.min_le_right ..) ⟨Nat.le_refl _,by omega⟩ ⟨by dsimp [last,first]; omega,by
            dsimp [last]
            omega⟩)
      else
        return none

private def denseWidth (seams : List (Seam narrow)) (source : List (Port narrow)) : IO Nat := do
  let layout := Layout.build narrow
  let mut addresses := []
  for p in source do
    let some idx := (List.finRange layout.size).find? (fun i => layout.name i == portName p)
      | throw (IO.userError "reference layout lost a port")
    addresses := idx::addresses
  let root := denseRoot seams layout
  return (root.widthCertificate (denseRoot_closed seams layout) addresses.reverse).val.chains.length

private def small : IO Unit := do
  let mut trials := 0
  let mut multiple := 0
  let mut sameLane := 0
  for mask in [:2^edges.length] do
    let seams := edges.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
    let fixed := (EndpointSignatures.endpoints seams []).attach.map (fun x =>
      (⟨x.val.1,⟨x.val.2,EndpointSignatures.endpoints_bound seams [] x.property⟩⟩ : Port narrow))
    for q in [1,2,3] do
      let groups := makeGroups seams q
      for tail in [[],fixed.take 1] do
        let first := groups.flatMap Group.markers ++ tail
        let dense ← denseWidth seams first
        let measured := compressedWidth seams groups tail
        let flipped := compressedWidth seams groups.reverse tail
        unless dense == measured && dense == flipped && checkedWidth seams groups tail == some dense do
          throw (IO.userError s!"compressed family width diverged at seams {mask} and quota {q}")
        let (seams',first') := compress seams groups tail
        unless seams'.length == seams.length+2*groups.length && first'.length == tail.length+2*groups.length do
          throw (IO.userError "the compressed size was incorrect")
        trials := trials+1
        if 1 < groups.length then multiple := multiple+1
        if (groups.map Group.lane).eraseDups.length < groups.length then sameLane := sameLane+1
  IO.println s!"Compared {trials} compressed budgets to dense widths, including {multiple} multiple-group cases and {sameLane} with disjoint groups on the same lane."

private def quotaTrials : IO Unit := do
  let mut checked := 0
  for mask in [:2^edges.length] do
    let seams := edges.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
    if let a::rest := makeGroups seams 2 then
      let first := a.place.coord 0
      let last := a.place.coord a.gaps
      have positive : 0 < a.gaps := Nat.lt_of_le_of_lt (Nat.zero_le _) a.widest.isLt
      have fits := a.place.quota_fits
      let target : FixedEnds narrow := ⟨a.lane,a.piece,a.cap,first,last,
        a.place.inside 0 (Nat.zero_le _),a.place.inside a.gaps (Nat.le_refl _),by
          dsimp [first,last]
          omega⟩
      let mut dense := []
      for i in List.range target.capacity do
        let group := target.group (i+1)
        let b ← denseWidth seams (group.markers ++ rest.flatMap Group.markers)
        dense := dense ++ [(i+2,b)]
      for limit in [:17] do
        let expected := (dense.find? (fun item => item.2 ≤ limit)).map Prod.fst
        unless target.leastQuota seams rest [] limit == expected do
          throw (IO.userError s!"quota search disagreed with the dense scan at mask {mask}, budget {limit}")
        checked := checked+1
  IO.println s!"Compared {checked} one-group quota searches with dense scans while the other groups stayed fixed."

private abbrev one : Fin 1 → Nat := fun _ => 11

private def unequal : Group one := Id.run do
  let r : Projection.Range := ⟨0,12⟩
  let coords (i : Nat) : Nat := if i = 0 then 0 else if i = 1 then 1 else 9
  let p : Placement r 2 :=
    ⟨coords,fun j bound => by unfold EndpointSignatures.Range.Internal coords r; split <;> (try split) <;> decide,
      fun i bound => by
        have cases : i = 0 ∨ i = 1 := by omega
        rcases cases with rfl | rfl <;> decide⟩
  let last : Fin 2 := ⟨1,by decide⟩
  return ⟨0,r,by decide,2,p,last,fun i => by
    have cases : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    rcases cases with zero | one
    · have same : i = 0 := Fin.ext zero
      subst i
      decide
    · have same : i = last := Fin.ext one
      subst i
      exact Nat.le_refl _⟩

private def improvement : IO Unit := do
  let old := compressedWidth [] [unequal] []
  let new := compressedWidth [] [unequal.balance] []
  unless old == 7 && new == 4 &&
      width [] unequal.markers == old && width [] unequal.balance.markers == new do
    throw (IO.userError "balancing did not give the independently expected improvement")
  let cut : List (Seam one) := [⟨0,3,0,1⟩]
  unless (checkedWidth [] [unequal,unequal.balance] []).isNone &&
      (checkedWidth [] [unequal] [⟨0,2⟩]).isNone &&
      (checkedWidth cut [unequal] []).isNone do
    throw (IO.userError "a family with an overlap, internal outside read or crossing cut was accepted")
  IO.println s!"Balancing three fixed-end reads lowered the worst next-batch budget from {old} to {new}."

private abbrev big : Nat := 2^128
private abbrev quota : Nat := 2^120
private abbrev wide : Fin 2 → Nat := fun _ => big

private def wideGroup (lane : Fin 2) : Group wide :=
  Group.fromEnds lane ⟨0,big+1⟩ (Nat.le_refl _) quota 0 (big-1)
    (by decide) (by decide) (by unfold EndpointSignatures.Range.Internal; decide)
    (by unfold EndpointSignatures.Range.Internal; decide)

private def huge : IO Unit := do
  let groups := [wideGroup 0,wideGroup 1]
  let b := compressedWidth [] groups []
  let result := compress [] groups []
  unless b == 510 && result.1.length == 4 && result.2.length == 4 do
    throw (IO.userError "the giant compressed family disagreed with the independent lane calculation")
  IO.println s!"Two independent lanes with {2*(quota+1)} first probes used four retained reads and four added seams for budget {b}."
  let target : FixedEnds wide :=
    ⟨0,⟨0,big+1⟩,Nat.le_refl _,0,big-1,by unfold EndpointSignatures.Range.Internal; decide,
      by unfold EndpointSignatures.Range.Internal; decide,by decide⟩
  let other := [wideGroup 1]
  unless target.leastQuota [] other [] 510 == some (quota+1) &&
      (target.leastQuota [] other [] 254).isNone &&
      (target.search [] other [] 510).comparisons ≤ 128 do
    throw (IO.userError "binary quota search disagreed with the exact independent-lane calculation")
  IO.println s!"The same family recovered the least quota of {quota+1} first probes on one lane and rejected an impossible budget."

private abbrev allocationWidths : Fin 2 → Nat := fun i => if i.val = 0 then 5 else 7

private def allocationEnds (lane : Fin 2) : FixedEnds allocationWidths := by
  let w := allocationWidths lane
  have large : 2 ≤ w := by simp [w,allocationWidths]; split <;> decide
  exact ⟨lane,⟨0,w+1⟩,Nat.le_refl _,0,w-1,⟨Nat.le_refl _,by change 1 < w+1; omega⟩,
    ⟨Nat.zero_le _,by change w-1+1 < w+1; omega⟩,by omega⟩

private def greedyTie : IO Unit := do
  let left := allocationEnds 0
  let right := allocationEnds 1
  let score (q : Nat × Nat) :=
    compressedWidth [] [left.group q.1,right.group q.2] []
  let path := [(1,1),(1,2),(2,2),(2,3),(2,4),(3,4)]
  for (before,after) in path.zip (path.drop 1) do
    unless score after == min (score (before.1+1,before.2)) (score (before.1,before.2+1)) do
      throw (IO.userError "the fixed allocation path was not greedy")
  unless score (3,4) == 2 && score (4,3) == 1 do
    throw (IO.userError "the quota tie example did not separate the budgets")
  IO.println "A greedy tie-breaking path on two independent lanes spent the same quota but used budget 2 where another split used 1."

def main : IO Unit := do
  small
  quotaTrials
  improvement
  huge
  greedyTie
