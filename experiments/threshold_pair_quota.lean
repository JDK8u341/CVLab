import CVLab.ThresholdQuotaContext

open CVLab CVLab.ThresholdSeamClosure
open CVLab.ThresholdSeamClosure.GroupBudget
open CVLab.ThresholdSeamClosure.EndpointSignatures (supported portName denseRoot denseRoot_closed)
open CVLab.IndependentChainConditionalBudget (Port Layout)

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

private def schedule (g : FixedEnds smallWidths) (x : Nat) : List (Port smallWidths) := (g.group x).markers

private def small : IO Unit := do
  let layout := Layout.build smallWidths
  let ports := List.finRange layout.size
  let mut problems := 0
  let mut denseCases := 0
  for mask in [:2^examples.length] do
    let seams := examples.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
    let root := denseRoot seams layout
    let shapes := intervals seams
    for a in shapes do
      for b in shapes do
        if GroupBudget.check seams [a.group 1,b.group 1] [] then
          let mut all := []
          for x in [:a.capacity] do
            for y in [:b.capacity] do
              let reads := schedule a (x+1) ++ schedule b (y+1)
              let ids := reads.filterMap fun p => ports.find? fun i => layout.name i == portName p
              let reference := (root.widthCertificate (denseRoot_closed seams layout) ids).val.chains.length
              unless ids.length == reads.length do throw (IO.userError "the dense reference lost a read")
              all := ((x+1,y+1),reference)::all
              denseCases := denseCases+1
          for budget in [:a.capacity+b.capacity+2] do
            let choices := all.filter fun c => c.1.1+c.1.2 ≤ budget
            let expected := (LeastScore.select choices).map Prod.snd
            let result := PairQuota.optimize seams a b [] budget
            unless (result.map PairQuota.Result.bound) == expected do
              throw (IO.userError s!"compressed allocation differed for seam mask {mask} with budget {budget}")
            if let some r := result then
              unless choices.contains ((r.first,r.second),r.bound) do
                throw (IO.userError "the returned allocation was infeasible or mis-scored")
            problems := problems+1
  IO.println s!"Compared {problems} shared budgets with {denseCases} explicit allocations in the dense reference."

private abbrev tieWidths : Fin 2 → Nat := fun i => if i.val = 0 then 5 else 7

private def tieEnds (lane : Fin 2) : FixedEnds tieWidths :=
  let w := tieWidths lane
  have enough : 2 ≤ w := by simp [w,tieWidths]; split <;> decide
  ⟨lane,⟨0,w+1⟩,Nat.le_refl _,0,w-1,⟨Nat.zero_le _,by change 1 < w+1; omega⟩,
    ⟨Nat.zero_le _,by change w-1+1 < w+1; omega⟩,by omega⟩

private def knownTie : IO Unit := do
  let a := tieEnds 0
  let b := tieEnds 1
  unless (PairQuota.optimize [] a b [] 7).map (fun r => (r.first,r.second,r.bound)) == some (4,3,1) &&
      (PairQuota.optimize [] a a [] 7).isNone do
    throw (IO.userError "the greedy tie example was not solved or an overlapping group was admitted")
  unless (PairQuota.leastTotal [] [] a b [] 1).map Prod.fst == some 7 &&
      (PairQuota.leastTotal [] [] a b [] 0).map Prod.fst == some 10 do
    throw (IO.userError "shared-budget minimization missed the tie example's exact quotas")

private abbrev huge : Nat := 2^128
private abbrev wideWidths : Fin 2 → Nat := fun _ => huge+1

private def wideEnds (lane : Fin 2) : FixedEnds wideWidths :=
  ⟨lane,⟨0,huge+2⟩,Nat.le_refl _,0,huge,
    ⟨Nat.zero_le _,by decide⟩,⟨Nat.zero_le _,by decide⟩,by decide⟩

private def wide : IO Unit := do
  let a := wideEnds 0
  let b := wideEnds 1
  let total := huge+huge/2
  let considered := (PairQuota.candidates a b total).length
  let some best := PairQuota.optimize [] a b [] total | throw (IO.userError "missed a wide optimum")
  unless considered == 2 && best.bound == 1 && best.first+best.second == total do
    throw (IO.userError "did not skip the large quota plateau")
  IO.println s!"Two quotient runs covered {huge/2+1} allocations at the saturated shared budget. The weighted width is {best.bound}."

private abbrev tripleWidths : Fin 3 → Nat := fun _ => huge+1

private def tripleEnds (lane : Fin 3) : FixedEnds tripleWidths :=
  ⟨lane,⟨0,huge+2⟩,Nat.le_refl _,0,huge,
    ⟨Nat.zero_le _,by decide⟩,⟨Nat.zero_le _,by decide⟩,by decide⟩

private def normalizeAndFix : IO Unit := do
  let initial := (List.finRange 3).map (fun i => (tripleEnds i,3*(huge/4)))
  let normalized := QuotaNormalize.normalize initial
  let old := QuotaNormalize.groups initial
  let new := QuotaNormalize.groups normalized
  unless (normalized.map Prod.snd) == [huge/2,huge/2,huge/2] &&
      compressedWidth [] old [] == 3 && compressedWidth [] new [] == 3 do
    throw (IO.userError "normalizing three allocations changed their joint budget")
  let fixed := [(tripleEnds 0).group (3*(huge/4))]
  let some best := PairQuota.optimizeWithFixed [] fixed (tripleEnds 1) (tripleEnds 2) [] (huge+huge/2)
    | throw (IO.userError "fixed context unexpectedly rejected the optimizer")
  unless best.bound == 2 &&
      QuotaNormalize.total initial-QuotaNormalize.total normalized == 3*(huge/4) do
    throw (IO.userError "a huge fixed quota changed the compressed search")
  let minimum := PairQuota.leastTotal [] fixed (tripleEnds 1) (tripleEnds 2) [] 2
  unless minimum.map (fun entry => (entry.1,entry.2.bound)) == some (huge+huge/2,2) &&
      (PairQuota.leastTotal [] fixed (tripleEnds 1) (tripleEnds 2) [] 0).isNone do
    throw (IO.userError "target-based search failed on a wide fixed-context problem")
  IO.println s!"Normalized three 128-bit quotas without changing their score. A fixed third group added one read to the worst second batch."

private def coupledContext : IO Unit := do
  let layout := Layout.build smallWidths
  let mut cases := 0
  for mask in [:2^examples.length] do
    let seams := examples.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
    let root := denseRoot seams layout
    let shapes := intervals seams
    if let f::a::b::_ := shapes then
      let fixed := f.group 2
      if GroupBudget.check seams [fixed,a.group 1,b.group 1] [] then
        let mut best := layout.size
        let mut least : Option Nat := none
        for x in [:a.capacity] do
          for y in [:b.capacity] do
            let reads := fixed.markers ++ schedule a (x+1) ++ schedule b (y+1)
            let ids := reads.filterMap fun p =>
              (List.finRange layout.size).find? (fun i => layout.name i == portName p)
            unless ids.length == reads.length do throw (IO.userError "dense context lost an address")
            let bound := (root.widthCertificate (denseRoot_closed seams layout) ids).val.chains.length
            if x+y+2 ≤ 7 then
              best := min best bound
            if bound ≤ 2 then
              least := some (min (least.getD (x+y+2)) (x+y+2))
        unless (PairQuota.optimizeWithFixed seams [fixed] a b [] 7).map PairQuota.Result.bound == some best do
          throw (IO.userError s!"fixed context allocation differed at mask {mask}")
        unless (PairQuota.leastTotal seams [fixed] a b [] 2).map Prod.fst == least do
          throw (IO.userError s!"minimum shared quota differed at mask {mask}")
        cases := cases+1
  unless cases > 0 do throw (IO.userError "the small coupled context test did not cover any admitted cases")
  IO.println s!"Checked {cases} coupled three-group problems with one fixed quota."

def main : IO Unit := do
  small
  knownTie
  wide
  normalizeAndFix
  coupledContext
