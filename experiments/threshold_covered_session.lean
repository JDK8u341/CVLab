import CVLab.ThresholdCoveredSession
import CVLab.ThresholdCutNetwork

open CVLab CVLab.ThresholdSeamClosure GroupBudget
open CVLab.IndependentChainConditionalBudget (Layout Port)
open CVLab.ThresholdSeamClosure.EndpointSignatures (denseRoot denseRoot_closed portName)

private def widths (d : Nat) : Fin 2 → Nat := fun _ => 2*d+3

private def ends (d : Nat) (positive : 0 < d) (lane : Fin 2) (upper : Bool) : FixedEnds (widths d) :=
  if upper then
    ⟨lane,⟨d+2,2*d+4⟩,by change 2*d+4 ≤ 2*d+3+1; omega,d+2,2*d+2,
      ⟨Nat.le_refl _,by change d+2+1 < 2*d+4; omega⟩,
      ⟨by change d+2 ≤ 2*d+2; omega,by change 2*d+2+1 < 2*d+4; omega⟩,by omega⟩
  else
    ⟨lane,⟨0,d+2⟩,by change d+2 ≤ 2*d+3+1; omega,0,d,
      ⟨Nat.zero_le _,by change 1 < d+2; omega⟩,
      ⟨Nat.zero_le _,by change d+1 < d+2; omega⟩,positive⟩

private def items (d : Nat) (positive : 0 < d) : List (FixedEnds (widths d)) :=
  [ends d positive 0 false,ends d positive 0 true,ends d positive 1 false,ends d positive 1 true]

private def boundary (d : Nat) (lane : Fin 2) : Fin (widths d lane) :=
  ⟨d+1,by change d+1 < 2*d+3; omega⟩

private def seams (d : Nat) : List (Seam (widths d)) := [⟨0,boundary d 0,1,boundary d 1⟩]

private def outer (d : Nat) : List (Port (widths d)) := [⟨0,boundary d 0⟩,⟨1,boundary d 1⟩]

private def expected (d a b c e : Nat) : Nat :=
  let w := fun q => (d-1)/q
  max (w a+w c) (max (w b+w c) (w b+w e))

private def small : IO Unit := do
  let d := 4
  let shape := items d (by decide)
  let constraints := seams d
  let observed := outer d
  let some p := CoveredWidth.prepare constraints shape observed
    | throw (IO.userError "rejected a covered instance")
  let some start := p.start [1,1,1,1] | throw (IO.userError "failed to start a covered search")
  let layout := Layout.build (widths d)
  let ports := List.finRange layout.size
  let root := denseRoot constraints layout
  let mut current := start
  let mut coldRounds := 0
  let mut resumedRounds := 0
  let mut cacheHits := 0
  let mut limitedRounds := 0
  let mut abandonedRounds := 0
  let mut certifiedHits := 0
  let mut staleHits := 0
  let mut checkedRounds := 0
  let mut repairSkipped := 0
  let mut targetRejected := 0
  let mut targetAccepted := 0
  for a in [1,2,3,4] do
    for b in [1,2,3,4] do
      for c in [1,2,3,4] do
        for e in [1,2,3,4] do
          let qs := [a,b,c,e]
          let some changed := current.update qs | throw (IO.userError "failed to update legal quotas")
          let some cold := p.start qs | throw (IO.userError "failed to solve the cold reference")
          let allowance := (a+b+c+e)%4
          let some limited := current.update qs (some allowance)
            | throw (IO.userError "failed to update within an allowance")
          let some certified := current.updateChecked qs
            | throw (IO.userError "failed to update with a dual certificate")
          let repair := WeightedMatchingRepair.repair current.state.flow certified.trial.weights.get
          let added := WeightedMatchingRepair.volume certified.trial.state.flow-WeightedMatchingRepair.volume repair
          let unchanged := current.weights == certified.trial.weights
          let read := (SharedQuota.groups shape qs).flatMap Group.markers ++ observed
          let addresses := read.filterMap fun port => ports.find? fun j => layout.name j == portName port
          unless addresses.length == read.length do throw (IO.userError "missing dense port")
          let reference := (root.widthCertificate (denseRoot_closed constraints layout) addresses).val.chains.length
          let prizes := ThresholdCuts.quotaPrizes shape certified.trial.quotas certified.trial.fits
          let optimum := ThresholdCuts.solve constraints prizes
          unless changed.width == expected d a b c e && changed.width == reference &&
              changed.width == cold.width && changed.quotas == qs &&
              limited.width == reference && limited.quotas == qs &&
              certified.trial.width == reference && certified.trial.quotas == qs &&
              optimum.value == reference && ThresholdCuts.reward prizes optimum.threshold == reference &&
              optimum.cutCapacity+reference == ThresholdCuts.totalPrize prizes &&
              constraints.all (fun s => decide ((optimum.threshold s.src).val ≤ s.trigger.val →
                (optimum.threshold s.dst).val ≤ s.target.val)) &&
              certified.trial.searched.getD 0 ≤ added && added ≤ certified.remainingBound &&
              (certified.trial.searched.isNone == (certified.remainingBound == 0)) &&
              limited.abandoned+limited.searched.getD 0 ≤ allowance+cold.searched.getD 0 do
            throw (IO.userError s!"wrong covered width at quotas {qs}")
          for target in List.range 8 do
            let some decision := current.compareTarget qs target
              | throw (IO.userError "target search rejected a legal quota vector")
            unless decision.within == (reference ≤ target) do
              throw (IO.userError s!"wrong target decision at quotas {qs}, target {target}")
            if certified.remainingBound > 0 && decision.augmentations.isNone then
              if decision.within then targetAccepted := targetAccepted+1
              else
                unless !decision.repaired do throw (IO.userError "the antichain rejection repaired the flow")
                targetRejected := targetRejected+1
          current := changed
          coldRounds := coldRounds+cold.searched.getD 0
          resumedRounds := resumedRounds+changed.searched.getD 0
          limitedRounds := limitedRounds+limited.abandoned+limited.searched.getD 0
          abandonedRounds := abandonedRounds+limited.abandoned
          if changed.searched.isNone then cacheHits := cacheHits+1
          if !unchanged && certified.trial.searched.isNone then certifiedHits := certifiedHits+1
          if !unchanged && certified.repairSkipped then repairSkipped := repairSkipped+1
          if certified.remainingBound > 0 && certified.trial.searched == some 0 then staleHits := staleHits+1
          checkedRounds := checkedRounds+certified.trial.searched.getD 0
  unless (start.update [1,0,1,1]).isNone && (start.update [1,1,1]).isNone &&
      (start.update [1,1,1,5]).isNone && (p.start [1,0,1,1]).isNone &&
      (start.updateChecked [1,0,1,1]).isNone && (start.updateChecked [1,1,1]).isNone &&
      (start.compareTarget [1,0,1,1] 6).isNone &&
      (CoveredWidth.prepare constraints shape observed.tail).isNone do
    throw (IO.userError "an invalid update or uncovered context was admitted")
  let some branch := start.update [1,2,1,3] | throw (IO.userError "could not fork the saved state")
  unless start.quotas == [1,1,1,1] && start.width == 6 && branch.width == expected d 1 2 1 3 do
    throw (IO.userError "a branch changed the original state")
  unless cacheHits > 0 && resumedRounds < coldRounds && certifiedHits > 0 && staleHits > 0 do
    throw (IO.userError "expected work savings or the positive-gap counterexample were absent")
  unless targetAccepted > 0 && targetRejected > 0 do
    throw (IO.userError "neither strict side of a positive gap should have to search")
  let score : List Nat → Nat
    | [a,b,c,e] => expected d a b c e
    | _ => 0
  for budget in List.range 17 do
    for target in List.range 8 do
      let warm := start.searchTarget budget target
      let reference := QuotaBoxSearch.solve score budget target (SharedQuota.box shape)
      unless warm.point == reference.point && warm.calls == reference.calls && warm.visited == reference.visited &&
          warm.budgetCuts == reference.budgetCuts && warm.optimisticCuts == reference.optimisticCuts do
        throw (IO.userError s!"quota search diverged for {budget} gaps at target {target}")
  IO.println s!"256 dense comparisons. Fresh {coldRounds} augmentations, resumed {resumedRounds}, reused {cacheHits} equal-weight results."
  IO.println s!"Mixed allowances used {limitedRounds} total augmentations, including {abandonedRounds} discarded ones."
  IO.println s!"New weights skipped {certifiedHits} residual searches using the certificate. Positive gaps still took zero augmentations in {staleHits} cases. Total certified augmentations: {checkedRounds}."
  IO.println s!"Of the changed weights, {repairSkipped} also skipped matching repair."
  IO.println s!"2048 target checks and 136 complete searches matched the references. With positive gaps, {targetAccepted} accepts and {targetRejected} rejects skipped residual search."
  IO.println "All 256 endpoint cuts returned a legal maximizing threshold and agreed with the dense port reference."

private def wide : IO Unit := do
  let d := 2^128
  let shape := items d (by decide)
  let some p := CoveredWidth.prepare (seams d) shape (outer d)
    | throw (IO.userError "rejected a 128-bit context")
  let q := d/2
  let some first := p.start [1,q,1,q] | throw (IO.userError "missing initial widths")
  let some same := first.update [1,d-1,1,d-1] | throw (IO.userError "failed to reuse a quotient plateau")
  let some larger := same.update [1,q,1,1] | throw (IO.userError "failed to increase a weight")
  let some smaller := larger.update [1,q,1,d] | throw (IO.userError "failed to repair the decreased capacity")
  let some freshLarge := p.start larger.quotas | throw (IO.userError "missing fresh large reference")
  let some freshSmall := p.start smaller.quotas | throw (IO.userError "missing fresh small reference")
  unless first.width == 2*(d-1) && same.width == first.width &&
      same.quotas == [1,d-1,1,d-1] && same.searched.isNone &&
      larger.width == freshLarge.width && smaller.width == freshSmall.width &&
      larger.width == expected d 1 q 1 1 && smaller.width == expected d 1 q 1 d do
    throw (IO.userError "wide reweighting disagreed with the cold score")
  IO.println s!"Three 128-bit updates: unchanged {same.searched}, larger {larger.searched} (fresh {freshLarge.searched}), smaller {smaller.searched} (fresh {freshSmall.searched})."
  let some certified := first.updateChecked [1,q,1,d]
    | throw (IO.userError "failed to certify a 128-bit change")
  unless certified.trial.width == expected d 1 q 1 d && certified.trial.searched.isNone &&
      certified.remainingBound == 0 && !certified.repairSkipped do
    throw (IO.userError "a width certificate with different weights still started a search")
  let some weaker := p.start [2,q,1,q] | throw (IO.userError "failed to start the monotone example")
  let some stronger := weaker.updateChecked [1,q,1,q] | throw (IO.userError "failed to extend the old antichain")
  unless stronger.trial.width == expected d 1 q 1 q && stronger.trial.searched.isNone &&
      stronger.remainingBound == 0 && stronger.repairSkipped do
    throw (IO.userError "increasing only old antichain weights rebuilt the matching")
  let yes := first.searchTarget 4 first.width
  let no := first.searchTarget 4 (first.width-1)
  unless yes.point == some [1,1,1,1] && no.point.isNone && yes.calls == 1 && no.calls == 1 do
    throw (IO.userError "wrong shared quota decisions at 128-bit spans")
  let prizes := ThresholdCuts.quotaPrizes shape larger.quotas larger.fits
  let graph := ThresholdCuts.compile (seams d) prizes
  let cut := ThresholdCuts.solve (seams d) prizes
  unless ThresholdCuts.quotaWidth (seams d) shape larger.quotas larger.fits == larger.width &&
      ThresholdCuts.reward prizes cut.threshold == larger.width && cut.cutCapacity > 0 do
    throw (IO.userError "128-bit endpoint cut disagreed with the verified probe width")
  IO.println s!"The 128-bit covered instance used {graph.vertexCount} vertex slots, {graph.arcs.length} arcs and {cut.augmentations} augmentations."
  IO.println "On the same 128-bit spans, one changed quotient vector skipped residual search, and another skipped both repair and search."
  let opposite : List (Seam (widths d)) := [⟨1,boundary d 1,0,boundary d 0⟩]
  let some qState := p.start [d,1,1,d] | throw (IO.userError "failed to prepare asymmetric quotas")
  let editPrizes := ThresholdCuts.quotaPrizes shape qState.quotas qState.fits
  let history := ThresholdCuts.prepareHistory (seams d) editPrizes
  let some balanced := history.append opposite | throw (IO.userError "the two seam cutoffs should be retained")
  let some cold := CoveredWidth.prepare (seams d++opposite) shape (outer d)
    | throw (IO.userError "the edited layout should still admit all fixed endpoint groups")
  let some coldScore := cold.start qState.quotas | throw (IO.userError "the edited quotas failed cold admission")
  unless history.value == 2*(d-1) && balanced.value == d-1 && balanced.value == coldScore.width &&
      ThresholdCuts.reward editPrizes balanced.threshold.val == balanced.value && balanced.augmentations > 0 do
    throw (IO.userError "the opposing seam did not produce the verified covered width")
  IO.println s!"An added opposing seam on the 128-bit spans cut the covered budget in half with {balanced.augmentations} warm augmentation(s)."
  let some relaxed := balanced.eraseAt 0 | throw (IO.userError "the opposing seam should be an editable occurrence")
  let some restored := relaxed.append opposite | throw (IO.userError "the opposing seam names should still be retained")
  let initial := ThresholdCuts.prepareEditableHistory (seams d++opposite) editPrizes
  let some originalRemoved := initial.eraseAt (seams d).length
    | throw (IO.userError "a seam from the initial inventory should be editable")
  unless relaxed.value == 2*(d-1) && restored.value == balanced.value && originalRemoved.value == relaxed.value &&
      ThresholdCuts.reward editPrizes relaxed.threshold.val == relaxed.value &&
      originalRemoved.vertices == initial.vertices && balanced.value == d-1 do
    throw (IO.userError "opposing seam deletion did not restore the original budget and leave the old branch readable")
  IO.println "Deleting the opposing seam restored the covered budget on 128-bit spans, including from the initial inventory."

private abbrev oneWidth : Fin 1 → Nat := fun _ => 20

private def third (j : Fin 3) : FixedEnds oneWidth :=
  let lo := 7*j.val
  ⟨0,⟨lo,lo+7⟩,by change 7*j.val+7 ≤ 21; have := j.isLt; omega,lo,lo+5,
    ⟨Nat.le_refl _,by change lo+1 < lo+7; omega⟩,
    ⟨Nat.le_add_right ..,by change lo+5+1 < lo+7; omega⟩,by omega⟩

private def threePieceCounts : Option (Nat × Nat × Option Nat × Option Nat) := do
  let constraints : List (Seam oneWidth) := [⟨0,6,0,6⟩,⟨0,13,0,13⟩]
  let groups := (List.finRange 3).map third
  let observed : List (Port oneWidth) := [⟨0,6⟩,⟨0,13⟩]
  let p ← CoveredWidth.prepare constraints groups observed
  let old ← p.start [1,5,2]
  let resumed ← old.update [1,1,1]
  let fresh ← p.start [1,1,1]
  return (resumed.width,fresh.width,resumed.searched,fresh.searched)

private def chain {n : Nat} (a b : Fin n) : Bool := decide (a.val < b.val)

private theorem chain_order {n : Nat} : WeightedChainDecomposition.Order (chain (n := n)) := by
  refine ⟨fun i => decide_eq_false (Nat.lt_irrefl i.val),?_⟩
  intro i j k ij jk
  have first : i.val < j.val := of_decide_eq_true ij
  have second : j.val < k.val := of_decide_eq_true jk
  exact decide_eq_true (Nat.lt_trans first second)

private def gapCases : (Nat × Nat × Nat × Bool) × (Nat × Nat × Nat × Bool) :=
  let old := WeightedAntichain.start chain (fun i : Fin 2 => [0,2][i.val]) chain_order
  let summarize (weights : Fin 2 → Nat) :=
    let run := WeightedAntichain.reweightChecked chain_order old weights
    (run.remainingBound,run.state.optimum.augmentations,
      WeightedAntichain.value weights run.state.optimum.keep,run.reused)
  (summarize (fun i => [1,2][i.val]),summarize (fun i => [1,0][i.val]))

set_option maxRecDepth 4096 in
private theorem gapCases_exact : gapCases = ((1,1,2,false),(1,0,1,false)) := by decide +kernel

private def firstChainWeight (i : Fin 3) : Nat := if i.val = 0 then 4 else if i.val = 1 then 0 else 2

set_option maxRecDepth 4096 in
private theorem chain_rounds :
    let old := WeightedAntichain.start chain firstChainWeight chain_order
    (WeightedAntichain.reweight chain_order old (fun _ => 4)).optimum.augmentations = 3 ∧
      (WeightedAntichain.start (chain (n := 3)) (fun _ => 4) chain_order).optimum.augmentations = 2 := by
  decide +kernel

private def moreRounds : IO Unit := do
  unless threePieceCounts == some (4,4,some 3,some 2) do
    throw (IO.userError "the extra-augmentation counterexample changed")
  IO.println "On three consecutive pieces, retaining the prior feasible match took 3 augmentations versus 2 fresh."

private def adjacentFlow (i j : Fin 3) : Nat := if i.val+1 = j.val then 2 else 0

private def middleCap (i : Fin 3) : Nat := if i.val = 1 then 1 else 2

private theorem adjacentFlow_valid :
    WeightedChainDecomposition.MatchingValid chain (fun _ => 2) adjacentFlow := by decide +kernel

private theorem repair_tight :
    WeightedMatchingRepair.volume adjacentFlow = 4 ∧
      WeightedPosetCut.total (fun i => 2-middleCap i) = 1 ∧
      WeightedMatchingRepair.volume (WeightedMatchingRepair.repair adjacentFlow middleCap) = 2 ∧
      WeightedMatchingRepair.volume (WeightedMatchingResidual.trim adjacentFlow middleCap) = 0 := by
  decide +kernel

private theorem repair_tight_optimal (kept : WeightedPosetCut.Matrix 3)
    (sub : ∀ i j, kept i j ≤ adjacentFlow i j)
    (fits : WeightedChainDecomposition.MatchingValid chain middleCap kept) :
    WeightedMatchingRepair.volume kept ≤ 2 := by
  rw [← repair_tight.2.2.1]
  have elsewhere : ∀ i : Fin 3, i ≠ 1 →
      WeightedPosetCut.outgoing adjacentFlow i ≤ middleCap i ∧
        WeightedPosetCut.incoming adjacentFlow i ≤ middleCap i := by decide +kernel
  exact WeightedMatchingRepair.repair_single_optimal adjacentFlow kept middleCap 1
    (by decide +kernel) elsewhere sub (fits.1 1).2 (fits.1 1).1

private def forkedFlow (i j : Fin 3) : Nat := if i.val = 0 && 0 < j.val then 1 else 0

private def remainingFlow (i j : Fin 3) : Nat := if i.val = 0 && j.val = 2 then 1 else 0

private def forkedCap (i : Fin 3) : Nat := if i.val = 1 then 0 else 1

private theorem repair_order_limit :
    WeightedMatchingRepair.volume (WeightedMatchingRepair.repair forkedFlow forkedCap) = 0 ∧
      WeightedChainDecomposition.MatchingValid chain forkedCap remainingFlow ∧
      WeightedMatchingRepair.volume remainingFlow = 1 ∧
      (∀ i j, remainingFlow i j ≤ forkedFlow i j) := by
  decide +kernel

private def restartOldWeight (i : Fin 4) : Nat := [3,2,0,6][i.val]
private def restartNewWeight (i : Fin 4) : Nat := [5,6,8,6][i.val]

private def restartCounts : Nat × Nat × Nat × Nat :=
  let old := WeightedAntichain.start chain restartOldWeight chain_order
  let warm := WeightedAntichain.reweight chain_order old restartNewWeight
  let limited := WeightedAntichain.reweightBounded chain_order old restartNewWeight 1
  let fresh := WeightedAntichain.start chain restartNewWeight chain_order
  (warm.optimum.augmentations,limited.abandoned,limited.state.optimum.augmentations,fresh.optimum.augmentations)

set_option maxRecDepth 4096 in
private theorem restartCounts_exact : restartCounts = (5,1,3,3) := by decide +kernel

private abbrev restartWidth : Fin 1 → Nat := fun _ => 41

private def restartItems : List (FixedEnds restartWidth) :=
  [⟨0,⟨0,13⟩,by decide,0,11,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩,
   ⟨0,⟨13,22⟩,by decide,13,20,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩,
   ⟨0,⟨22,33⟩,by decide,22,31,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩,
   ⟨0,⟨33,42⟩,by decide,33,40,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩]

private def repairAndRestart : IO Unit := do
  unless WeightedMatchingRepair.volume (WeightedMatchingRepair.repair adjacentFlow middleCap) == 2 &&
      WeightedMatchingRepair.volume (WeightedMatchingResidual.trim adjacentFlow middleCap) == 0 do
    throw (IO.userError "the two-sided loss example changed")
  let edges : List (Seam restartWidth) := [⟨0,12,0,12⟩,⟨0,21,0,21⟩,⟨0,32,0,32⟩]
  let seen : List (Port restartWidth) := [⟨0,12⟩,⟨0,21⟩,⟨0,32⟩]
  let qs := [2,1,1,1]
  let some p := CoveredWidth.prepare edges restartItems seen
    | throw (IO.userError "rejected four covered pieces")
  let some old := p.start [3,3,9,1] | throw (IO.userError "rejected the initial four-piece state")
  let some warm := old.update qs | throw (IO.userError "ordinary repair failed")
  let some limited := old.update qs (some 1) | throw (IO.userError "limited repair failed")
  let some cold := old.update qs (some 0) | throw (IO.userError "cold restart failed")
  let some repeated := limited.update qs (some 1) | throw (IO.userError "equal-weight reuse failed")
  unless warm.width == 8 && limited.width == 8 && cold.width == 8 && repeated.width == 8 &&
      warm.searched == some 5 && limited.abandoned == 1 && limited.searched == some 3 &&
      cold.abandoned == 0 && cold.searched == some 3 && repeated.abandoned == 0 && repeated.searched.isNone do
    throw (IO.userError "the physical restart sequence did not match its certified comparison chain")
  IO.println "Two-sided capacity reduction kept 2 of 4 old units, while clearing overloaded rows and columns kept 0."
  IO.println "A four-piece update took 5 augmentations with unlimited reuse, or 4 with one speculative attempt and a restart."

def main : IO Unit := do
  small
  wide
  moreRounds
  repairAndRestart
