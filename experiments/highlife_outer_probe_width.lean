import CVLab.HighLifeCertifiedProbeWidth
import CVLab.HighLifeOuterProbeChoice
import CVLab.HighLifeSingleProbeBudget
import CVLab.SingleSeamConditionalBudget

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause
open CVLab.IndependentChainConditionalBudget (Layout)
open CVLab.IndependentGliderQueries (Thresholds)
open CVLab.ThresholdSeamClosure
open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

private def subset (k bits : Nat) : List (Fin k) := (List.finRange k).filter (fun i => bits.testBit i.val)

private def graph (bits : Nat) : List (Clause (Fin 3)) :=
  (([.arrow 0 1, .arrow 0 2, .arrow 1 0, .arrow 1 2, .arrow 2 0, .arrow 2 1] : List (Clause (Fin 3))).zipIdx).filterMap
    fun (e,i) => if bits.testBit i then some e else none

private def referenceKey {k : Nat} (inputs : List (Fin k → Bool)) : Nat :=
  let possible := (List.range (2^k)).map (subset k)
  let works := fun key => inputs.all (fun a => inputs.all (fun b =>
    key.map a != key.map b || (List.finRange k).map a == (List.finRange k).map b))
  (possible.filter works).foldl (fun best key => min best key.length) k

private def bipartite : IO Unit := do
  let ports := List.finRange 3
  for bitmap in List.range 512 do
    let g : BipartiteAugmentation.Graph 3 :=
      ⟨ports,finRange_distinct 3,fun l r => bitmap.testBit (3*l.val+r.val)⟩
    let mut optimum := 0
    for code in List.range 64 do
      let edges := ports.filterMap fun r =>
        let digit := code / 4^r.val % 4
        if valid : digit-1 < 3 ∧ digit != 0 then some (⟨digit-1,valid.1⟩,r) else none
      if (edges.map Prod.fst).eraseDups.length == edges.length && edges.all (fun (l,r) => g.edge l r) then
        optimum := max optimum edges.length
    unless (BipartiteAugmentation.maximum g).1.used == optimum do
      throw (IO.userError s!"verified matching disagreed on bipartite mask {bitmap}")
  IO.println "Compared the terminating matcher on all 512 three-by-three bipartite graphs."

private def longAugment : IO Unit := do
  let size := 48
  let names := List.finRange size
  let edges (l r : Fin size) :=
    if l.val+1 == size then r.val == 0 else r.val == l.val || r.val == l.val+1
  let g : BipartiteAugmentation.Graph size := ⟨names,finRange_distinct size,edges⟩
  let result := BipartiteAugmentation.maximum g
  unless result.1.used == size && names.all (fun r =>
      (result.1.owner r).map Fin.val == some (if r.val == 0 then size-1 else r.val-1)) do
    throw (IO.userError "the long alternating path did not reroute every former owner")
  IO.println s!"Rerouted all prior owners to complete a matching of size {size}."

private def tiny : IO Unit := do
  let ports := List.finRange 3
  let settings : List (Fin 3 → Bool) := (List.range 8).map fun v i => v.testBit i.val
  let keys := (List.range 8).map (subset 3)
  let pins : List (List (Clause (Fin 3))) :=
    [[], [.pin 0 true], [.pin 2 false], [.pin 0 true,.pin 2 false], [.reject]]
  let mut checkedFibers := 0
  let mut checkedCertificates := 0
  for bitmap in List.range 64 do
    for chosen in pins do
      let root := summarize (graph bitmap ++ chosen) id
      have closed : root.Closed := summarize_closed _ _
      let admitted := settings.filter root.check
      if !admitted.isEmpty then
        let plan := (WitnessTransfer.identity 3).project root ports
        let mut bestSingle := 3
        let mut bestPair := 3
        for outer in keys do
          let mut width := 0
          for input in admitted do
            let fiber := admitted.filter fun other => outer.map other == outer.map input
            let minimum := referenceKey fiber
            let classes := (root.fiberSummary outer input).freeRepresentatives
            let compiled := plan.specialize root outer input
            unless minimum == classes.length && compiled.key.length == minimum &&
                fiber.all (fun v => compiled.read (compiled.input v) == ports.map v) do
              throw (IO.userError s!"different fiber width for graph {bitmap} and outer {outer}")
            width := max width minimum
            checkedFibers := checkedFibers+1
          for candidate in keys do
            let possible := admitted.any fun value =>
              let reps := (root.fiberSummary outer value).freeRepresentatives
              candidate.all reps.contains
            unless root.checkResidualAntichain outer candidate == possible do
              throw (IO.userError "a proposed antichain disagreed with its finite joint witness")
          let some found := root.findWidthCertificate outer
            | throw (IO.userError s!"certificate search failed on graph {bitmap} and key {outer}")
          let witness := root.residualWitness found.val.antichain
          let verified := root.certifiedWidthCertificate closed outer
          let verifiedWitness := root.residualWitness verified.val.antichain
          unless root.check witness && found.val.chains.length == width &&
              (root.fiberSummary outer witness).freeRepresentatives.length == width &&
              verified.val.check root outer && verified.val.chains.length == width &&
              root.check verifiedWitness && (root.fiberSummary outer verifiedWitness).freeRepresentatives.length == width do
            throw (IO.userError "certificate did not construct a legal worst-case witness")
          if let [only] := outer then
            unless root.worstSingleProbe only == width do
              throw (IO.userError "the one-probe count disagreed with the matching certificate")
            bestSingle := min bestSingle width
          if outer.length ≤ 2 then
            bestPair := min bestPair width
          checkedCertificates := checkedCertificates+1
        let some (p, width) := root.bestSingleProbe | throw (IO.userError "no single probe was selected")
        unless width == bestSingle && root.worstSingleProbe p == bestSingle do
          throw (IO.userError "the chosen first probe was not optimal")
        let (first, chosenWidth) := root.bestTwoProbes closed
        unless first.length ≤ 2 && chosenWidth == bestPair &&
            (root.widthCertificate closed first).val.chains.length == bestPair do
          throw (IO.userError "the chosen two-port plan was not optimal")
  IO.println s!"Compared {checkedFibers} finite fibers, both matchers across {checkedCertificates} certificate cases, and every two-port optimum."

private def alternating : IO Unit := do
  let links : List (Clause (Fin 9)) := [.arrow 0 6,.arrow 6 3,.arrow 6 4,
    .arrow 1 7,.arrow 7 3,.arrow 2 8,.arrow 8 4,.arrow 8 5]
  let root := summarize links id
  have closed : root.Closed := summarize_closed _ _
  let outer : List (Fin 9) := [6,7,8]
  let some found := root.findWidthCertificate outer | throw (IO.userError "alternating path certificate missing")
  let witness := root.residualWitness found.val.antichain
  let wrong : ProbeWidthCertificate 9 := ⟨[0,1],[[],[]]⟩
  let certified := root.certifiedWidthCertificate closed outer
  unless found.val.chains.length == 3 && certified.val.chains.length == 3 &&
      certified.val.check root outer && root.check witness && !wrong.check root outer do
    throw (IO.userError "alternating fixture did not prove the required three-chain bound")
  IO.println s!"Alternating-path fixture produced three chains: {found.val.chains}."

private def directed : IO Unit := do
  let widths := SingleSeamConditionalBudget.widths 5 5
  let layout := Layout.build widths
  let base := layout.root
  let root := MarkerInterface.compile [SingleSeamConditionalBudget.seam (3 : Fin 5) (1 : Fin 5)] [] layout.name
  let ports := List.finRange layout.size
  let plan := (WitnessTransfer.identity layout.size).project root ports
  let first := ports.filter fun i => layout.name i == (0,3) || layout.name i == (1,1)
  let some independent := base.findWidthCertificate first | throw (IO.userError "independent comparison unavailable")
  let some constrained := root.findWidthCertificate first | throw (IO.userError "directed certificate unavailable")
  let mut worst := 0
  let mut count := 0
  for x in List.finRange 6 do
    for y in List.finRange 6 do
      let thresholds : Thresholds widths := Fin.cases x fun _ => y
      let input := layout.values thresholds
      unless root.check input == (!(x.val ≤ 3) || y.val ≤ 1) do
        throw (IO.userError "one-seam admission differs from its threshold relation")
      if root.check input then
        let stage := plan.specialize root first input
        unless stage.read (stage.input input) == ports.map input do
          throw (IO.userError "one-seam compilation changed a legal result")
        for rule in [life,highLife] do
          let stepped := evolve rule 2 ((IndependentGliderQueries.grid widths thresholds).decode 0)
          unless ports.all (fun i => let p := layout.port i; stepped (Glider.marker 2 p.1.val p.2.val) == input i) do
            throw (IO.userError "physical reference disagreed with a named marker")
        worst := max worst stage.key.length
        count := count+1
  unless worst == 4 && worst == SingleSeamConditionalBudget.worst (3 : Fin 5) (1 : Fin 5) &&
      constrained.val.chains.length == worst && independent.val.chains.length == 6 do
    throw (IO.userError "the direction-dependent budget did not decrease from six to four")
  IO.println s!"Checked {count} legal threshold pairs for both rules. One directed seam changed the worst second batch from six to four."
  let n := 2^128-1
  let a : Fin n := ⟨n-2,by decide⟩
  let b : Fin n := ⟨1,by decide⟩
  unless SingleSeamConditionalBudget.worst a b == n-1 do
    throw (IO.userError "the wide endpoint formula disagreed with its closed form")
  IO.println "The same endpoint formula handled two 128-bit threshold domains without constructing the port graph."

private def twoProbes : IO Unit := do
  let root := summarize (Chain.clauses 8) id
  have closed : root.Closed := summarize_closed _ _
  let some (single, one) := root.bestSingleProbe | throw (IO.userError "eight-marker chain has no one-probe plan")
  let (first, two) := root.bestTwoProbes closed
  let family := (List.finRange 8).map fun i => [single,i]
  let some (_, extension) := root.bestOuterAmong closed family | throw (IO.userError "single probe has no extension")
  let zero := summarize ([] : List (Clause (Fin 0))) id
  let without := zero.bestTwoProbes (summarize_closed _ _)
  unless first == [2,5] && one == 4 && two == 2 && extension == 3 && without.1.isEmpty && without.2 == 0 do
    throw (IO.userError "first-batch optimization disagreed with chain interval bounds")
  IO.println "On an eight-marker chain, the best first pair was [2, 5], cutting the worst second batch from four to two. Extending the best single probe needed three."

def main : IO Unit := do
  bipartite
  longAugment
  tiny
  alternating
  directed
  twoProbes
