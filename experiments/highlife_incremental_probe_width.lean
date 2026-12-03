import CVLab.HighLifeSharedProbeSearch
import CVLab.HighLifeProbeSignatureWidth
import CVLab.IndependentChainBudgetAllocation

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause

private def smallGraph (mask : Nat) : List (Clause (Fin 3)) :=
  (([.arrow 0 1, .arrow 0 2, .arrow 1 0, .arrow 1 2, .arrow 2 0, .arrow 2 1] : List (Clause (Fin 3))).zipIdx).filterMap
    fun (e,i) => if mask.testBit i then some e else none

private def explicitWidth {k : Nat} (admitted : List (Fin k → Bool)) (outer : List (Fin k)) : Nat :=
  let keys := (List.range (2^k)).map fun bits => (List.finRange k).filter fun i => bits.testBit i.val
  admitted.foldl (fun worst seed =>
    let fiber := admitted.filter fun v => outer.map v == outer.map seed
    let exact := fun key => fiber.all fun a => fiber.all fun b => key.map a != key.map b ||
      (List.finRange k).map a == (List.finRange k).map b
    let minimum := (keys.filter exact).foldl (fun best key => min best key.length) k
    max worst minimum) 0

private def small : IO Unit := do
  let ports := List.finRange 3
  let samples : List (Fin 3 → Bool) := (List.range 8).map fun bits i => bits.testBit i.val
  let keys := (List.range 8).map fun bits => ports.filter fun i => bits.testBit i.val
  let pins : List (List (Clause (Fin 3))) := [[], [.pin 0 true], [.pin 2 false], [.pin 0 true,.pin 2 false], [.reject]]
  let mut transitions := 0
  let mut optima := 0
  for mask in List.range 64 do
    for fixed in pins do
      let root := summarize (smallGraph mask ++ fixed) id
      have closed : root.Closed := summarize_closed _ _
      let admitted := samples.filter root.check
      if !admitted.isEmpty then
        let reference := keys.map fun key => (key,explicitWidth admitted key)
        for (outer,width) in reference do
          let state := Summary.WidthState.prepare root outer
          unless state.width == width do throw (IO.userError "cold match disagreed with the reference")
          let groups := root.signatureHistogram outer
          unless (groups.map Prod.snd).sum == (root.residualCandidates outer).length &&
              ports.all (fun i =>
                let sig := root.probeSignature outer i
                ProbeSignature.weightOf groups sig == (root.signaturePorts outer sig).length) do
            throw (IO.userError "a signature weight did not preserve multiplicity")
          for p in ports do
            let updated := state.add closed p
            let expected := explicitWidth admitted (p::outer)
            unless updated.state.width == expected &&
                updated.startEdges ≤ state.matching.used && state.matching.used ≤ updated.startEdges+1 &&
                updated.startEdges + updated.rounds == updated.state.matching.used do
              throw (IO.userError s!"incremental optimum disagreed on {mask}, {outer}, {p}")
            transitions := transitions+1
        for cap in List.range 4 do
          let best := root.bestProbes closed cap
          let expected := reference.foldl (fun w (key,n) => if key.length ≤ cap then min w n else w) 3
          unless best.reads.length ≤ cap && best.width == expected &&
              explicitWidth admitted best.reads == expected do
            throw (IO.userError s!"shared search disagreed on {mask}, cap {cap}")
          optima := optima+1
  IO.println s!"Verified {transitions} persistent updates and {optima} first-batch optima against all three-port configurations."

private def spliceFixture : IO Unit := do
  let root := summarize (Chain.clauses 12) id
  have closed : root.Closed := summarize_closed _ _
  let old := Summary.WidthState.prepare root ([2,5,8] : List (Fin 12))
  let new := old.add closed 7
  let alternate := old.add closed 10
  let cold := Summary.WidthState.prepare root ([7,2,5,8] : List (Fin 12))
  unless old.matching.used == 6 && new.startEdges == 5 && new.rounds == 0 &&
      old.matching.owner 7 == some 3 && old.matching.owner 9 == some 7 &&
      new.state.matching.owner 7 == none && new.state.matching.owner 9 == some 3 &&
      new.state.width == cold.width && alternate.state.width ==
        (Summary.WidthState.prepare root ([10,2,5,8] : List (Fin 12))).width do
    throw (IO.userError s!"unexpected splice fixture {old.matching.used}, {new.startEdges}, {new.rounds}, {new.state.width}")
  let repeated := new.state.add closed 7
  unless repeated.state.width == new.state.width && repeated.rounds == 0 && repeated.startEdges == new.state.matching.used do
    throw (IO.userError "an already observed port should preserve matching size")
  IO.println s!"The splice replaced 3 → 7 → 9 with 3 → 9, starting with {new.startEdges} edges and requiring {new.rounds} augmentations. A cold calculation used {cold.matching.used}."

private def three : IO Unit := do
  let root := summarize (Chain.clauses 15) id
  have closed : root.Closed := summarize_closed _ _
  let best := root.bestProbes closed 3
  let expected := IndependentChainConditionalBudget.laneBudget 15 3
  unless best.width == expected && best.reads.length == 3 do
    throw (IO.userError "three-probe optimum disagreed with the exact single-chain bound")
  let ports := List.finRange 15
  let distinctKeys := ports.map (fun a => [a]) ++ ports.flatMap (fun a =>
    (ports.filter (fun b => a.val < b.val)).flatMap fun b =>
      [a,b] :: ((ports.filter (fun c => b.val < c.val)).map (fun c => [a,b,c])))
  let coldRounds := distinctKeys.foldl (fun count outer => count+(Summary.WidthState.prepare root outer).matching.used) 0
  unless best.extensions == distinctKeys.length && best.augmentations < coldRounds do
    throw (IO.userError "prefix reuse did not reduce successful augmentations in the fixture")
  IO.println s!"Three probes at {best.reads} left width {best.width}. Across {best.extensions} extensions, reuse took {best.augmentations} successful augmentations versus {coldRounds} from cold starts."

private def compressed : IO Unit := do
  let root := summarize (Chain.clauses 63) id
  let outer : List (Fin 63) := [15,31,47]
  let groups := root.signatureHistogram outer
  let residual := root.residualCandidates outer
  unless residual.length == 60 && groups.length == 4 && groups.all (fun (_,weight) => weight == 15) do
    throw (IO.userError "signature histogram failed to group the four independent intervals")
  IO.println "Sixty residual ports fell into four signatures of weight fifteen."

def main : IO Unit := do
  small
  spliceFixture
  three
  compressed
