import CVLab.ThresholdWeightedProbeSearch
import CVLab.HighLifeCertifiedProbeWidth
import CVLab.SingleSeamConditionalBudget

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause CVLab.ThresholdSeamClosure
open CVLab.ThresholdSeamClosure.EndpointSignatures
open CVLab.IndependentChainConditionalBudget (Layout Port)
open CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

private abbrev smallWidths : Fin 2 → Nat := fun _ => 2

private def edges : List (Seam smallWidths) :=
  [⟨0,0,1,0⟩,⟨0,0,1,1⟩,⟨0,1,1,0⟩,⟨0,1,1,1⟩,
   ⟨1,0,0,0⟩,⟨1,0,0,1⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩,
   ⟨0,1,0,0⟩,⟨1,1,1,0⟩]

private def small : IO Unit := do
  let layout := Layout.build smallWidths
  let ports := List.finRange layout.size
  let mut compared := 0
  for mask in [:2^edges.length] do
    let selected := edges.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
    let dense := denseRoot selected layout
    for probeBits in [:2^layout.size] do
      let outer := ports.filter fun i => probeBits.testBit i.val
      let named := outer.map layout.port
      let baseline := dense.signatureHistogram outer
      let compressed := weightedPieces selected named
      let all := (baseline.map Prod.fst) ++ (compressed.map Prod.fst)
      unless all.all (fun sig => pieceWeight compressed sig == ProbeSignature.weightOf baseline sig) &&
          ports.all (fun i => dense.probeSignature outer i == signature selected named (layout.name i)) do
        throw (IO.userError s!"endpoint weights diverged for seam mask {mask} and first-batch mask {probeBits}")
      let expected := (dense.widthCertificate (denseRoot_closed selected layout) outer).val.chains.length
      unless width selected named == expected do
        throw (IO.userError s!"automatic weighted width diverged for seam mask {mask} and first-batch mask {probeBits}")
      compared := compared+1
  IO.println s!"Compared {compared} compressed histograms and automatic widths with the dense port reference, including cyclic seams and holes."

private def repeated : IO Unit := do
  let widths : Fin 1 → Nat := fun _ => 8
  let layout := Layout.build widths
  let seams : List (Seam widths) := [⟨0,6,0,2⟩]
  let port : Port widths := ⟨0,4⟩
  let out := (List.finRange layout.size).filter fun i => layout.name i == portName port
  let once := weightedPieces seams [port]
  let twice := weightedPieces seams [port,port]
  unless pieceWeight (weightedPieces seams []) [] == 4 &&
      (once.map Prod.snd).sum == 3 && (twice.map Prod.snd).sum == 3 && out.length == 1 do
    throw (IO.userError "an observed marker inside a hole did not remove its entire class")
  IO.println "A backward seam collapsed five markers into one class. Observing inside it removed that class, even with a repeated probe."

private def physical : IO Unit := do
  let layout := Layout.build smallWidths
  let selected : List (Seam smallWidths) := [⟨0,1,1,0⟩,⟨1,0,0,0⟩]
  let root := denseRoot selected layout
  let ports := List.finRange layout.size
  let keys := (List.range (2^layout.size)).map fun bits => ports.filter fun i => bits.testBit i.val
  for rule in [life,highLife] do
    let mut legalRows : List (Vector Bool layout.size) := []
    for x in List.finRange 3 do
      for y in List.finRange 3 do
        let t : IndependentGliderQueries.Thresholds smallWidths := Fin.cases x fun _ => y
        let expected := selected.all fun e => (t e.src).val > e.trigger.val || (t e.dst).val ≤ e.target.val
        let grid := evolve rule 3 ((IndependentGliderQueries.grid smallWidths t).decode 0)
        let sample := Vector.ofFn fun i =>
          let port := layout.port i
          grid (Glider.marker 3 port.1.val port.2.val)
        unless root.check sample.get == expected do throw (IO.userError "physical markers did not preserve seam admission")
        if expected then legalRows := sample::legalRows
    unless (legalRows.map (fun row => ports.map row.get)).eraseDups.length == legalRows.length do
      throw (IO.userError "distinct legal thresholds shared a full physical marker row")
    for outer in keys do
      let mut worst := 0
      for observed in legalRows do
        let fiber := legalRows.filter fun row => outer.map row.get == outer.map observed.get
        let best := keys.foldl (fun bound key =>
          let values := fiber.map fun row => key.map row.get
          if values.eraseDups.length == fiber.length then min bound key.length else bound) layout.size
        worst := max worst best
      unless width selected (outer.map layout.port) == worst do
        throw (IO.userError "automatic width differed from the optimal keys on actual marker reads")
  IO.println "Compared all nine threshold pairs and optimal keys for all first batches with actual Life and HighLife markers at step three."

private abbrev big : Nat := 2^128-1
private abbrev wideWidths : Fin 2 → Nat := fun _ => big

private def markedL : Port wideWidths := ⟨0,⟨big-2,by decide⟩⟩
private def markedR : Port wideWidths := ⟨1,⟨1,by decide⟩⟩
private def wideSeams : List (Seam wideWidths) := [⟨0,markedL.2,1,markedR.2⟩]
private def wideProbes := [markedL,markedR]
private def widePieces := weightedPieces wideSeams wideProbes

private def ll : ProbeSignature := [(true,false),(true,false)]
private def lh : ProbeSignature := [(false,true),(false,false)]
private def rl : ProbeSignature := [(false,false),(true,false)]
private def rh : ProbeSignature := [(false,true),(false,true)]
private def expectedPieces := [(ll,big-2),(lh,1),(rl,1),(rh,big-2)]

private def wideCertificate : WeightedProbeCertificate :=
  ⟨[ll,rl],[⟨[ll,rh],big-3⟩,⟨[ll,lh],1⟩,⟨[rl,rh],1⟩]⟩

private theorem wide_checked : wideCertificate.check expectedPieces = true := by decide

private theorem wide_bound : wideCertificate.bound = 2^128-2 := by decide

private theorem wide_threshold_budget (b : Nat) :
    SingleSeamConditionalBudget.HasSecondBudget markedL.2 markedR.2 b ↔ 2^128-2 ≤ b := by
  rw [SingleSeamConditionalBudget.secondBudget_exact]
  have budget := SingleSeamConditionalBudget.asymmetric_worst big (by decide)
  change SingleSeamConditionalBudget.worst (⟨big-2,by decide⟩ : Fin big) (⟨1,by decide⟩ : Fin big) ≤ b ↔ _
  rw [budget]
  rfl

private def wide : IO Unit := do
  unless verifyWidth wideSeams wideProbes wideCertificate == some ((2^128 : Nat)-2) &&
      findWidth wideSeams wideProbes == some ((2^128 : Nat)-2) &&
      widePieces == expectedPieces &&
      (verifyWidth wideSeams wideProbes {wideCertificate with cover := wideCertificate.cover.tail}).isNone do
    throw (IO.userError "the compressed certificate failed its size, budget or rejection check")
  IO.println s!"Four weighted pieces certified worst second-batch budget {wideCertificate.bound} on two 128-bit threshold domains."
  let result := (endpointCertificate wideSeams wideProbes).val
  unless width wideSeams wideProbes == 2^128-2 &&
      result.certificate.bound == 2^128-2 && result.signatureCount == 4 &&
      result.certificate.cover.length == 3 do
    throw (IO.userError s!"unexpected wide search result {repr result.certificate}")
  IO.println s!"Automatic search used {result.augmentations} augmentations and {result.certificate.cover.length} weighted chains for the same width."

private theorem no_ports_total : width (widths := fun _ : Fin 0 => 0) [] [] = 0 := by
  let layout := Layout.build (fun _ : Fin 0 => 0)
  have none : weightedPieces (widths := fun _ : Fin 0 => 0) [] [] = [] := rfl
  have empty := (secondBatch_exact [] layout [] 0).mpr (by
    dsimp only
    intro picked _ positive _
    cases picked with
    | nil => exact Nat.le_refl _
    | cons sig rest =>
      have impossible := positive sig List.mem_cons_self
      change 0 < pieceWeight (weightedPieces [] []) sig at impossible
      rw [none] at impossible
      exact False.elim (Nat.lt_irrefl 0 impossible))
  exact Nat.eq_zero_of_le_zero ((width_exact [] layout [] 0).mp empty)

private def noPorts : IO Unit := do
  let result := (endpointCertificate (widths := fun _ : Fin 0 => 0) [] []).val
  unless result.signatureCount == 0 && result.augmentations == 0 &&
      result.certificate.bound == 0 && result.certificate.cover.isEmpty && result.certificate.antichain.isEmpty do
    throw (IO.userError "the empty interface did not produce an empty certificate")
  IO.println "The total solver certified the empty interface without augmenting."

private def centeredProbe : IO Unit := do
  let b := (2 : Nat)^128
  let widths : Fin 1 → Nat := fun _ => 2*b+1
  let midpoint : Port widths := ⟨0,⟨b,by
    change b < 2*b+1
    omega⟩⟩
  unless width (widths := widths) [] [] == 2*b+1 &&
      width [] [midpoint] == b && width [] [midpoint,midpoint] == b do
    throw (IO.userError "the deferred-probe bound failed on the centered lane")
  IO.println "One centered probe cut the width from 2*2^128+1 to 2^128. Repeating it left the width unchanged."

private def rerouting : IO Unit := do
  let big := (2 : Nat)^256
  -- First match 0 → 2. The next path must go through the reverse arc 2 → 0.
  let network := CVLab.FiniteCapacityFlow.Network.ofFn 6 fun i j =>
    if (i,j) ∈ [(4,0),(4,1),(2,5),(3,5)] then big
    else if (i,j) ∈ [(0,2),(0,3),(1,2)] then 2*big+1 else 0
  let some result := network.saturate 4 5 | throw (IO.userError "the rerouting search failed")
  unless result.augmentations == 2 && result.residual.capacity 2 0 == 0 &&
      result.residual.capacity 3 0 == big && result.residual.capacity 2 1 == big do
    throw (IO.userError "the rerouting search retained the wrong flow")
  let signature : ProbeSignature := []
  let some repeated := findWeightedCertificate [(signature,big),(signature,0),(signature,big)]
    | throw (IO.userError "the search rejected duplicate pieces")
  let some empty := findWeightedCertificate [(signature,0)]
    | throw (IO.userError "the search rejected an empty positive support")
  unless repeated.val.signatureCount == 1 && repeated.val.certificate.cover.length == 1 &&
      repeated.val.certificate.bound == 2*big && empty.val.certificate.bound == 0 do
    throw (IO.userError "weight aggregation or empty support failed")
  IO.println "The rerouting case with weight 2^256 canceled the first match in two augmentations. Duplicate and zero-weight pieces checked."

private def residualSearch : IO Unit := do
  let size := 4
  let vertices := List.range size
  let arcs := vertices.flatMap fun a => (vertices.filter (a != ·)).map fun b => (a,b)
  let mut checked := 0
  for mask in [:2^arcs.length] do
    let available := arcs.zipIdx.filterMap fun (arc,k) => if mask.testBit k then some arc else none
    let net := CVLab.FiniteCapacityFlow.Network.ofFn size fun i j =>
      if (i,j) ∈ available then (2 : Nat)^128 else 0
    for source in vertices do
      let mut layers := #[[source]]
      for _ in [:size-1] do
        let previous := layers.back!
        let next := vertices.filter fun v => previous.contains v || previous.any (fun u => available.contains (u,v))
        layers := layers.push next
      for sink in vertices do
        let found := net.search source sink
        match (List.range size).find? (fun layer => layers[layer]!.contains sink) with
        | none =>
          unless vertices.all (fun v => found.reached v == layers.back!.contains v) do
            throw (IO.userError s!"incomplete terminal cut for graph {mask} from {source} to {sink}")
        | some distance =>
          let some path := found.path source sink
            | throw (IO.userError s!"missing reachable path for graph {mask} from {source} to {sink}")
          let mut vertex := source
          unless found.reached sink && path.length == distance do
            throw (IO.userError s!"wrong BFS distance for graph {mask} from {source} to {sink}")
          for (i,j) in path do
            unless vertex == i && available.contains (i,j) do throw (IO.userError "invalid BFS edge")
            vertex := j
          unless vertex == sink do throw (IO.userError "BFS path did not finish at the sink")
        checked := checked+1
  IO.println s!"Compared {checked} residual searches with synchronous reachability layers on four vertices."

private def weightedOrders : IO Unit := do
  let names := List.range 4
  let candidates := names.flatMap fun i => (names.filter (i < ·)).map fun j => (i,j)
  let mut checked := 0
  for mask in [:2^candidates.length] do
    let arcs := candidates.zipIdx.filterMap fun (arc,k) => if mask.testBit k then some arc else none
    let before := fun i j => arcs.contains (i,j)
    if names.all (fun i => names.all (fun j => names.all (fun k =>
        !(before i j && before j k) || before i k))) then
      -- A separate bit pair for each comparison, plus bits distinguishing isolated vertices.
      let signature (i : Nat) : ProbeSignature :=
        (arcs.map fun (u,v) => (i == u,i == v)) ++ names.map (fun j => (i == j,false))
      for bits in [:2^names.length] do
        let weight := fun i => if bits.testBit i then (2 : Nat)^128+i else 1+i
        let pieces := names.map fun i => (signature i,weight i)
        let mut expected := 0
        for subset in [:2^names.length] do
          let pick := names.filter subset.testBit
          if pick.all (fun i => pick.all fun j => !before i j) then
            expected := max expected (pick.map weight).sum
        let some result := findWeightedCertificate pieces | throw (IO.userError "weighted order search failed")
        unless result.val.certificate.bound == expected do
          throw (IO.userError s!"weighted order {mask} with weights {bits} differed from explicit antichains")
        checked := checked+1
  IO.println s!"Compared {checked} weighted orders with explicit antichains on four signatures."

open WeightedChainDecomposition in
private def splitAndMerge : IO Unit := do
  let mass := (2 : Nat)^256
  let before (i j : Fin 4) := decide (i < j)
  let weight (i : Fin 4) := (#[2*mass+2,mass,mass+1,2*mass] : Array Nat)[i.val]!
  let matching (i j : Fin 4) :=
    if (i,j) = (0,2) then mass+1
    else if (i,j) ∈ ([(0,1),(1,3),(2,3)] : List (Fin 4 × Fin 4)) then mass
    else 0
  if order : Order before then
    if valid : MatchingValid before weight matching then
      let flow := Flow.ofMatching weight matching
      let cover := (decompose order flow valid.flow_valid).chains
      let actual := cover.map fun chain => (chain.members.map Fin.val,chain.copies)
      let expected := [([0],1),([0,1,3],mass),([0,2],1),([0,2,3],mass)]
      unless actual == expected do throw (IO.userError s!"unexpected split and merge cover {repr actual}")
      let vertices := List.finRange 4
      let slots := vertices.map Slot.enter ++ vertices.map Slot.exit ++
        vertices.flatMap (fun i => vertices.map (Slot.edge i))
      unless slots.all (fun slot => (cover.map (fun chain => chain.slotWeight slot)).sum == flow.read slot) do
        throw (IO.userError "the split and merge decomposition lost a capacity")
      IO.println "A split and merge with weights at 2^256 used four weighted chains and reconstructed all 24 capacity slots."
    else throw (IO.userError "the split and merge matching did not pass its capacity check")
  else throw (IO.userError "the split and merge order did not pass its order check")

def main : IO Unit := do
  small
  repeated
  physical
  wide
  noPorts
  centeredProbe
  rerouting
  residualSearch
  weightedOrders
  splitAndMerge
