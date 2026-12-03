import CVLab.FiniteCapacityFlow
import CVLab.ThresholdWeightedProbeCertificate
import CVLab.WeightedPosetCut

namespace CVLab.ThresholdSeamClosure.EndpointSignatures

open FiniteCapacityFlow
open HighLifeRowBlocks.Clause
open IndependentChainConditionalBudget (Layout Port)
open IndependentGliderQueries (Thresholds)

private def activeSignatures (pieces : List (ProbeSignature × Nat)) : Array ProbeSignature :=
  ((pieces.filter fun row => 0 < row.2).map Prod.fst).eraseDups.toArray

private def matchingNetwork (names : Array ProbeSignature) (weights : Array Nat) : Network :=
  let h := names.size
  let source := 2*h
  let sink := source+1
  let large := weights.foldl (· + ·) 1
  Network.ofFn (sink+1) fun i j =>
    if i == source && j < h then weights[j]!
    else if h ≤ i && i < source && j == sink then weights[i-h]!
    else if i < h && h ≤ j && j < source && names[i]!.before names[j-h]! then large
    else 0

private def chainNetwork (weights : Array Nat) (result : Result) : Network :=
  let h := weights.size
  let source := h
  let sink := h+1
  Network.ofFn (h+2) fun i j =>
    if i == source && j < h then result.residual.capacity (h+j) (2*h+1)
    else if i < h && j == sink then result.residual.capacity (2*h) i
    else if i < h && j < h then result.residual.capacity (h+j) i
    else 0

private def chainCover (names : Array ProbeSignature) (initial : Network) : Option (List WeightedChain) := Id.run do
  let h := names.size
  let source := h
  let sink := h+1
  let mut net := initial
  let mut cover := []
  for _ in [:h*h+2*h+1] do
    let search := net.search source sink
    if !search.reached sink then return some cover.reverse
    let some path := search.path source sink | return none
    let copies := net.bottleneck path
    if copies == 0 then return none
    let chain := path.dropLast.map (fun arc => names[arc.2]!)
    cover := ⟨chain,copies⟩::cover
    net := net.subtractPath copies path
  return none

structure WeightedSearchResult where
  certificate : WeightedProbeCertificate
  signatureCount : Nat
  augmentations : Nat

private def proposeCertificate (pieces : List (ProbeSignature × Nat)) : Option WeightedSearchResult := do
  let names := activeSignatures pieces
  let weights := names.map (pieceWeight pieces)
  let h := names.size
  let result ← (matchingNetwork names weights).saturate (2*h) (2*h+1)
  let cover ← chainCover names (chainNetwork weights result)
  let picked := (List.range h).filterMap fun i =>
    if WeightedPosetCut.selected result.cut.reached (fun j => result.cut.reached (h+j)) i then
      some names[i]!
    else none
  return ⟨⟨picked,cover⟩,h,result.augmentations⟩

/-- Search using natural-number capacities, and expose only independently checked certificates. -/
def findWeightedCertificate (pieces : List (ProbeSignature × Nat)) :
    Option { result : WeightedSearchResult // result.certificate.check pieces = true } := do
  let proposal ← proposeCertificate pieces
  if checked : proposal.certificate.check pieces = true then some ⟨proposal,checked⟩ else none

variable {m : Nat} {widths : Fin m → Nat}

/-- Automatic width search on the compressed threshold interface. -/
def findWidth (seams : List (Seam widths)) (outer : List (Port widths)) : Option Nat :=
  (findWeightedCertificate (weightedPieces seams outer)).map fun result => result.val.certificate.bound

theorem findWidth_exact (seams : List (Seam widths)) (layout : Layout widths) (outer : List (Fin layout.size))
    {width : Nat} (found : findWidth seams (outer.map layout.port) = some width) (budget : Nat) :
    (denseRoot seams layout).HasSecondBatchBudget outer budget ↔ width ≤ budget := by
  unfold findWidth at found
  cases search : findWeightedCertificate (weightedPieces seams (outer.map layout.port)) with
  | none => simp [search] at found
  | some result =>
    rw [search] at found
    rw [← Option.some.inj found]
    exact result.val.certificate.budget_exact seams layout outer result.property budget

/-- Each legal first answer admits a fixed list of second reads separating its legal threshold vectors. -/
def PhysicalSecondBatchBudget (seams : List (Seam widths)) (layout : Layout widths) (rule : Rule) (time : Nat)
    (outer : List (Fin layout.size)) (budget : Nat) : Prop :=
  ∀ t : Thresholds widths, Legal seams t →
    ∃ key : List (Fin layout.size), key.length ≤ budget ∧
      ∀ a b : Thresholds widths, Legal seams a → Legal seams b →
        outer.map (evolvedMarkers layout rule time a) = outer.map (evolvedMarkers layout rule time t) →
        outer.map (evolvedMarkers layout rule time b) = outer.map (evolvedMarkers layout rule time t) →
        key.map (evolvedMarkers layout rule time a) = key.map (evolvedMarkers layout rule time b) → a = b

/-- The accepted budget is optimal for physical marker observations at any clock in either rule. -/
theorem findWidth_physical (seams : List (Seam widths)) (layout : Layout widths) (outer : List (Fin layout.size))
    {width : Nat} (found : findWidth seams (outer.map layout.port) = some width) (rule : Rule)
    (supported : rule = life ∨ rule = highLife) (time budget : Nat) :
    PhysicalSecondBatchBudget seams layout rule time outer budget ↔ width ≤ budget := by
  rw [← findWidth_exact seams layout outer found budget]
  let sample := evolvedMarkers layout rule time
  have values (t : Thresholds widths) : sample t = layout.values t := evolvedMarkers_exact layout rule supported time t
  have represented (v : Fin layout.size → Bool) : (denseRoot seams layout).Accepts v ↔
      ∃ t, Legal seams t ∧ sample t = v := by
    simpa only [values] using denseRoot_exact seams layout v
  constructor
  · intro physical v admitted
    obtain ⟨t,legal,rfl⟩ := (represented v).mp admitted
    obtain ⟨key,small,separates⟩ := physical t legal
    refine ⟨key,small,?_⟩
    intro a b fitsA fitsB firstA firstB second
    obtain ⟨ta,legalA,rfl⟩ := (represented a).mp fitsA
    obtain ⟨tb,legalB,rfl⟩ := (represented b).mp fitsB
    exact congrArg sample (separates ta tb legalA legalB firstA firstB second)
  · intro symbolic t legal
    have admitted (u : Thresholds widths) (fits : Legal seams u) : (denseRoot seams layout).Accepts (sample u) :=
      (represented _).mpr ⟨u,fits,rfl⟩
    obtain ⟨key,small,separates⟩ := symbolic (sample t) (admitted t legal)
    refine ⟨key,small,?_⟩
    intro a b legalA legalB firstA firstB second
    have same := separates _ _ (admitted a legalA) (admitted b legalB) firstA firstB second
    rw [values,values] at same
    exact layout.values_injective same

end CVLab.ThresholdSeamClosure.EndpointSignatures
