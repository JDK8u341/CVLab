import CVLab.FiniteCapacityFlow
import CVLab.HighLifeOuterProbeChoice
import CVLab.ThresholdWeightedProbeCertificate
import CVLab.WeightedMatchingResidual

namespace CVLab.ThresholdSeamClosure.EndpointSignatures

open FiniteCapacityFlow
open HighLifeRowBlocks.Clause
open IndependentChainConditionalBudget (Layout Port)
open IndependentGliderQueries (Thresholds)

private def activeSignatures (pieces : List (ProbeSignature × Nat)) : Array ProbeSignature :=
  ((pieces.filter fun row => 0 < row.2).map Prod.fst).eraseDups.toArray

private theorem active_exact (pieces : List (ProbeSignature × Nat)) (sig : ProbeSignature) :
    sig ∈ activeSignatures pieces ↔ 0 < pieceWeight pieces sig := by
  rw [← Array.mem_toList]
  change sig ∈ ((pieces.filter fun row => 0 < row.2).map Prod.fst).eraseDups ↔ _
  simp [List.eraseDups,eraseDupsLoop_member,pieceWeight_positive, and_assoc, and_left_comm, eq_comm]

private theorem active_positive (pieces : List (ProbeSignature × Nat)) (i : Fin (activeSignatures pieces).size) :
    0 < pieceWeight pieces (activeSignatures pieces)[i.val] := by
  exact (active_exact pieces _).mp (Array.mem_iff_getElem.mpr ⟨i.val,i.isLt,rfl⟩)

private def nameAt (names : Array ProbeSignature) (i : Fin names.size) : ProbeSignature := names[i.val]

private theorem active_injective (pieces : List (ProbeSignature × Nat)) (i j : Fin (activeSignatures pieces).size)
    (same : nameAt (activeSignatures pieces) i = nameAt (activeSignatures pieces) j) : i = j := by
  let names := activeSignatures pieces
  have distinct : names.toList.Nodup := eraseDupsLoop_distinct _ [] List.Pairwise.nil
  have noCollision := List.pairwise_iff_getElem.mp distinct
  have hi : i.val < names.toList.length := by simp [names]
  have hj : j.val < names.toList.length := by simp [names]
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact False.elim ((noCollision _ _ hi hj lt) same)
  · exact eq
  · exact False.elim ((noCollision _ _ hj hi gt) same.symm)

private def signatureBefore (names : Array ProbeSignature) (i j : Fin names.size) : Bool :=
  (nameAt names i).before (nameAt names j)

private def decideOrder (names : Array ProbeSignature) : Decidable (WeightedChainDecomposition.Order (signatureBefore names)) :=
  let comparison : Vector (Vector Bool names.size) names.size :=
    Vector.ofFn fun i => Vector.ofFn fun j => signatureBefore names i j
  let cached := fun i j => (comparison.get i).get j
  decidable_of_iff (WeightedChainDecomposition.Order cached) (by
    have same : cached = signatureBefore names := by
      funext i j
      simp [cached,comparison,Vector.get,Vector.getElem_ofFn]
    rw [same])

open WeightedChainDecomposition (Order MatchingValid WeightedPath Flow decompose)

private def describe (names : Array ProbeSignature) (chain : WeightedPath names.size) : WeightedChain :=
  ⟨chain.members.map (nameAt names),chain.copies⟩

private def assemble (names : Array ProbeSignature) (weight : Fin names.size → Nat)
    (order : Order (signatureBefore names)) (result : Result)
    (valid : MatchingValid (signatureBefore names) weight
      (WeightedMatchingResidual.matching result.residual names.size)) : WeightedProbeCertificate :=
  let flow := Flow.ofMatching weight (WeightedMatchingResidual.matching result.residual names.size)
  let decomposition := decompose order flow valid.flow_valid
  let picked := (List.finRange names.size).filter (WeightedMatchingResidual.picked result.cut.reached)
  ⟨picked.map (nameAt names),decomposition.chains.map (describe names)⟩

private theorem masked_sum (xs : List α) (weight : α → Nat) (keep : α → Bool) :
    ((xs.filter keep).map weight).sum = (xs.map (fun i => WeightedPosetCut.mask (keep i) (weight i))).sum := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    cases hit : keep i <;> simp [hit,WeightedPosetCut.mask,ih]

private theorem assemble_valid (pieces : List (ProbeSignature × Nat))
    (order : Order (signatureBefore (activeSignatures pieces))) (result : Result)
    (coherent : WeightedMatchingResidual.Consistent result.residual (signatureBefore (activeSignatures pieces))
      (fun i => pieceWeight pieces (nameAt (activeSignatures pieces) i)))
    (closed : WeightedMatchingResidual.ClosedCut (activeSignatures pieces).size result.residual result.cut.reached) :
    (assemble (activeSignatures pieces) (fun i => pieceWeight pieces (nameAt (activeSignatures pieces) i))
      order result coherent.valid).Valid pieces := by
  let names := activeSignatures pieces
  let weight (i : Fin names.size) := pieceWeight pieces (nameAt names i)
  let keep := WeightedMatchingResidual.picked (n := names.size) result.cut.reached
  let orderCut := coherent.toCut order (active_positive pieces) closed
  let chosen := (List.finRange names.size).filter keep
  let flow := Flow.ofMatching weight (WeightedMatchingResidual.matching result.residual names.size)
  let decomposition := decompose order flow coherent.valid.flow_valid
  have member (sig : ProbeSignature) (used : sig ∈ chosen.map (nameAt names)) :
      ∃ i : Fin names.size, keep i = true ∧ nameAt names i = sig := by
    obtain ⟨i,used,same⟩ := List.mem_map.mp used
    exact ⟨i,(List.mem_filter.mp used).2,same⟩
  change (WeightedProbeCertificate.mk (chosen.map (nameAt names)) (decomposition.chains.map (describe names))).Valid pieces
  unfold WeightedProbeCertificate.Valid
  simp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [WeightedProbeCertificate.bound,List.map_map]
    change (chosen.map weight).sum = (decomposition.chains.map WeightedPath.copies).sum
    rw [masked_sum]
    exact (coherent.valid.cover_matches_cut order orderCut).symm
  · exact ((finRange_distinct _).filter _).map _ (fun i j diff same => diff (active_injective pieces i j same))
  · intro sig used
    obtain ⟨i,_,rfl⟩ := member sig used
    exact active_positive pieces i
  · intro a usedA b usedB
    obtain ⟨i,chosenI,rfl⟩ := member a usedA
    obtain ⟨j,chosenJ,rfl⟩ := member b usedB
    exact orderCut.antichain chosenI chosenJ
  · intro chain used
    obtain ⟨path,listed,rfl⟩ := List.mem_map.mp used
    exact (decomposition.ordered path listed).map (nameAt names) (fun _ _ same => same)
  · intro sig
    by_cases positive : 0 < pieceWeight pieces sig
    · obtain ⟨idx,bound,same⟩ := Array.mem_iff_getElem.mp ((active_exact pieces _).mpr positive)
      let i : Fin names.size := ⟨idx,bound⟩
      change nameAt names i = sig at same
      subst sig
      have charge (chain : WeightedPath names.size) :
          ((describe names chain).members.contains (nameAt names i)) = true ↔ i ∈ chain.members := by
        rw [List.contains_iff_mem]
        change nameAt names i ∈ chain.members.map (nameAt names) ↔ _
        constructor
        · intro used
          obtain ⟨j,inner,eq⟩ := List.mem_map.mp used
          exact active_injective pieces j i eq ▸ inner
        · exact List.mem_map_of_mem
      unfold coverWeight
      rw [List.map_map]
      have counts : (fun chain : WeightedPath names.size =>
          if (describe names chain).members.contains (nameAt names i) then (describe names chain).copies else 0) =
          fun chain => chain.coverage i := by
        funext chain
        by_cases used : i ∈ chain.members
        · rw [if_pos ((charge chain).mpr used),WeightedPath.coverage,if_pos used]
          rfl
        · rw [if_neg (fun hit => used ((charge chain).mp hit)),WeightedPath.coverage,if_neg used]
      simp only [Function.comp_def,counts]
      exact Nat.le_of_eq (coherent.valid.cover_exact order i).symm
    · have zero := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt positive)
      rw [zero]
      exact Nat.zero_le _

structure WeightedSearchResult where
  certificate : WeightedProbeCertificate
  signatureCount : Nat
  augmentations : Nat

private def indexedWeights (pieces : List (ProbeSignature × Nat)) (names : Array ProbeSignature) : Fin names.size → Nat :=
  let weights := names.map (pieceWeight pieces)
  fun i => weights[i.val]'(by simp [weights,i.isLt])

private theorem indexedWeights_exact (pieces : List (ProbeSignature × Nat)) (names : Array ProbeSignature) :
    indexedWeights pieces names = fun i => pieceWeight pieces (nameAt names i) := by
  funext i
  simp [indexedWeights,nameAt]

private def capacitySearch (names : Array ProbeSignature) (weight : Fin names.size → Nat) : Option Result :=
  let h := names.size
  let initial := WeightedMatchingResidual.initial (signatureBefore names) weight
  initial.saturate (WeightedMatchingResidual.source h) (WeightedMatchingResidual.sink h)

/-- The bounded capacity search returned a coherent residual network and a closed source side. -/
def HasTerminalCut (pieces : List (ProbeSignature × Nat)) : Prop :=
  let names := activeSignatures pieces
  let weight := indexedWeights pieces names
  ∃ result, capacitySearch names weight = some result ∧
    WeightedMatchingResidual.Consistent result.residual (signatureBefore names) weight ∧
    WeightedMatchingResidual.ClosedCut names.size result.residual result.cut.reached

/-- The executable search guarantees the reachability part of terminal-cut validity on every return. -/
theorem hasTerminalCut_iff_consistent (pieces : List (ProbeSignature × Nat)) :
    HasTerminalCut pieces ↔
      let names := activeSignatures pieces
      let weight := indexedWeights pieces names
      ∃ result, capacitySearch names weight = some result ∧
        WeightedMatchingResidual.Consistent result.residual (signatureBefore names) weight := by
  constructor
  · rintro ⟨result,found,consistent,_⟩
    exact ⟨result,found,consistent⟩
  · rintro ⟨result,found,consistent⟩
    exact ⟨result,found,consistent,WeightedMatchingResidual.initial_saturate_closed _ _ found⟩

/-- A returned network supplies the terminal-cut invariants. -/
theorem hasTerminalCut_iff_returns (pieces : List (ProbeSignature × Nat)) :
    HasTerminalCut pieces ↔
      let names := activeSignatures pieces
      ∃ result, capacitySearch names (indexedWeights pieces names) = some result := by
  rw [hasTerminalCut_iff_consistent]
  constructor
  · rintro ⟨result,found,_⟩
    exact ⟨result,found⟩
  · rintro ⟨result,found⟩
    exact ⟨result,found,WeightedMatchingResidual.initial_saturate_consistent _ _ found⟩

theorem hasTerminalCut (pieces : List (ProbeSignature × Nat)) : HasTerminalCut pieces := by
  rw [hasTerminalCut_iff_returns]
  exact WeightedMatchingResidual.initial_saturates _ _

def supportSize (pieces : List (ProbeSignature × Nat)) : Nat := (activeSignatures pieces).size

def activeWeight (pieces : List (ProbeSignature × Nat)) : Nat :=
  WeightedPosetCut.total (indexedWeights pieces (activeSignatures pieces))

theorem hasTerminalCut_of_weight_le (pieces : List (ProbeSignature × Nat))
    (enough : activeWeight pieces ≤ (2*supportSize pieces+2)^3) : HasTerminalCut pieces := by
  rw [hasTerminalCut_iff_returns]
  apply WeightedMatchingResidual.initial_saturates_of_small_weight
  exact enough

private def proposeCertificate (pieces : List (ProbeSignature × Nat))
    (order : WeightedChainDecomposition.Order (signatureBefore (activeSignatures pieces))) :
    Option WeightedSearchResult :=
  let names := activeSignatures pieces
  let weight := indexedWeights pieces names
  match found : capacitySearch names weight with
  | none => none
  | some result =>
    let invariant := WeightedMatchingResidual.initial_saturate_consistent (signatureBefore names) weight found
    some ⟨assemble names weight order result invariant.valid,names.size,result.augmentations⟩

private def findWithOrder (pieces : List (ProbeSignature × Nat))
    (order : WeightedChainDecomposition.Order (signatureBefore (activeSignatures pieces))) :
    Option { result : WeightedSearchResult // result.certificate.check pieces = true } := do
  let proposal ← proposeCertificate pieces order
  if checked : proposal.certificate.check pieces = true then some ⟨proposal,checked⟩ else none

private theorem findWithOrder_of_terminal (pieces : List (ProbeSignature × Nat))
    (order : Order (signatureBefore (activeSignatures pieces))) (terminal : HasTerminalCut pieces) :
    ∃ accepted, findWithOrder pieces order = some accepted := by
  obtain ⟨result,found,coherent,closed⟩ := terminal
  let names := activeSignatures pieces
  let weight := indexedWeights pieces names
  have proposed : proposeCertificate pieces order =
      some ⟨assemble names weight order result coherent.valid,names.size,result.augmentations⟩ := by
    have hit : capacitySearch names weight = some result := found
    unfold proposeCertificate
    dsimp only
    split
    · rename_i absent
      rw [show capacitySearch (activeSignatures pieces) (indexedWeights pieces (activeSignatures pieces)) = some result
        from hit] at absent
      contradiction
    · rename_i value present
      have same : value = result := Option.some.inj (present.symm.trans hit)
      subst value
      rfl
  have assembleValid : (assemble names weight order result coherent.valid).Valid pieces := by
    have bridge (w : Fin names.size → Nat) (same : w = fun i => pieceWeight pieces (nameAt names i))
        (coherence : WeightedMatchingResidual.Consistent result.residual (signatureBefore names) w) :
        (assemble names w order result coherence.valid).Valid pieces := by
      subst w
      exact assemble_valid pieces order result coherence closed
    exact bridge weight (indexedWeights_exact pieces names) coherent
  have checked := (WeightedProbeCertificate.check_exact _ _).mpr assembleValid
  unfold findWithOrder
  rw [proposed]
  simp [checked]

/-- Search a finite weighted strict order, and expose only independently checked certificates. -/
def findWeightedCertificate (pieces : List (ProbeSignature × Nat)) :
    Option { result : WeightedSearchResult // result.certificate.check pieces = true } :=
  letI := decideOrder (activeSignatures pieces)
  if order : WeightedChainDecomposition.Order (signatureBefore (activeSignatures pieces)) then
    findWithOrder pieces order
  else none

variable {m : Nat} {widths : Fin m → Nat}

private theorem endpointOrder (seams : List (Seam widths)) (outer : List (Port widths)) :
    WeightedChainDecomposition.Order (signatureBefore (activeSignatures (weightedPieces seams outer))) := by
  let weight := weightedPieces seams outer
  have properties := weightedOrder seams outer
  refine ⟨fun i => properties.1 _ (active_positive weight i),fun {i j k} => ?_⟩
  exact properties.2 _ _ _ (active_positive weight i) (active_positive weight j) (active_positive weight k)

/-- The endpoint support has a proven strict order and needs no runtime order test. -/
def findEndpointCertificate (seams : List (Seam widths)) (outer : List (Port widths)) :
    Option { result : WeightedSearchResult // result.certificate.check (weightedPieces seams outer) = true } :=
  findWithOrder (weightedPieces seams outer) (endpointOrder seams outer)

theorem findEndpointCertificate_of_terminal (seams : List (Seam widths)) (outer : List (Port widths))
    (terminal : HasTerminalCut (weightedPieces seams outer)) :
    ∃ accepted, findEndpointCertificate seams outer = some accepted :=
  findWithOrder_of_terminal _ (endpointOrder seams outer) terminal

theorem findEndpointCertificate_total (seams : List (Seam widths)) (outer : List (Port widths)) :
    ∃ accepted, findEndpointCertificate seams outer = some accepted :=
  findEndpointCertificate_of_terminal seams outer (hasTerminalCut _)

/-- A checked certificate for every endpoint interface, including empty support. -/
def endpointCertificate (seams : List (Seam widths)) (outer : List (Port widths)) :
    { result : WeightedSearchResult // result.certificate.check (weightedPieces seams outer) = true } :=
  (findEndpointCertificate seams outer).get (Option.isSome_iff_exists.mpr (findEndpointCertificate_total seams outer))

theorem findEndpointCertificate_eq (seams : List (Seam widths)) (outer : List (Port widths)) :
    findEndpointCertificate seams outer = some (endpointCertificate seams outer) :=
  Option.eq_some_iff_get_eq.mpr ⟨_,rfl⟩

/-- Automatic width search on the compressed threshold interface. -/
def findWidth (seams : List (Seam widths)) (outer : List (Port widths)) : Option Nat :=
  (findEndpointCertificate seams outer).map fun result => result.val.certificate.bound

/-- Exact fixed-first-batch width from compressed endpoint data. -/
def width (seams : List (Seam widths)) (outer : List (Port widths)) : Nat :=
  (endpointCertificate seams outer).val.certificate.bound

theorem findWidth_eq (seams : List (Seam widths)) (outer : List (Port widths)) :
    findWidth seams outer = some (width seams outer) := by
  rw [findWidth,findEndpointCertificate_eq]
  rfl

theorem findWidth_of_weight_le (seams : List (Seam widths)) (outer : List (Port widths))
    (enough : activeWeight (weightedPieces seams outer) ≤ (2*supportSize (weightedPieces seams outer)+2)^3) :
    ∃ width, findWidth seams outer = some width := by
  obtain ⟨result,found⟩ := findEndpointCertificate_of_terminal seams outer (hasTerminalCut_of_weight_le _ enough)
  exact ⟨result.val.certificate.bound,by simp [findWidth,found]⟩

theorem findWidth_exact (seams : List (Seam widths)) (layout : Layout widths) (outer : List (Fin layout.size))
    {width : Nat} (found : findWidth seams (outer.map layout.port) = some width) (budget : Nat) :
    (denseRoot seams layout).HasSecondBatchBudget outer budget ↔ width ≤ budget := by
  unfold findWidth at found
  cases search : findEndpointCertificate seams (outer.map layout.port) with
  | none => simp [search] at found
  | some result =>
    rw [search] at found
    rw [← Option.some.inj found]
    exact result.val.certificate.budget_exact seams layout outer result.property budget

theorem width_exact (seams : List (Seam widths)) (layout : Layout widths) (outer : List (Fin layout.size))
    (budget : Nat) :
    (denseRoot seams layout).HasSecondBatchBudget outer budget ↔ width seams (outer.map layout.port) ≤ budget :=
  findWidth_exact seams layout outer (findWidth_eq seams _) budget

theorem width_defer_probe (seams : List (Seam widths)) (layout : Layout widths)
    (outer : List (Fin layout.size)) (p : Fin layout.size) :
    width seams (outer.map layout.port) ≤ 2 * width seams (layout.port p :: outer.map layout.port) + 1 := by
  let b := width seams (layout.port p :: outer.map layout.port)
  have excess : (denseRoot seams layout).HasSecondBatchBudget (p::outer) b :=
    (width_exact seams layout (p::outer) b).mpr (Nat.le_refl _)
  exact (width_exact seams layout outer _).mp excess.defer_probe

theorem width_mono_outer (seams : List (Seam widths)) (layout : Layout widths)
    {small large : List (Fin layout.size)} (included : ∀ i ∈ small, i ∈ large) :
    width seams (large.map layout.port) ≤ width seams (small.map layout.port) :=
  (width_exact seams layout large _).mp (((width_exact seams layout small _).mpr (Nat.le_refl _)).mono_outer included)

/-- A lower bound for pruning any first-batch extension with a given number of remaining reads. -/
theorem width_defer_probes (seams : List (Seam widths)) (layout : Layout widths)
    (outer extra : List (Fin layout.size)) :
    width seams (outer.map layout.port)+1 ≤
      2^extra.length * (width seams ((extra++outer).map layout.port)+1) := by
  induction extra with
  | nil => simp
  | cons p tail ih =>
    have bound := width_defer_probe seams layout (tail++outer) p
    have raised : width seams ((tail++outer).map layout.port)+1 ≤
        2*(width seams (layout.port p :: (tail++outer).map layout.port)+1) := by omega
    have propagated := Nat.le_trans ih (Nat.mul_le_mul_left (2^tail.length) raised)
    simpa [Nat.pow_succ,Nat.mul_assoc] using propagated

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

/-- Total endpoint computation gives the exact physical budget for either rule at any clock. -/
theorem width_physical (seams : List (Seam widths)) (layout : Layout widths) (outer : List (Fin layout.size))
    (rule : Rule) (supported : rule = life ∨ rule = highLife) (time budget : Nat) :
    PhysicalSecondBatchBudget seams layout rule time outer budget ↔ width seams (outer.map layout.port) ≤ budget :=
  findWidth_physical seams layout outer (findWidth_eq seams _) rule supported time budget

end CVLab.ThresholdSeamClosure.EndpointSignatures
