import CVLab.HighLifeBoundaryLazyPricing
import CVLab.IntervalCoverErasure

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles.JoinPlan

variable {k slots : Nat} {base : ClosedView k} {classify : Fin k → Nat}

theorem CacheOffers.erases {leaves : Vector (Leaf base) slots} (offers : CacheOffers leaves) (s w : Nat) :
    IntervalCover.Erases offers.available (offers.withEntry s w none).available s w := by
  intro i j
  by_cases same : (i,j) = (s,w)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    simp [available]
  · have different : i ≠ s ∨ j ≠ w := by
      by_cases start : i = s
      · exact .inr (fun width => same (Prod.ext start width))
      · exact .inl start
    change ((offers.withEntry s w none).lookup i j).isSome = true ↔ _
    rw [lookup_withEntry_other offers s w i j none different]
    exact ⟨fun hit => ⟨hit,same⟩,And.left⟩

/-- The two optimal bound values after an offer is removed. Each flag reports
whether certifying that bound needed only its previously chosen root tree. -/
structure ErasedRootValues {leaves : Vector (Leaf base) slots} (table : SpanProbeTable leaves classify)
    (available : Nat → Nat → Prop) (memo : BridgeMemo base) where
  lower : IntervalCover.MinimumValue available (table.price memo.cachedTrue) 0 slots
  upper : IntervalCover.MinimumValue available (table.price memo.cachedPossible) 0 slots
  lowerReused : Bool
  upperReused : Bool

/-- Query both root bounds under a hypothetical erasure. The availability
test masks the original lookup, so this operation does not edit its snapshot. -/
def BoundCharts.rootValuesAfterErase {leaves : Vector (Leaf base) (slots+1)} {table : SpanProbeTable leaves classify}
    {offers : CacheOffers leaves} {memo : BridgeMemo base} (charts : BoundCharts table offers memo) (s w : Nat) :
    ErasedRootValues table (offers.withEntry s w none).available memo :=
  let available (i j : Nat) :=
    decidable_of_iff ((offers.lookup i j).isSome = true ∧ (i,j) ≠ (s,w)) (offers.erases s w i j).symm
  let lower := charts.lower.root.valueAfterErase s w (offers.erases s w)
    (fun _ => charts.lowerTerms.price_eq table ▸ IntervalCover.minimize (charts.lowerTerms.price table) available slots)
  let upper := charts.upper.root.valueAfterErase s w (offers.erases s w)
    (fun _ => charts.upperTerms.price_eq table ▸ IntervalCover.minimize (charts.upperTerms.price table) available slots)
  ⟨lower.1,upper.1,lower.2,upper.2⟩

theorem BoundCharts.rootValuesAfterErase_eq {leaves : Vector (Leaf base) (slots+1)}
    {table : SpanProbeTable leaves classify} {offers : CacheOffers leaves} {memo : BridgeMemo base}
    (charts : BoundCharts table offers memo) (s w : Nat) :
    let result := charts.rootValuesAfterErase s w
    let rebuilt := BoundCharts.buildDirect table (offers.withEntry s w none) memo
    result.lower.value = rebuilt.lower.root.value ∧ result.upper.value = rebuilt.upper.root.value :=
  ⟨IntervalCover.MinimumValue.eq_minimum _ _,IntervalCover.MinimumValue.eq_minimum _ _⟩

theorem BoundCharts.rootValuesAfterErase_reuse {leaves : Vector (Leaf base) (slots+1)}
    {table : SpanProbeTable leaves classify} {offers : CacheOffers leaves} {memo : BridgeMemo base}
    (charts : BoundCharts table offers memo) (s w : Nat) :
    let result := charts.rootValuesAfterErase s w
    result.lowerReused = !charts.lower.root.tree.usesCache s w ∧
    result.upperReused = !charts.upper.root.tree.usesCache s w := by
  simp [rootValuesAfterErase]

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles.JoinPlan
