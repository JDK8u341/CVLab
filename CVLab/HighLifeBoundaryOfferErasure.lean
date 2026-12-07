import CVLab.HighLifeBoundaryLazyPricing
import CVLab.IntervalCoverBatchErasure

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

/-- The two optimal bound values after an offer is removed, with separate
accounting for reuse of the selected tree, tied-split checks, and repricing. -/
structure ErasedRootValues {leaves : Vector (Leaf base) slots} (table : SpanProbeTable leaves classify)
    (available : Nat → Nat → Prop) (memo : BridgeMemo base) where
  lower : IntervalCover.MinimumValue available (table.price memo.cachedTrue) 0 slots
  upper : IntervalCover.MinimumValue available (table.price memo.cachedPossible) 0 slots
  lowerWork : IntervalCover.ErasureWork
  upperWork : IntervalCover.ErasureWork

def ErasedRootValues.lowerReused {leaves : Vector (Leaf base) slots} {table : SpanProbeTable leaves classify}
    {available : Nat → Nat → Prop} {memo : BridgeMemo base}
    (result : ErasedRootValues table available memo) : Bool := result.lowerWork.chosenReused

def ErasedRootValues.upperReused {leaves : Vector (Leaf base) slots} {table : SpanProbeTable leaves classify}
    {available : Nat → Nat → Prop} {memo : BridgeMemo base}
    (result : ErasedRootValues table available memo) : Bool := result.upperWork.chosenReused

/-- Query both root bounds under a hypothetical erasure. The availability
test masks the original lookup, so this operation does not edit its snapshot. -/
def BoundCharts.rootValuesAfterErase {leaves : Vector (Leaf base) (slots+1)} {table : SpanProbeTable leaves classify}
    {offers : CacheOffers leaves} {memo : BridgeMemo base} (charts : BoundCharts table offers memo) (s w : Nat) :
    ErasedRootValues table (offers.withEntry s w none).available memo :=
  let available (i j : Nat) :=
    decidable_of_iff ((offers.lookup i j).isSome = true ∧ (i,j) ≠ (s,w)) (offers.erases s w i j).symm
  let original (i j : Nat) := inferInstanceAs (Decidable ((offers.lookup i j).isSome = true))
  let lp := charts.lowerTerms.price_eq table
  let up := charts.upperTerms.price_eq table
  let lower := (lp.symm ▸ charts.lower : IntervalCover.Chart offers.available (charts.lowerTerms.price table) (slots+1))
    |>.valueAfterCheckingErasure original s w (offers.erases s w)
      (fun _ => IntervalCover.minimize (charts.lowerTerms.price table) available slots)
  let upper := (up.symm ▸ charts.upper : IntervalCover.Chart offers.available (charts.upperTerms.price table) (slots+1))
    |>.valueAfterCheckingErasure original s w (offers.erases s w)
      (fun _ => IntervalCover.minimize (charts.upperTerms.price table) available slots)
  ⟨lp ▸ lower.1,up ▸ upper.1,lower.2,upper.2⟩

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
  simp [rootValuesAfterErase,ErasedRootValues.lowerReused,ErasedRootValues.upperReused]

def CacheOffers.withoutEntries {leaves : Vector (Leaf base) slots} (offers : CacheOffers leaves)
    (keys : List (Nat × Nat)) : CacheOffers leaves :=
  keys.foldl (fun current (s,w) => current.withEntry s w none) offers

theorem CacheOffers.available_withoutEntries {leaves : Vector (Leaf base) slots} (offers : CacheOffers leaves)
    (keys : List (Nat × Nat)) (s w : Nat) :
    (offers.withoutEntries keys).available s w ↔ offers.available s w ∧ (s,w) ∉ keys := by
  induction keys generalizing offers with
  | nil => simp [withoutEntries]
  | cons key rest ih =>
    obtain ⟨x,y⟩ := key
    change ((offers.withEntry x y none).withoutEntries rest).available s w ↔ _
    rw [ih,offers.erases x y s w]
    simp only [List.mem_cons,not_or,and_assoc,ne_eq]

/-- Repair both price bounds against the same batch of forbidden identities.
Actual deletion of the offers is only part of the result's availability type. -/
def BoundCharts.rootValuesAfterEraseMany {leaves : Vector (Leaf base) (slots+1)}
    {table : SpanProbeTable leaves classify} {offers : CacheOffers leaves} {memo : BridgeMemo base}
    (charts : BoundCharts table offers memo) (keys : List (Nat × Nat)) :
    ErasedRootValues table (offers.withoutEntries keys).available memo :=
  let batch := IntervalCover.ErasureBatch.build keys (slots+1)
  have erases (i j : Nat) :
      (offers.withoutEntries keys).available i j ↔ offers.available i j ∧ batch.reject i j = false := by
    rw [offers.available_withoutEntries,batch.reject_false_iff]
  let original (i j : Nat) := inferInstanceAs (Decidable ((offers.lookup i j).isSome = true))
  let lp := charts.lowerTerms.price_eq table
  let up := charts.upperTerms.price_eq table
  let lower := (lp.symm ▸ charts.lower : IntervalCover.Chart offers.available (charts.lowerTerms.price table) (slots+1))
    |>.valueAfterUpdatingBatch original batch erases
  let upper := (up.symm ▸ charts.upper : IntervalCover.Chart offers.available (charts.upperTerms.price table) (slots+1))
    |>.valueAfterUpdatingBatch original batch erases
  ⟨lp ▸ lower.1,up ▸ upper.1,lower.2,upper.2⟩

theorem BoundCharts.rootValuesAfterEraseMany_eq {leaves : Vector (Leaf base) (slots+1)}
    {table : SpanProbeTable leaves classify} {offers : CacheOffers leaves} {memo : BridgeMemo base}
    (charts : BoundCharts table offers memo) (keys : List (Nat × Nat)) :
    let result := charts.rootValuesAfterEraseMany keys
    let rebuilt := BoundCharts.buildDirect table (offers.withoutEntries keys) memo
    result.lower.value = rebuilt.lower.root.value ∧ result.upper.value = rebuilt.upper.root.value :=
  ⟨IntervalCover.MinimumValue.eq_minimum _ _,IntervalCover.MinimumValue.eq_minimum _ _⟩

@[simp] theorem CacheOffers.withoutEntries_append {leaves : Vector (Leaf base) slots}
    (offers : CacheOffers leaves) (first second : List (Nat × Nat)) :
    (offers.withoutEntries first).withoutEntries second = offers.withoutEntries (first++second) := by
  simp [withoutEntries,List.foldl_append]

/-- Persistent prices at fixed physical observations. Each branch owns its
offer set and shares unchanged numeric overrides and the initial charts. -/
structure BoundValueSnapshot {leaves : Vector (Leaf base) slots} (table : SpanProbeTable leaves classify)
    (memo : BridgeMemo base) where
  offers : CacheOffers leaves
  lower : IntervalCover.ValueSnapshot offers.available (table.price memo.cachedTrue) slots
  upper : IntervalCover.ValueSnapshot offers.available (table.price memo.cachedPossible) slots
  lowerTerms : CutCounting memo false
  upperTerms : CutCounting memo true

def BoundCharts.valueSnapshot {leaves : Vector (Leaf base) slots}
    {table : SpanProbeTable leaves classify} {offers : CacheOffers leaves} {memo : BridgeMemo base}
    (charts : BoundCharts table offers memo) : BoundValueSnapshot table memo :=
  ⟨offers,charts.lower.valueSnapshot,charts.upper.valueSnapshot,charts.lowerTerms,charts.upperTerms⟩

structure BoundValueRevision {leaves : Vector (Leaf base) slots} (table : SpanProbeTable leaves classify)
    (memo : BridgeMemo base) where
  snapshot : BoundValueSnapshot table memo
  lowerWork : IntervalCover.ErasureWork
  upperWork : IntervalCover.ErasureWork

def BoundValueSnapshot.eraseBatch {leaves : Vector (Leaf base) slots}
    {table : SpanProbeTable leaves classify} {memo : BridgeMemo base}
    (source : BoundValueSnapshot table memo) (keys : List (Nat × Nat)) : BoundValueRevision table memo :=
  let batch := IntervalCover.ErasureBatch.build keys slots
  let next := source.offers.withoutEntries keys
  have erases (s w : Nat) :
      next.available s w ↔ source.offers.available s w ∧ batch.reject s w = false := by
    rw [source.offers.available_withoutEntries,batch.reject_false_iff]
  let original (s w : Nat) := inferInstanceAs (Decidable ((source.offers.lookup s w).isSome = true))
  let lp := source.lowerTerms.price_eq table
  let up := source.upperTerms.price_eq table
  let lower := (lp.symm ▸ source.lower :
    IntervalCover.ValueSnapshot source.offers.available (source.lowerTerms.price table) slots)
      |>.eraseBatch original batch erases
  let upper := (up.symm ▸ source.upper :
    IntervalCover.ValueSnapshot source.offers.available (source.upperTerms.price table) slots)
      |>.eraseBatch original batch erases
  ⟨⟨next,lp ▸ lower.1,up ▸ upper.1,source.lowerTerms,source.upperTerms⟩,lower.2,upper.2⟩

@[simp] theorem BoundValueSnapshot.eraseBatch_offers {leaves : Vector (Leaf base) slots}
    {table : SpanProbeTable leaves classify} {memo : BridgeMemo base}
    (source : BoundValueSnapshot table memo) (keys : List (Nat × Nat)) :
    (source.eraseBatch keys).snapshot.offers = source.offers.withoutEntries keys := rfl

theorem BoundValueSnapshot.eraseBatch_append_values {leaves : Vector (Leaf base) slots}
    {table : SpanProbeTable leaves classify} {memo : BridgeMemo base} (source : BoundValueSnapshot table memo)
    (first second : List (Nat × Nat)) (s w : Nat) (p : 0 < w) (f : s+w ≤ slots) :
    let sequential := ((source.eraseBatch first).snapshot.eraseBatch second).snapshot
    let combined := (source.eraseBatch (first++second)).snapshot
    (sequential.lower.get s w p f).value = (combined.lower.get s w p f).value ∧
      (sequential.upper.get s w p f).value = (combined.upper.get s w p f).value :=
  ⟨IntervalCover.MinimumValue.value_eq_of_allowed_iff _ _ (by simp),
    IntervalCover.MinimumValue.value_eq_of_allowed_iff _ _ (by simp)⟩

theorem BoundValueSnapshot.eraseBatch_sameKeys_values {leaves : Vector (Leaf base) slots}
    {table : SpanProbeTable leaves classify} {memo : BridgeMemo base} (source : BoundValueSnapshot table memo)
    (first second : List (Nat × Nat)) (sameKeys : ∀ key, key ∈ first ↔ key ∈ second)
    (s w : Nat) (p : 0 < w) (f : s+w ≤ slots) :
    let left := (source.eraseBatch first).snapshot
    let right := (source.eraseBatch second).snapshot
    (left.lower.get s w p f).value = (right.lower.get s w p f).value ∧
      (left.upper.get s w p f).value = (right.upper.get s w p f).value := by
  have sameOffers (i j : Nat) :
      (source.eraseBatch first).snapshot.offers.available i j ↔
        (source.eraseBatch second).snapshot.offers.available i j := by
    simp only [eraseBatch_offers,CacheOffers.available_withoutEntries,sameKeys (i,j)]
  exact ⟨IntervalCover.MinimumValue.value_eq_of_allowed_iff _ _ sameOffers,
    IntervalCover.MinimumValue.value_eq_of_allowed_iff _ _ sameOffers⟩

theorem BoundValueSnapshot.values_eq_rebuild {leaves : Vector (Leaf base) (slots+1)}
    {table : SpanProbeTable leaves classify} {memo : BridgeMemo base} (snapshot : BoundValueSnapshot table memo)
    (s w : Nat) (p : 0 < w) (f : s+w ≤ slots+1) :
    let rebuilt := BoundCharts.buildDirect table snapshot.offers memo
    (snapshot.lower.get s w p f).value = (rebuilt.lower.spanMinimum s w p f).value ∧
      (snapshot.upper.get s w p f).value = (rebuilt.upper.spanMinimum s w p f).value :=
  ⟨IntervalCover.MinimumValue.eq_minimum _ _,IntervalCover.MinimumValue.eq_minimum _ _⟩

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles.JoinPlan
