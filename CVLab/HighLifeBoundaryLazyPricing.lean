import CVLab.HighLifeBoundaryMixedJoin
import CVLab.HighLifeBoundaryCutCounts
import CVLab.IntervalCoverPremium
import CVLab.IntervalCacheWindows

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
namespace JoinPlan

variable {k n slots : Nat} {base : ClosedView k} {classify : Fin k → Nat}

/-- Two optimal tables sandwich the true minimum. The optimistic witness
is used to choose which unresolved physical key to read next. -/
structure MixedBounds (allowed : Nat → Nat → Prop) (price : Nat → Nat → Nat → Nat) (slots : Nat) where
  lower : Nat
  upper : Nat
  optimistic : IntervalCover allowed 0 slots
  conservative : IntervalCover allowed 0 slots
  lowerValid : ∀ other : IntervalCover allowed 0 slots, lower ≤ other.cost price
  upperValid : conservative.cost price ≤ upper

private abbrev ScopedReach {leaves : Vector (Leaf base) slots} (offers : CacheOffers leaves) :=
  Subtype (fun _ : WindowCacheReach offers.spans slots => offers.recordsExact = true)

private def buildScopedReach {leaves : Vector (Leaf base) slots} (offers : CacheOffers leaves)
    (spans : List (Nat × Nat)) (same : spans = offers.spans) : Option (ScopedReach offers) :=
  if 1 < offers.atomCap then
    if recorded : offers.recordsExact then
      some ⟨same ▸ WindowCacheReach.build spans slots,recorded⟩
    else none
  else none

structure BoundCharts {leaves : Vector (Leaf base) slots} (table : SpanProbeTable leaves classify)
    (offers : CacheOffers leaves) (memo : BridgeMemo base) where
  lower : IntervalCover.Chart offers.available (table.price memo.cachedTrue) slots
  upper : IntervalCover.Chart offers.available (table.price memo.cachedPossible) slots
  lowerTerms : CutCounting memo false
  upperTerms : CutCounting memo true
  layout : IntervalCacheLayout offers.spans slots
  private windowIndex : Option (ScopedReach offers)

def BoundCharts.buildDirect {leaves : Vector (Leaf base) (slots+1)} (table : SpanProbeTable leaves classify)
    (offers : CacheOffers leaves) (memo : BridgeMemo base) : BoundCharts table offers memo :=
  let spans := offers.spans
  let available (s l : Nat) := inferInstanceAs (Decidable ((offers s l).isSome = true))
  ⟨IntervalCover.Chart.build (table.price memo.cachedTrue) available slots,
    IntervalCover.Chart.build (table.price memo.cachedPossible) available slots,
    CutCounting.build memo false,CutCounting.build memo true,IntervalCacheLayout.build spans (slots+1),buildScopedReach offers spans rfl⟩

/-- Initialize exact bounds from observed-key terms and class counts, with
direct product enumeration available for small candidate sets. -/
def BoundCharts.build {leaves : Vector (Leaf base) (slots+1)} (table : SpanProbeTable leaves classify)
    (offers : CacheOffers leaves) (memo : BridgeMemo base) : BoundCharts table offers memo :=
  let spans := offers.spans
  let available (s l : Nat) := inferInstanceAs (Decidable ((offers s l).isSome = true))
  let lower := CutCounting.build memo false
  let upper := CutCounting.build memo true
  ⟨(lower.price_eq table) ▸ IntervalCover.Chart.build (lower.price table) available slots,
    (upper.price_eq table) ▸ IntervalCover.Chart.build (upper.price table) available slots,lower,upper,IntervalCacheLayout.build spans (slots+1),buildScopedReach offers spans rfl⟩

private theorem lowerPrice_le_after {leaves : Vector (Leaf base) slots} (table : SpanProbeTable leaves classify)
    (memo : BridgeMemo base) (key : Edge k) (probe : memo.Batch [key]) (verified : probe = memo.batch [key])
    (truth : base.reaches key.1 key.2 = true) (s l r : Nat) :
    table.price memo.cachedTrue s l r ≤ table.price probe.next.cachedTrue s l r := by
  have groups : (table.keys s l r).countP memo.cachedTrue ≤ (table.keys s l r).countP probe.next.cachedTrue := by
    apply List.countP_mono_left
    intro other _ hit
    by_cases same : other = key
    · subst other
      have known := (probe.membership key).mpr (.inr (by simp))
      exact (probe.next.cachedTrue_of_present key known).trans truth
    · have stable := (memo.singleton_other key other same).1
      have priceSame : memo.cachedTrue other = probe.next.cachedTrue other := by simpa only [verified] using stable
      exact priceSame.symm.trans hit
  exact Nat.mul_le_mul groups groups

private def separatedPriceRise {leaves : Vector (Leaf base) slots} (table : SpanProbeTable leaves classify)
    (offers : CacheOffers leaves) (layout : IntervalCacheLayout offers.spans slots)
    (windowIndex : Option (ScopedReach offers)) (key : Edge k)
    (marks : IntervalMarkCounts.Prefix (keyMark leaves key) slots)
    (cls : classify key.1 = classify key.2)
    (before after : Edge k → Bool) (stable : ∀ other, other ≠ key → before other = after other)
    (oldBit : before key = false) (newBit : after key = true)
    (monotone : ∀ s l r, table.price before s l r ≤ table.price after s l r) :
    IntervalCover.PriceRise offers.available (table.price before) (table.price after) slots :=
  let index := layout.windowMarks (fun i => decide (0 < marks.query i 1))
  let scopedPair (s w : Nat) :=
    match windowIndex with
    | none => false
    | some ready => (index.unhiddenPairWithin ready.val s w).isSome
  let bonus (s w : Nat) :=
    let groups := index.query s w
    if 1 < groups then 4*(groups-1)
    else if (index.unhiddenPair s w).isSome || scopedPair s w then 4 else 0
  ⟨bonus,fun {s w} fits tree => by
    have nonempty := tree.positive
    let start : Fin slots := ⟨s,by omega⟩
    have markSound (i : Nat) (valid : i < slots) (seen : decide (0 < marks.query i 1) = true) :
        keyMark leaves key i = true := by
      have active := of_decide_eq_true seen
      rw [marks.query_eq (by omega : i+1 ≤ slots)] at active
      cases mark : keyMark leaves key i <;> simp [IntervalMarkCounts.count,mark] at active ⊢
    have promotion (s w : Nat) (valid : s+w ≤ slots)
        (positive : 0 < IntervalMarkCounts.count (index.selected start) s w) :
        0 < IntervalMarkCounts.count (keyMark leaves key) s w := by
      obtain ⟨i,lo,hi,hit⟩ := (IntervalMarkCounts.count_positive (index.selected start) s w).mp positive
      exact (IntervalMarkCounts.count_positive (keyMark leaves key) s w).mpr
        ⟨i,lo,hi,markSound i (by omega) (index.original start hit)⟩
    have groupBound : tree.cost (table.price before)+4*(index.query s w-1) ≤ tree.cost (table.price after) := by
      have exactQuery := index.query_eq start (width := w) (by exact fits)
      change index.query s w = IntervalMarkCounts.count (index.selected start) s w at exactQuery
      rw [exactQuery]
      have bound := tree.cost_add_of_bounded_marked_leaves (IntervalMarkCounts.count (index.selected start))
        (table.price before) (table.price after) 1 4 (by decide) fits
        (fun s l r _ => IntervalMarkCounts.count_split (index.selected start) s l r)
        (fun s _ => IntervalMarkCounts.count_le_width (index.selected start) s 1)
        (fun s w fits hit => by
          obtain ⟨a,b,listed,lo,hi⟩ := offers.listed s w fits hit
          exact index.count_cached start listed lo hi fits)
        (fun s l r fits => by
          split
          · next both =>
            exact table.price_add_four_of_marks key cls before after stable oldBit newBit fits
              (promotion s l (by omega) both.1) (promotion (s+l) r fits both.2)
          · simpa only [Nat.add_zero] using monotone s l r)
      simpa only [Nat.div_one] using bound
    have pay {admissible : Nat × Nat → Prop}
        (pair : IntervalCacheLayout.WindowMarks.UnhiddenPair (spans := offers.spans)
          (fun i => decide (0 < marks.query i 1)) s w admissible)
        (covered : ∀ t width, s ≤ t → t+width ≤ s+w → offers.available t width →
          ∃ a b, (a,b) ∈ offers.spans ∧ admissible (a,b) ∧ a ≤ t ∧ t+width ≤ b) :
        tree.cost (table.price before)+4 ≤ tree.cost (table.price after) := by
      have rightInside := pair.ends
      have beforeRight := pair.ordered
      apply table.cost_add_four_of_unhidden_marks key cls before after stable oldBit newBit
        (fun s l r _ => monotone s l r) tree pair.ordered pair.begins pair.ends fits
        (markSound _ (by omega) pair.leftMarked) (markSound _ (by omega) pair.rightMarked)
      intro t width rest finishes lo hi allowed
      obtain ⟨a,b,listed,eligible,loSpan,hiSpan⟩ := covered t width rest finishes allowed
      have room := pair.separated (a,b) listed eligible (Nat.le_trans loSpan lo)
      change b ≤ pair.right at room
      omega
    have baseline := tree.cost_mono _ _ fits (fun s l r _ => monotone s l r)
    dsimp only [bonus]
    by_cases many : 1 < index.query s w
    · simpa only [many,if_true] using groupBound
    · rw [if_neg many]
      cases found : index.unhiddenPair s w with
      | some pair =>
        simp only [found,Option.isSome_some,Bool.true_or,if_true]
        apply pay pair
        intro t width _ finishes allowed
        obtain ⟨a,b,listed,lo,hi⟩ := offers.listed t width (by omega) allowed
        exact ⟨a,b,listed,True.intro,lo,hi⟩
      | none =>
        simp only [found,Option.isSome_none,Bool.false_or]
        cases scopedFound : windowIndex with
        | none => simpa [scopedPair,scopedFound] using baseline
        | some ready =>
          simp only [scopedPair,scopedFound]
          cases found : index.unhiddenPairWithin ready.val s w with
          | none => simpa [found] using baseline
          | some pair =>
            simp only [found,Option.isSome_some,if_true]
            apply pay pair
            intro t width begins finishes allowed
            exact ⟨t,t+width,offers.exactListed ready.property t width (by omega) allowed,
              ⟨begins,finishes⟩,Nat.le_refl _,Nat.le_refl _⟩⟩

private def lowerPriceRise {leaves : Vector (Leaf base) slots} (table : SpanProbeTable leaves classify)
    (offers : CacheOffers leaves) (memo : BridgeMemo base) (key : Edge k) (probe : memo.Batch [key])
    (verified : probe = memo.batch [key]) (truth : base.reaches key.1 key.2 = true)
    (ends : Vector Nat slots) (exactEnds : ends = keyEndDirectory leaves classify key)
    (layout : IntervalCacheLayout offers.spans slots) (windowIndex : Option (ScopedReach offers)) :
    IntervalCover.PriceRise offers.available (table.price memo.cachedTrue) (table.price probe.next.cachedTrue) slots :=
  let monotone (s l r : Nat) := lowerPrice_le_after table memo key probe verified truth s l r
  let cap := offers.atomCap
  if enabled : memo.contains key = false ∧ classify key.1 = classify key.2 ∧
      (cap < slots ∨ windowIndex.isSome = true) then
    let mark := keyMark leaves key
    let marks := IntervalMarkCounts.build mark slots
    let paired (s w : Nat) := 4*((marks.query s w-1)/cap)
    let exposed (s w : Nat) :=
      if inside : s < slots then
        cap == 1 && decide (ends.get (Fin.rev ⟨s,inside⟩) ≤ s+w)
      else false
    have stable (other : Edge k) (different : other ≠ key) :
        memo.cachedTrue other = probe.next.cachedTrue other := by
      simpa only [verified] using (memo.singleton_other key other different).1
    have oldBit := memo.cachedTrue_of_absent key enabled.1
    have known := (probe.membership key).mpr (.inr (by simp))
    have newBit := (probe.next.cachedTrue_of_present key known).trans truth
    let spatial := if 1 < cap then
        separatedPriceRise table offers layout windowIndex key marks enabled.2.1 _ _ stable oldBit newBit monotone
      else ⟨fun _ _ => 0,fun fits tree => by
        simpa only [Nat.add_zero] using tree.cost_mono _ _ fits (fun s l r _ => monotone s l r)⟩
    ⟨fun s w => max (max (paired s w) (exposed s w).toNat) (spatial.bonus s w),fun {s w} fits tree => by
      have spatialBound := spatial.sound (s := s) (w := w) fits tree
      have baseline := tree.cost_mono _ _ fits (fun s l r _ => monotone s l r)
      have pairedBound : tree.cost (table.price memo.cachedTrue)+paired s w ≤ tree.cost (table.price probe.next.cachedTrue) := by
        unfold paired
        rw [marks.query_eq fits]
        apply tree.cost_add_of_bounded_marked_leaves (IntervalMarkCounts.count mark) _ _ _ _ offers.capPositive fits
        · exact fun s l r _ => IntervalMarkCounts.count_split mark s l r
        · exact fun s _ => Nat.le_trans (IntervalMarkCounts.count_le_width mark s 1) offers.capPositive
        · exact fun s w fits hit => Nat.le_trans (IntervalMarkCounts.count_le_width mark s w) (offers.capSound s w fits hit)
        · intro s l r fits
          split
          · next both => exact table.price_add_four_of_marks key enabled.2.1 _ _ stable oldBit newBit fits both.1 both.2
          · simpa only [Nat.add_zero] using monotone s l r
      have exposedBound :
          tree.cost (table.price memo.cachedTrue)+(exposed s w).toNat ≤ tree.cost (table.price probe.next.cachedTrue) := by
        cases hits : exposed s w with
        | false => simpa only [Bool.toNat_false,Nat.add_zero] using baseline
        | true =>
          have inside : s < slots := by
            by_cases inside : s < slots
            · exact inside
            · simp [exposed,inside] at hits
          have pair := Bool.and_eq_true_iff.mp (show
              (cap == 1 && decide (ends.get (Fin.rev ⟨s,inside⟩) ≤ s+w)) = true by
            simpa only [exposed,inside,dif_pos] using hits)
          have capOne := beq_iff_eq.mp pair.1
          have seen := of_decide_eq_true pair.2
          rw [exactEnds] at seen
          have internal := (firstKeyEnd_iff table key ⟨s,inside⟩ (s+w) fits).mp seen
          simp only [Bool.toNat_true]
          apply table.cost_add_le_of_unhidden_key key tree fits internal ?_ _ _ 1
            (fun s l r _ => monotone s l r)
            (fun s l r _ hit => table.price_increase_at key _ _ stable oldBit newBit hit)
          intro t width begins ends hidden legal
          obtain ⟨h,l,r,lo,hi,hit⟩ := hidden
          have positive := table.cut_width_at_least_two key (by omega) hit
          have cap := offers.capSound t width (by omega) legal
          omega
      dsimp only
      omega⟩
  else ⟨fun _ _ => 0,fun fits tree => by
    simpa only [Nat.add_zero] using tree.cost_mono _ _ fits (fun s l r _ => monotone s l r)⟩

/-- A new true bit can only change the lower chart, and a new false bit can
only change the upper chart. The other chart is retained by equality. -/
def BoundCharts.advance {leaves : Vector (Leaf base) (slots+1)} {table : SpanProbeTable leaves classify}
    {offers : CacheOffers leaves} {memo : BridgeMemo base} (charts : BoundCharts table offers memo) (key : Edge k)
    (probe : memo.Batch [key]) (verified : probe = memo.batch [key]) :
    BoundCharts table offers probe.next × IntervalCover.PatchWork :=
  let next := probe.next
  let lowerTerms := charts.lowerTerms.advance key probe verified
  let upperTerms := charts.upperTerms.advance key probe verified
  let available (s l : Nat) := inferInstanceAs (Decidable ((offers s l).isSome = true))
  if answer : probe.values.headD false = true then
    have truth : base.reaches key.1 key.2 = true := by
      rw [probe.exact] at answer
      exact answer
    have same : next.cachedPossible = memo.cachedPossible := by
      simpa only [next,verified] using memo.singleton_upper_same key truth
    let patch := table.pricePatch key memo.cachedTrue next.cachedTrue (fun other differs =>
      by simpa only [next,verified] using (memo.singleton_other key other differs).1)
    have priceSame := lowerTerms.price_eq table
    let fastPatch : IntervalCover.RightPricePatch (table.price memo.cachedTrue) (lowerTerms.price table) (slots+1) :=
      priceSame.symm ▸ patch
    let rise : IntervalCover.PriceRise offers.available (table.price memo.cachedTrue) (lowerTerms.price table) (slots+1) :=
      priceSame.symm ▸ lowerPriceRise table offers memo key probe verified truth patch.firstEnds rfl charts.layout charts.windowIndex
    let (lower,work) := charts.lower.updateRight fastPatch available (some rise)
    ⟨⟨priceSame ▸ lower,same.symm ▸ charts.upper,lowerTerms,upperTerms,charts.layout,charts.windowIndex⟩,work⟩
  else
    have falsity : base.reaches key.1 key.2 = false := by
      rw [probe.exact] at answer
      exact Bool.eq_false_iff.mpr answer
    have same : next.cachedTrue = memo.cachedTrue := by
      simpa only [next,verified] using memo.singleton_lower_same key falsity
    let patch := table.pricePatch key memo.cachedPossible next.cachedPossible (fun other differs =>
      by simpa only [next,verified] using (memo.singleton_other key other differs).2)
    have priceSame := upperTerms.price_eq table
    let fastPatch : IntervalCover.RightPricePatch (table.price memo.cachedPossible) (upperTerms.price table) (slots+1) :=
      priceSame.symm ▸ patch
    let (upper,work) := charts.upper.updateRight fastPatch available
    ⟨⟨same.symm ▸ charts.lower,priceSame ▸ upper,lowerTerms,upperTerms,charts.layout,charts.windowIndex⟩,work⟩

/-- A cold true key strictly raises the root minimum whenever it occurs at
an internal cut and no offered cache leaf can hide an occurrence pair. -/
theorem BoundCharts.lower_increases_of_unhidden_key
    {leaves : Vector (Leaf base) (slots+1)} {table : SpanProbeTable leaves classify}
    {offers : CacheOffers leaves} {memo : BridgeMemo base} (charts : BoundCharts table offers memo)
    (key : Edge k) (cold : memo.contains key = false) (truth : base.reaches key.1 key.2 = true)
    (seen : ∃ s l r, s+l+r ≤ slots+1 ∧ key ∈ table.keys s l r)
    (noHidden : ∀ s w, s+w ≤ slots+1 →
      (∃ t l r, s ≤ t ∧ t+l+r ≤ s+w ∧ key ∈ table.keys t l r) → ¬ offers.available s w) :
    charts.lower.root.value+1 ≤ (charts.advance key (memo.batch [key]) rfl).1.lower.root.value := by
  let probe := memo.batch [key]
  let updated := (charts.advance key probe rfl).1.lower.root
  have known := (probe.membership key).mpr (.inr (by simp))
  have newBit := (probe.next.cachedTrue_of_present key known).trans truth
  obtain ⟨s,l,r,within,hit⟩ := seen
  have raised := table.cost_add_le_of_unhidden_key key updated.tree (by omega)
    ⟨s,l,r,Nat.zero_le _,by simpa using within,hit⟩
    (fun start width _ last hidden => noHidden start width (by simpa using last) hidden)
    (table.price memo.cachedTrue) (table.price probe.next.cachedTrue) 1
    (fun s l r _ => lowerPrice_le_after table memo key probe rfl truth s l r)
    (fun s l r _ present => table.price_increase_at key _ _
      (fun other differs => (memo.singleton_other key other differs).1)
      (memo.cachedTrue_of_absent key cold) newBit present)
  change charts.lower.root.value+1 ≤ updated.value
  rw [updated.exactCost]
  exact Nat.le_trans (Nat.add_le_add_right (charts.lower.root.minimal updated.tree) 1) raised

def BoundCharts.bounds {leaves : Vector (Leaf base) (slots+1)} {table : SpanProbeTable leaves classify}
    {offers : CacheOffers leaves} {memo : BridgeMemo base} (charts : BoundCharts table offers memo)
    (prices : MatrixPrices leaves classify) : MixedBounds offers.available prices.price (slots+1) :=
  let lower := table.price memo.cachedTrue
  let upper := table.price memo.cachedPossible
  let optimistic := charts.lower.root
  let conservative := charts.upper.root
  have compare (s l r : Nat) (fits : s+l+r ≤ slots+1) :
      lower s l r ≤ prices.price s l r ∧ prices.price s l r ≤ upper s l r := by
    have first : (table.keys s l r).countP memo.cachedTrue ≤
        (table.keys s l r).countP (fun key => base.reaches key.1 key.2) :=
      List.countP_mono_left fun key _ hit => memo.cachedTrue_sound key hit
    have last : (table.keys s l r).countP (fun key => base.reaches key.1 key.2) ≤
        (table.keys s l r).countP memo.cachedPossible :=
      List.countP_mono_left fun key _ hit => memo.cachedPossible_complete key hit
    simp only [lower,upper,SpanProbeTable.price,prices.exactPrice s l r fits,← table.exactKeys s l r fits]
    exact ⟨Nat.mul_le_mul first first,Nat.mul_le_mul last last⟩
  ⟨optimistic.value,conservative.value,optimistic.tree,conservative.tree,
    fun other => Nat.le_trans (optimistic.minimal other)
      (other.cost_mono lower prices.price (by omega) (fun s l r bound => (compare s l r bound).1)),
    by
      rw [conservative.exactCost]
      exact conservative.tree.cost_mono prices.price upper (by omega) (fun s l r bound => (compare s l r bound).2)⟩

def mixedBounds {leaves : Vector (Leaf base) (slots+1)} (table : SpanProbeTable leaves classify)
    (prices : MatrixPrices leaves classify) (offers : CacheOffers leaves) (memo : BridgeMemo base) :
    MixedBounds offers.available prices.price (slots+1) :=
  (BoundCharts.build table offers memo).bounds prices

theorem BoundCharts.bounds_eq_rebuild {leaves : Vector (Leaf base) (slots+1)}
    {table : SpanProbeTable leaves classify} {offers : CacheOffers leaves} {memo : BridgeMemo base}
    (charts : BoundCharts table offers memo) (prices : MatrixPrices leaves classify) :
    (charts.bounds prices).lower = (mixedBounds table prices offers memo).lower ∧
      (charts.bounds prices).upper = (mixedBounds table prices offers memo).upper :=
  ⟨charts.lower.root.value_eq _,charts.upper.root.value_eq _⟩

/-- Meeting bounds certify a minimum without querying any of the unknown bits. -/
def MixedBounds.finish {leaves : Vector (Leaf base) slots} {offers : CacheOffers leaves}
    {prices : MatrixPrices leaves classify} (bounds : MixedBounds offers.available prices.price slots)
    (closed : bounds.lower = bounds.upper) : MixedMinimum leaves classify offers prices :=
  let built := buildCovered offers prices bounds.conservative (by omega)
  have exactCost : bounds.conservative.cost prices.price = bounds.lower :=
    Nat.le_antisymm (closed ▸ bounds.upperValid) (bounds.lowerValid _)
  ⟨bounds.lower,exactCost ▸ built,bounds.lowerValid⟩

structure BoundedPricing (leaves : Vector (Leaf base) slots) (classify : Fin k → Nat)
    (offers : CacheOffers leaves) (baseline : JoinPlan base n) (memo : BridgeMemo base) where
  prices : MatrixPrices leaves classify
  minimum : MixedMinimum leaves classify offers prices
  next : BridgeMemo base
  pricedReads : Nat
  remainingReads : Nat
  refinements : Nat
  patchWork : IntervalCover.PatchWork
  fallback : Bool
  refinementReads : refinements ≤ pricedReads
  exactRemaining : remainingReads = minimum.result.plan.forecastReads classify next
  budget : pricedReads+remainingReads ≤ baseline.forecastReads classify memo

private theorem Covered.baselineKeys {leaves : Vector (Leaf base) slots} {s w value : Nat}
    (covered : Covered leaves classify s w value) (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList)
    (key : Edge k) (used : key ∈ covered.plan.probeKeys classify) : key ∈ baseline.probeKeys classify := by
  obtain ⟨a,l,r,_,_,member⟩ := covered.keys key used
  exact spanKeys_subset baseline same classify a l r key member

private def chooseCold (plan : JoinPlan base n) (classify : Fin k → Nat) (memo : BridgeMemo base) :
    Option {key : Edge k // key ∈ plan.probeKeys classify ∧ memo.contains key = false} :=
  let keys := (plan.footprint classify).toList
  match found : keys.find? (fun key => !(memo.contains key)) with
  | none => none
  | some key =>
    let member := List.mem_of_find?_eq_some found
    let cold := List.find?_some found
    some ⟨key,(plan.mem_footprint classify key).mp (Std.TreeSet.mem_toList.mp member),by
      cases hit : memo.contains key with
      | false => rfl
      | true => simp [hit] at cold⟩

private theorem oneKeyBudget (baseline : JoinPlan base n) (classify : Fin k → Nat)
    (memo : BridgeMemo base) (key : Edge k) (used : key ∈ baseline.probeKeys classify) :
    let probe := memo.batch [key]
    probe.reads + baseline.forecastReads classify probe.next = baseline.forecastReads classify memo := by
  have total := memo.batch_append_reads [key] (baseline.probeKeys classify)
  rw [SourceMemo.batch_reads_eq_forecast,SourceMemo.batch_reads_eq_forecast (memo.batch [key]).next] at total
  simp only [forecastReads_eq]
  rw [← total]
  exact memo.forecastReads_congr _ _ (fun other => by
    simp only [List.mem_append,List.mem_singleton]
    exact ⟨fun seen => seen.elim (fun h => h.symm ▸ used) id,Or.inr⟩)

private def fallbackPricing (leaves : Vector (Leaf base) (slots+1)) (classify : Fin k → Nat)
    (offers : CacheOffers leaves) (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList)
    (memo : BridgeMemo base) : BoundedPricing leaves classify offers baseline memo :=
  let prepared := prepareMixed leaves classify offers baseline same memo
  ⟨prepared.prices,prepared.minimum,prepared.next,prepared.reads,0,0,{},true,Nat.zero_le _,by
    rw [forecastReads_eq]
    exact ((prepared.next.forecastReads_zero _).mpr prepared.covered).symm,
    by simpa using prepared.budget⟩

private def finishedPricing {leaves : Vector (Leaf base) slots} {offers : CacheOffers leaves}
    (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList)
    (prices : MatrixPrices leaves classify) (minimum : MixedMinimum leaves classify offers prices)
    (memo : BridgeMemo base) : BoundedPricing leaves classify offers baseline memo :=
  ⟨prices,minimum,memo,0,minimum.result.plan.forecastReads classify memo,0,{},false,Nat.le_refl _,rfl,by
    rw [Nat.zero_add,forecastReads_eq,forecastReads_eq]
    have part := memo.forecastReads_subset (minimum.result.plan.probeKeys classify) (baseline.probeKeys classify)
      (minimum.result.baselineKeys baseline same)
    rw [part]
    exact Nat.le_add_right _ _⟩

private def addPricingRead {leaves : Vector (Leaf base) slots} {offers : CacheOffers leaves}
    {baseline : JoinPlan base n} {memo : BridgeMemo base} (key : Edge k) (used : key ∈ baseline.probeKeys classify)
    (cold : memo.contains key = false) (probe : memo.Batch [key]) (verified : probe = memo.batch [key])
    (work : IntervalCover.PatchWork) (next : BoundedPricing leaves classify offers baseline probe.next) :
    BoundedPricing leaves classify offers baseline memo :=
  ⟨next.prices,next.minimum,next.next,probe.reads+next.pricedReads,next.remainingReads,
    next.refinements+1,work.add next.patchWork,next.fallback,by
      have single : probe.reads = 1 := by
        simp only [verified,memo.batch_reads_eq_forecast,memo.forecastReads_singleton,cold,Bool.false_eq_true,if_false]
      rw [single]
      simpa only [Bool.false_eq_true,if_false,Nat.one_add,Nat.add_one] using Nat.succ_le_succ next.refinementReads,
    next.exactRemaining,by
      have step : probe.reads + baseline.forecastReads classify probe.next = baseline.forecastReads classify memo := by
        simpa only [verified] using oneKeyBudget baseline classify memo key used
      rw [Nat.add_assoc,← step]
      exact Nat.add_le_add_left next.budget _⟩

private def refinePricing (leaves : Vector (Leaf base) (slots+1)) (classify : Fin k → Nat)
    (offers : CacheOffers leaves) (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList)
    (table : SpanProbeTable leaves classify) (prices : MatrixPrices leaves classify) :
    (fuel : Nat) → (memo : BridgeMemo base) → BoundCharts table offers memo →
    BoundedPricing leaves classify offers baseline memo
  | fuel, memo, charts =>
    let bounds := charts.bounds prices
    if closed : bounds.lower = bounds.upper then
      finishedPricing baseline same prices (bounds.finish closed) memo
    else
      match fuel with
      | 0 => fallbackPricing leaves classify offers baseline same memo
      | remaining+1 =>
        let candidate := buildCovered offers prices bounds.optimistic (by omega)
        match chooseCold candidate.plan classify memo with
        | none => fallbackPricing leaves classify offers baseline same memo
        | some selected =>
          let probe := memo.batch [selected.val]
          let (updated,work) := charts.advance selected.val probe rfl
          let next := refinePricing leaves classify offers baseline same table prices remaining probe.next updated
          addPricingRead selected.val (candidate.baselineKeys baseline same selected.val selected.property.1)
            selected.property.2 probe rfl work next
termination_by structural fuel _ _ => fuel

/-- Try to close the gap with at most the chosen number of single-key
refinements. The full-price fallback preserves optimality and the read budget. -/
def prepareBoundedMixed (leaves : Vector (Leaf base) (slots+1)) (classify : Fin k → Nat)
    (offers : CacheOffers leaves) (baseline : JoinPlan base n) (same : baseline.inventory = leaves.toList)
    (fuel : Nat) (memo : BridgeMemo base) : BoundedPricing leaves classify offers baseline memo :=
  if (offers 0 (slots+1)).isSome then
    { fallbackPricing leaves classify offers baseline same memo with fallback := false }
  else
    let table := spanProbeTable leaves classify
    let prices := table.exactPrices (fun key => base.reaches key.1 key.2) (fun _ _ _ _ _ _ => rfl)
    refinePricing leaves classify offers baseline same table prices fuel memo (BoundCharts.build table offers memo)

theorem BoundedPricing.compile_budget {leaves : Vector (Leaf base) slots}
    {offers : CacheOffers leaves} {baseline : JoinPlan base n} {memo : BridgeMemo base}
    (prepared : BoundedPricing leaves classify offers baseline memo) (stays : base.PreservesClasses classify) :
    prepared.pricedReads + (prepared.minimum.result.plan.compile stays prepared.next).work.baseReads ≤
      (baseline.compile stays memo).work.baseReads := by
  simp only [compile_reads,← prepared.exactRemaining]
  exact prepared.budget

end JoinPlan
end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
