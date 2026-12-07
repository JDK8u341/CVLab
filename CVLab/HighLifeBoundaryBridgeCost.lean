import CVLab.HighLifeBoundaryBlocks

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

namespace SourceMemo

variable {α : Type u} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] {read : α → Bool}

private def coldSet (memo : SourceMemo read) (keys : List α) : Std.TreeSet α :=
  Std.TreeSet.ofList (keys.filter fun key => !(memo.contains key))

/-- The keys that would need evaluation, with repeated requests stored once. -/
def coldKeys (memo : SourceMemo read) (keys : List α) : List α := (memo.coldSet keys).toList

theorem mem_coldKeys (memo : SourceMemo read) (keys : List α) (key : α) :
    key ∈ memo.coldKeys keys ↔ key ∈ keys ∧ memo.contains key = false := by
  classical
  simp only [coldKeys,coldSet,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem,
    List.mem_filter]
  cases memo.contains key <;> simp

theorem coldKeys_nodup (memo : SourceMemo read) (keys : List α) : (memo.coldKeys keys).Nodup := by
  exact (Std.TreeSet.distinct_toList (t := memo.coldSet keys)).imp
    (fun different same => different (Std.compare_eq_iff_eq.mpr same))

/-- Count future reader calls using membership in the current memo, without calling the reader. -/
@[nospecialize] def forecastReads (memo : SourceMemo read) (keys : List α) : Nat := (memo.coldSet keys).size

omit [Std.LawfulEqOrd α] in
theorem forecastReads_eq_length (memo : SourceMemo read) (keys : List α) :
    memo.forecastReads keys = (memo.coldKeys keys).length := Std.TreeSet.length_toList.symm

omit [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] in
private theorem sameLength {first second : List α} (a : first.Nodup) (b : second.Nodup)
    (same : ∀ key, key ∈ first ↔ key ∈ second) : first.length = second.length := by
  classical
  exact Nat.le_antisymm (nodup_length_of_subset first second a (fun key => (same key).mp))
    (nodup_length_of_subset second first b (fun key => (same key).mpr))

theorem freshReads_eq_forecast {memo : SourceMemo read} {keys : List α} {reads : Nat}
    (fresh : memo.FreshReads keys reads) : reads = memo.forecastReads keys := by
  obtain ⟨misses,unique,count,member⟩ := fresh
  rw [forecastReads_eq_length,← count]
  exact sameLength unique (memo.coldKeys_nodup keys)
    (fun key => (member key).trans (memo.mem_coldKeys keys key).symm)

theorem batch_reads_eq_forecast (memo : SourceMemo read) (keys : List α) :
    (memo.batch keys).reads = memo.forecastReads keys := freshReads_eq_forecast (memo.batch_freshReads keys)

theorem forecastReads_congr (memo : SourceMemo read) (left right : List α)
    (same : ∀ key, key ∈ left ↔ key ∈ right) :
    memo.forecastReads left = memo.forecastReads right := by
  simp only [forecastReads_eq_length]
  exact sameLength (memo.coldKeys_nodup left) (memo.coldKeys_nodup right) (fun key => by
    simp only [mem_coldKeys,same key])

theorem forecastReads_nodup (memo : SourceMemo read) (keys : List α) (distinct : keys.Nodup) :
    memo.forecastReads keys = keys.countP (fun key => !(memo.contains key)) := by
  rw [forecastReads_eq_length,List.countP_eq_length_filter]
  apply sameLength (memo.coldKeys_nodup keys) (distinct.filter _)
  intro key
  rw [mem_coldKeys,List.mem_filter]
  cases memo.contains key <;> simp

theorem forecastReads_zero (memo : SourceMemo read) (keys : List α) :
    memo.forecastReads keys = 0 ↔ ∀ key ∈ keys, memo.contains key = true := by
  rw [forecastReads_eq_length,List.length_eq_zero_iff,List.eq_nil_iff_forall_not_mem]
  constructor
  · intro none key used
    cases known : memo.contains key with
    | true => rfl
    | false => exact (none key ((memo.mem_coldKeys keys key).mpr ⟨used,known⟩)).elim
  · intro covered key listed
    obtain ⟨used,absent⟩ := (memo.mem_coldKeys keys key).mp listed
    rw [covered key used] at absent
    contradiction

private theorem notContains_ofList (keys : List α) (key : α) :
    (!(Std.TreeSet.ofList keys).contains key) = true ↔ key ∉ keys := by
  classical
  have member : (Std.TreeSet.ofList keys).contains key = true ↔ key ∈ keys := by
    rw [← Std.TreeSet.mem_iff_contains,Std.TreeSet.mem_ofList,List.contains_iff_mem]
  rw [← member]
  cases (Std.TreeSet.ofList keys).contains key <;> decide

/-- A later batch pays only for the old misses that were absent from the earlier batch. -/
theorem forecastReads_after (memo advanced : SourceMemo read) (earlier later : List α)
    (known : ∀ key, advanced.contains key = true ↔ memo.contains key = true ∨ key ∈ earlier) :
    advanced.forecastReads later =
      ((memo.coldKeys later).filter fun key => !(Std.TreeSet.ofList earlier).contains key).length := by
  rw [forecastReads_eq_length]
  apply sameLength (advanced.coldKeys_nodup later) ((memo.coldKeys_nodup later).filter _)
  intro key
  have absent : advanced.contains key = false ↔ memo.contains key = false ∧ key ∉ earlier := by
    simp only [Bool.eq_false_iff,Ne,known,not_or]
  rw [mem_coldKeys,List.mem_filter,mem_coldKeys,absent,notContains_ofList,and_assoc]

/-- Cold reads compose as a union of requested keys, charging shared misses once. -/
theorem forecastReads_append (memo : SourceMemo read) (earlier later : List α) :
    memo.forecastReads (earlier ++ later) = memo.forecastReads earlier +
      ((memo.coldKeys later).filter fun key => !(Std.TreeSet.ofList earlier).contains key).length := by
  have count := memo.batch_append_reads earlier later
  simp only [batch_reads_eq_forecast] at count
  rw [forecastReads_after memo _ earlier later (memo.batch earlier).membership] at count
  exact count

/-- Dropping requests saves precisely the uncached keys absent from all remaining requests. -/
theorem forecastReads_subset (memo : SourceMemo read) (kept original : List α)
    (sub : ∀ key ∈ kept, key ∈ original) :
    memo.forecastReads original = memo.forecastReads kept +
      ((memo.coldKeys original).filter fun key => !(Std.TreeSet.ofList kept).contains key).length := by
  rw [← memo.forecastReads_append kept original]
  apply memo.forecastReads_congr
  intro key
  rw [List.mem_append]
  exact ⟨Or.inr,fun member => member.elim (sub key) id⟩

/-- A certified cache transition composes fresh-read counts for arbitrary batches with the same key sets. -/
theorem FreshReads.append {memo middle : SourceMemo read} {earlier later : List α} {firstReads nextReads : Nat}
    (first : memo.FreshReads earlier firstReads) (next : middle.FreshReads later nextReads)
    (known : ∀ key, middle.contains key = true ↔ memo.contains key = true ∨ key ∈ earlier) :
    memo.FreshReads (earlier ++ later) (firstReads+nextReads) := by
  have total := memo.batch_freshReads (earlier ++ later)
  have actual : (memo.batch (earlier ++ later)).reads = firstReads+nextReads := by
    rw [batch_reads_eq_forecast,freshReads_eq_forecast first,freshReads_eq_forecast next,
      forecastReads_append,forecastReads_after memo middle earlier later known]
  exact actual ▸ total

/-- Separate cold counts add exactly when every key shared between the requests was already cached. -/
theorem forecastReads_additive_iff (memo : SourceMemo read) (earlier later : List α) :
    memo.forecastReads (earlier ++ later) = memo.forecastReads earlier + memo.forecastReads later ↔
      ∀ key ∈ earlier, key ∈ later → memo.contains key = true := by
  rw [forecastReads_append,memo.forecastReads_eq_length later,Nat.add_left_cancel_iff,List.length_filter_eq_length_iff]
  simp only [mem_coldKeys,notContains_ofList]
  constructor
  · intro noOverlap key first second
    cases known : memo.contains key with
    | true => rfl
    | false => exact (noOverlap key ⟨second,known⟩ first).elim
  · rintro covered key ⟨second,missing⟩ first
    rw [covered key first second] at missing
    contradiction

theorem forecastReads_singleton (memo : SourceMemo read) (key : α) :
    memo.forecastReads [key] = if memo.contains key then 0 else 1 := by
  rw [forecastReads_eq_length]
  cases hit : memo.contains key with
  | false =>
    simpa only [hit,Bool.false_eq_true,if_false,List.length_singleton] using
      sameLength (memo.coldKeys_nodup [key]) (by simp : [key].Nodup) (fun other => by
        simp only [mem_coldKeys,List.mem_singleton]
        exact ⟨And.left,fun same => ⟨same,same.symm ▸ hit⟩⟩)
  | true =>
    have zero := (memo.forecastReads_zero [key]).mpr (by simpa using hit)
    simpa [hit,forecastReads_eq_length] using zero

/-- Two otherwise uncached choices can reverse their read-cost order solely because
of which earlier request was executed. -/
theorem forecastReads_choice_reverses (memo : SourceMemo read) (a b : α) (different : a ≠ b)
    (coldA : memo.contains a = false) (coldB : memo.contains b = false) :
    let afterA := (memo.batch [a]).next
    let afterB := (memo.batch [b]).next
    afterA.forecastReads [a] < afterA.forecastReads [b] ∧
      afterB.forecastReads [b] < afterB.forecastReads [a] := by
  have swapped : b ≠ a := Ne.symm different
  simp only [forecastReads_singleton]
  rw [if_pos ((memo.batch [a]).membership a |>.mpr (.inr (by simp))),
    if_pos ((memo.batch [b]).membership b |>.mpr (.inr (by simp)))]
  rw [if_neg (by simp [(memo.batch [a]).membership b,coldB,swapped]),
    if_neg (by simp [(memo.batch [b]).membership a,coldA,different])]
  decide

/-- Read a known bit and treat an unknown bit as false. -/
@[nospecialize] def cachedTrue (memo : SourceMemo read) (key : α) : Bool :=
  match memo.lookup key with
  | some bit => bit.val
  | none => false

/-- Read a known bit and treat an unknown bit as true. -/
@[nospecialize] def cachedPossible (memo : SourceMemo read) (key : α) : Bool :=
  match memo.lookup key with
  | some bit => bit.val
  | none => true

omit [Std.TransOrd α] [Std.LawfulEqOrd α] in
theorem cachedTrue_sound (memo : SourceMemo read) (key : α) (hit : memo.cachedTrue key = true) :
    read key = true := by
  unfold cachedTrue at hit
  split at hit
  · next bit _ => exact bit.property.symm.trans hit
  · contradiction

omit [Std.TransOrd α] [Std.LawfulEqOrd α] in
theorem cachedPossible_complete (memo : SourceMemo read) (key : α) (hit : read key = true) :
    memo.cachedPossible key = true := by
  unfold cachedPossible
  split
  · next bit _ => exact bit.property.trans hit
  · rfl

omit [Std.LawfulEqOrd α] in
private theorem count_true_bounds (memo : SourceMemo read) (keys : List α) :
    keys.countP memo.cachedTrue ≤ keys.countP read ∧
      keys.countP read ≤ keys.countP memo.cachedTrue + keys.countP (fun key => !(memo.contains key)) := by
  induction keys with
  | nil => simp
  | cons key rest ih =>
    cases hit : memo.lookup key with
    | none =>
      have absent := (memo.lookup_none key).mp hit
      cases value : read key <;> simp [List.countP_cons,cachedTrue,hit,absent,value] <;> omega
    | some bit =>
      have present : memo.contains key = true := by
        cases cached : memo.contains key with
        | true => rfl
        | false =>
          have miss := (memo.lookup_none key).mpr cached
          rw [hit] at miss
          contradiction
      cases value : read key <;> simp [List.countP_cons,cachedTrue,hit,present,bit.property,value] <;> omega

end SourceMemo

variable {k n m : Nat} {base : ClosedView k} {classify : Fin k → Nat}

/-- Predictions based on the physical key directories and the existing reader cache. -/
structure BridgeForecast where
  candidates : Nat
  baseReads : Nat
  minProducts : Nat
  maxProducts : Nat

def BridgeForecast.minBits (forecast : BridgeForecast) : Nat := forecast.minProducts * forecast.minProducts

def BridgeForecast.maxBits (forecast : BridgeForecast) : Nat := forecast.maxProducts * forecast.maxProducts

/-- A repeated physical key represents one base read, and can contribute
a product in each direction. No ordinal bucket or base reader is evaluated here. -/
def OccurrencePorts.forecastBridge (left : OccurrencePorts k n) (right : OccurrencePorts k m)
    (classify : Fin k → Nat) (memo : BridgeMemo base) : BridgeForecast :=
  let keys := left.productProbeKeys classify right ++ right.productProbeKeys classify left
  let minProducts := keys.countP memo.cachedTrue
  let maxProducts := minProducts + keys.countP (fun key => !(memo.contains key))
  ⟨keys.length,memo.forecastReads keys,minProducts,maxProducts⟩

theorem OccurrencePorts.forecastBridge_congr {left nextLeft : OccurrencePorts k n}
    {right nextRight : OccurrencePorts k m} (classify : Fin k → Nat) (memo : BridgeMemo base)
    (sameLeft : ∀ i, left.edge i = nextLeft.edge i) (sameRight : ∀ i, right.edge i = nextRight.edge i) :
    left.forecastBridge right classify memo = nextLeft.forecastBridge nextRight classify memo := by
  simp only [forecastBridge,OccurrencePorts.productProbeKeys_congr classify sameLeft sameRight,
    OccurrencePorts.productProbeKeys_congr classify sameRight sameLeft]

theorem OccurrencePorts.forecastBridge_candidates (left : OccurrencePorts k n) (right : OccurrencePorts k m)
    (classify : Fin k → Nat) (memo : BridgeMemo base) :
    (left.forecastBridge right classify memo).candidates =
      left.productProbeCount classify right + right.productProbeCount classify left := by
  simp only [forecastBridge,List.length_append,productProbeCount_eq]

theorem OccurrenceBlock.join_forecast (left : OccurrenceBlock base n) (right : OccurrenceBlock base m)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    let forecast := left.ports.forecastBridge right.ports classify memo
    let joined := left.join right stays memo
    joined.scan.reads = forecast.baseReads ∧
      forecast.minProducts ≤ joined.scan.bridges.groups.length ∧
      joined.scan.bridges.groups.length ≤ forecast.maxProducts ∧
      forecast.minBits ≤ joined.linkBits ∧ joined.linkBits ≤ forecast.maxBits := by
  let keys := left.ports.productProbeKeys classify right.ports ++ right.ports.productProbeKeys classify left.ports
  let forecast := left.ports.forecastBridge right.ports classify memo
  let joined := left.join right stays memo
  have reads : joined.scan.reads = forecast.baseReads := SourceMemo.freshReads_eq_forecast joined.scan.fresh
  have products : joined.scan.bridges.groups.length = keys.countP (fun pair => base.reaches pair.1 pair.2) :=
    left.ports.scanProducts_groups_length right.ports stays memo
  have bounded := memo.count_true_bounds keys
  rw [← products] at bounded
  have bits : joined.linkBits = joined.scan.bridges.groups.length * joined.scan.bridges.groups.length := rfl
  exact ⟨reads,bounded.1,bounded.2,bits ▸ Nat.mul_le_mul bounded.1 bounded.1,
    bits ▸ Nat.mul_le_mul bounded.2 bounded.2⟩

theorem OccurrenceBlock.join_forecast_warm (left : OccurrenceBlock base n) (right : OccurrenceBlock base m)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base)
    (warm : (left.ports.forecastBridge right.ports classify memo).baseReads = 0) :
    let forecast := left.ports.forecastBridge right.ports classify memo
    let joined := left.join right stays memo
    joined.scan.reads = 0 ∧ joined.linkBits = forecast.minBits ∧ joined.linkBits = forecast.maxBits := by
  let keys := left.ports.productProbeKeys classify right.ports ++ right.ports.productProbeKeys classify left.ports
  change memo.forecastReads keys = 0 at warm
  have covered := (memo.forecastReads_zero keys).mp warm
  have unknown : keys.countP (fun key => !(memo.contains key)) = 0 := by
    simp only [List.countP_eq_zero]
    intro key used
    simp [covered key used]
  have sameBounds : (left.ports.forecastBridge right.ports classify memo).minBits =
      (left.ports.forecastBridge right.ports classify memo).maxBits := by
    dsimp only [keys] at unknown
    simp only [BridgeForecast.minBits,BridgeForecast.maxBits,OccurrencePorts.forecastBridge,unknown,Nat.add_zero]
  obtain ⟨reads,_,_,lo,hi⟩ := left.join_forecast right stays memo
  have bits := Nat.le_antisymm (sameBounds.symm ▸ hi) lo
  exact ⟨reads.trans warm,bits,bits.trans sameBounds⟩

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
