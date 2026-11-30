import CVLab.ParallelFiveInputSources

namespace CVLab.ParallelStoppedChains

open GuardedGliderOutput RepeatedGliderRelay ParallelFiveInputSources

private abbrev rule := PlanarRaster.rasterRule

private theorem supported (high : Bool) : rule high = life ∨ rule high = highLife := by
  cases high
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The layout fixes the anchor, source distance and every waiting time.
    Fillings choose only the source inputs and the receivers that are present. -/
structure ChainSlot where
  source : SourceSlot
  waits : List Nat

structure ChainInputs (slot : ChainSlot) where
  source : SourceInputs
  receivers : Fin slot.waits.length → Bool

def ChainSlot.stations (slot : ChainSlot) (inputs : ChainInputs slot) : List Slot :=
  (List.finRange slot.waits.length).map fun i => ⟨slot.waits[i.val],inputs.receivers i⟩

@[simp] theorem ChainSlot.station_count (slot : ChainSlot) (inputs : ChainInputs slot) :
    (slot.stations inputs).length = slot.waits.length := by
  simp [ChainSlot.stations]

def ChainSlot.seed (slot : ChainSlot) (inputs : ChainInputs slot) : Config :=
  shift slot.source.anchor (FiveInput.stoppedInitial slot.source.distance (slot.stations inputs)
    inputs.source.fourth inputs.source.fifth inputs.source.a inputs.source.b inputs.source.c)

def ChainSlot.band (high : Bool) (slot : ChainSlot) (time : Nat) : TransverseBand :=
  (FiveInputStoppedRelay.chainBand high slot.waits.length time).move (transverse slot.source.anchor)

theorem ChainSlot.evolution_band (high : Bool) (slot : ChainSlot) (inputs : ChainInputs slot) (time : Nat) :
    (slot.band high time).Bounded (evolve (rule high) time (slot.seed inputs)) := by
  unfold ChainSlot.seed
  rw [evolve_shift]
  have inside := FiveInputStoppedRelay.evolution_band high slot.source.distance (slot.stations inputs)
    inputs.source.fourth inputs.source.fifth inputs.source.a inputs.source.b inputs.source.c slot.source.distant time
  rw [slot.station_count] at inside
  exact inside.translate slot.source.anchor

/-- The rule-specific source stride plus space for the lower band of
    the stations in the right-hand chain. -/
def strideFor (high : Bool) (rightDepth : Nat) : Nat :=
  max (FiveInput.sourceStride high) (6*rightDepth+(if high then 14 else 43))

def Spaced (high : Bool) (slots : List ChainSlot) : Prop :=
  slots.Pairwise (fun left right =>
    transverse left.source.anchor+(strideFor high right.waits.length : Int) ≤ transverse right.source.anchor)

private def neighborsFit (high : Bool) (a b : ChainSlot) : Bool :=
  decide (transverse a.source.anchor+(strideFor high b.waits.length : Int) ≤ transverse b.source.anchor)

/-- A single left-to-right pass checks the certificate. The required
    clearance is determined by the depth of the right neighbor. -/
def checkSpacing (high : Bool) : List ChainSlot → Bool
  | a::b::tail =>
    neighborsFit high a b && checkSpacing high (b::tail)
  | _ => true

theorem checkSpacing_exact (high : Bool) (slots : List ChainSlot) :
    checkSpacing high slots = true ↔ Spaced high slots := by
  induction slots with
  | nil => simp [checkSpacing,Spaced]
  | cons a tail ih =>
    cases tail with
    | nil => simp [checkSpacing,Spaced]
    | cons b rest =>
      let fits := fun a b : ChainSlot =>
        transverse a.source.anchor+(strideFor high b.waits.length : Int) ≤ transverse b.source.anchor
      have transitive {a b c : ChainSlot} (first : fits a b) (next : fits b c) : fits a c := by
        change transverse a.source.anchor+(strideFor high b.waits.length : Int) ≤ transverse b.source.anchor at first
        change transverse b.source.anchor+(strideFor high c.waits.length : Int) ≤ transverse c.source.anchor at next
        change transverse a.source.anchor+(strideFor high c.waits.length : Int) ≤ transverse c.source.anchor
        have nonneg : 0 ≤ (strideFor high b.waits.length : Int) := by omega
        omega
      change (decide (fits a b) && checkSpacing high (b::rest)) = true ↔ List.Pairwise fits (a::b::rest)
      change checkSpacing high (b::rest) = true ↔ List.Pairwise fits (b::rest) at ih
      have pair : List.Pairwise fits (a::b::rest) ↔
          (∀ c ∈ b::rest, fits a c) ∧ List.Pairwise fits (b::rest) := List.pairwise_cons
      rw [Bool.and_eq_true_iff,decide_eq_true_eq,ih,pair]
      constructor
      · rintro ⟨first,others⟩
        refine ⟨?_,others⟩
        intro c member
        rcases List.mem_cons.mp member with rfl | inside
        · exact first
        · exact transitive first ((List.pairwise_cons.mp others).1 c inside)
      · rintro ⟨first,others⟩
        exact ⟨first b List.mem_cons_self,others⟩

/-- The only new comparison when two certified blocks are joined. -/
def joinSpacing (high : Bool) (first rest : List ChainSlot) : Bool :=
  match first.getLast?, rest.head? with
  | some a, some b => neighborsFit high a b
  | _, _ => true

theorem checkSpacing_append (high : Bool) (first rest : List ChainSlot) :
    checkSpacing high (first++rest) = (checkSpacing high first && joinSpacing high first rest && checkSpacing high rest) := by
  induction first with
  | nil => simp [checkSpacing,joinSpacing]
  | cons a tail ih =>
    cases tail with
    | nil => cases rest <;> simp [checkSpacing,joinSpacing]
    | cons b tail =>
      simp only [List.cons_append] at ih
      simp only [List.cons_append,checkSpacing]
      rw [ih]
      simp [joinSpacing,Bool.and_assoc]

private theorem sourceCap (high : Bool) (time : Nat) :
    (FiveInput.sourceBand high time).hi ≤ (if high then (6 : Int) else 35) := by
  have checked : ∀ (high : Bool) (phase : Fin 8),
      (FiveInput.sourcePhaseBand high phase).hi ≤ (if high then (6 : Int) else 35) := by
    decide +kernel
  exact checked high _

private theorem gapFor (high : Bool) (left right : ChainSlot) (time : Nat)
    (separation : transverse left.source.anchor+(strideFor high right.waits.length : Int) ≤ transverse right.source.anchor) :
    (left.band high time).hi+4 ≤ (right.band high time).lo := by
  let source := FiveInput.sourceBand high time
  let a := transverse left.source.anchor
  let b := transverse right.source.anchor
  let depth := right.waits.length
  change source.hi+a+4 ≤ min source.lo (-6*(depth : Int)-4)+b
  have wide := Nat.le_max_left (FiveInput.sourceStride high) (6*depth+(if high then 14 else 43))
  have uses := Nat.le_max_right (FiveInput.sourceStride high) (6*depth+(if high then 14 else 43))
  change a+(strideFor high depth : Int) ≤ b at separation
  unfold strideFor at separation
  have width := FiveInput.sourceBand_width high time
  have top := sourceCap high time
  change source.hi-source.lo+4 ≤ (FiveInput.sourceStride high : Int) at width
  change source.hi ≤ (if high then (6 : Int) else 35) at top
  have overSource : source.hi+a+4 ≤ source.lo+b := by omega
  have overNetwork : source.hi+a+4 ≤ -6*(depth : Int)-4+b := by
    cases high <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega
  rw [Int.min_def]
  split <;> assumption

theorem bands_ordered (high : Bool) (slots : List ChainSlot) (layout : Spaced high slots) (time : Nat)
    (i j : Fin slots.length) (ahead : i.val < j.val) :
    (slots[i.val].band high time).hi+4 ≤ (slots[j.val].band high time).lo :=
  gapFor high _ _ time ((List.pairwise_iff_getElem.mp layout) i.val j.val i.isLt j.isLt ahead)

abbrev Fillings (slots : List ChainSlot) := (i : Fin slots.length) → ChainInputs slots[i.val]

def initial (slots : List ChainSlot) (inputs : Fillings slots) : Config :=
  overlay ((List.finRange slots.length).map fun i => slots[i.val].seed (inputs i))

/-- The complete chain traces can be substituted independently. The
    spacing check reads only layouts and remains valid for every filling. -/
theorem evolution (high : Bool) (slots : List ChainSlot) (layout : Spaced high slots)
    (inputs : Fillings slots) (time : Nat) :
    evolve (rule high) time (initial slots inputs) =
      overlay ((List.finRange slots.length).map fun i => evolve (rule high) time (slots[i.val].seed (inputs i))) := by
  apply evolve_overlay_bands (supported high) (List.finRange slots.length)
    (fun i => slots[i.val].seed (inputs i)) (fun i clock => slots[i.val].band high clock)
    (fun i _ clock => slots[i.val].evolution_band high (inputs i) clock) _ time
  intro clock
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj before
  have hi' : i < slots.length := by simpa using hi
  have hj' : j < slots.length := by simpa using hj
  simpa only [List.getElem_finRange] using bands_ordered high slots layout clock ⟨i,hi'⟩ ⟨j,hj'⟩ before

/-- Points outside the certified band skip the entire chain query. -/
def ChainSlot.query (slot : ChainSlot) (high : Bool) (fill : ChainInputs slot) (time : Nat) : Config := fun p =>
  if (slot.band high time).contains p then
    FiveInputStoppedRelay.queryAt high slot.source.distance (slot.stations fill)
      fill.source.fourth fill.source.fifth fill.source.a fill.source.b fill.source.c time (sub p slot.source.anchor)
  else false

theorem ChainSlot.query_exact (slot : ChainSlot) (high : Bool) (fill : ChainInputs slot) (time : Nat) :
    evolve (rule high) time (slot.seed fill) = slot.query high fill time := by
  funext p
  by_cases inside : (slot.band high time).contains p
  · rw [ChainSlot.query,if_pos inside,ChainSlot.seed,evolve_shift]
    exact congrFun (FiveInputStoppedRelay.queryAt_exact high slot.source.distance (slot.stations fill)
      fill.source.fourth fill.source.fifth fill.source.a fill.source.b fill.source.c slot.source.distant time) _
  · rw [ChainSlot.query,if_neg inside]
    exact Bool.eq_false_iff.mpr fun live => inside (slot.evolution_band high fill time p live)

def query (high : Bool) (slots : List ChainSlot) (inputs : Fillings slots) (time : Nat) : Config :=
  overlay ((List.finRange slots.length).map fun i => slots[i.val].query high (inputs i) time)

/-- Exact point-wise semantics, including all transients. -/
theorem query_exact (high : Bool) (slots : List ChainSlot) (layout : Spaced high slots)
    (inputs : Fillings slots) (time : Nat) :
    evolve (rule high) time (initial slots inputs) = query high slots inputs time := by
  rw [evolution high slots layout inputs time]
  apply congrArg overlay
  apply List.map_congr_left
  intro i _
  exact slots[i.val].query_exact high (inputs i) time

/-- Each point can enter at most one chain's clocked evaluator. -/
theorem query_unique (high : Bool) (slots : List ChainSlot) (layout : Spaced high slots) (time : Nat)
    (p : Point) (i j : Fin slots.length)
    (liveI : (slots[i.val].band high time).contains p) (liveJ : (slots[j.val].band high time).contains p) : i = j := by
  apply Fin.ext
  by_cases earlier : i.val < j.val
  · have gap := bands_ordered high slots layout time i j earlier
    have lo := liveJ.1
    have hi := liveI.2
    omega
  · by_cases later : j.val < i.val
    · have gap := bands_ordered high slots layout time j i later
      have lo := liveI.1
      have hi := liveJ.2
      omega
    · omega

theorem output (high : Bool) (slots : List ChainSlot) (layout : Spaced high slots)
    (inputs : Fillings slots) (i : Fin slots.length) (later : Nat) :
    let slot := slots[i.val]
    let fill := inputs i
    let stations := slot.stations fill
    let start := FiveInput.stoppedSeam slot.source.distance
    let terminal := finish start stations
    let time := 49+4*slot.source.distance+(duration stations+later)
    agreeWithin 1 (add slot.source.anchor (probe terminal later))
      (evolve (rule high) time (initial slots inputs))
      (fun p => (fill.source.payload && stations.all Slot.present) &&
        orbit false terminal.anchor later (sub p slot.source.anchor)) := by
  let slot := slots[i.val]
  let fill := inputs i
  let stations := slot.stations fill
  let start := FiveInput.stoppedSeam slot.source.distance
  let terminal := finish start stations
  let time := 49+4*slot.source.distance+(duration stations+later)
  let views := fun j : Fin slots.length => evolve (rule high) time (slots[j.val].seed (inputs j))
  change agreeWithin 1 _ (evolve (rule high) time (initial slots inputs)) _
  rw [evolution high slots layout inputs time]
  intro p near
  change within 1 (add slot.source.anchor (probe terminal later)) p at near
  have localNear : within 1 (probe terminal later) (sub p slot.source.anchor) := by
    simp only [add,sub,Prod.fst,Prod.snd] at near ⊢
    omega
  have box := probe_band start stations later (sub p slot.source.anchor) localNear
  have lane : transverse start.anchor = 0 := by simp [start,FiveInput.stoppedSeam,transverse]
  have stationCount : stations.length = slot.waits.length := slot.station_count fill
  have loNet : -6*(slot.waits.length : Int)-4-1 ≤ transverse (sub p slot.source.anchor) := by
    have h := box.1
    simpa only [lowerBand,lane,Int.zero_sub,stationCount,Int.neg_mul] using h
  have hiNet : transverse (sub p slot.source.anchor) ≤ (-1 : Int)+1 := by
    have h := box.2
    simpa only [upperBand,lane,Int.zero_sub] using h
  have shiftCoord : transverse (sub p slot.source.anchor) = transverse p-transverse slot.source.anchor := by
    unfold transverse sub
    simp only [Prod.fst,Prod.snd]
    omega
  have withinLo : (slot.band high time).lo-1 ≤ transverse p := by
    have bound := Int.min_le_right (FiveInput.sourceBand high time).lo (-6*(slot.waits.length : Int)-4)
    change min (FiveInput.sourceBand high time).lo (-6*(slot.waits.length : Int)-4)+transverse slot.source.anchor-1 ≤ transverse p
    omega
  have withinHi : transverse p ≤ (slot.band high time).hi+1 := by
    have bound := (FiveInput.sourceBand.core_bounds high time).2
    have core : (-1 : Int) ≤ (FiveInput.sourceCoreBand high).hi := by cases high <;> decide
    change transverse p ≤ (FiveInput.sourceBand high time).hi+transverse slot.source.anchor+1
    omega
  have localView := read_overlay_bands views (fun j => slots[j.val].band high time)
    (fun j => slots[j.val].evolution_band high (inputs j) time) (bands_ordered high slots layout time) i p withinLo withinHi
  change overlay ((List.finRange slots.length).map views) p = _
  rw [localView]
  unfold views ChainSlot.seed
  rw [evolve_shift]
  exact FiveInputStoppedRelay.output_all high slot.source.distance stations fill.source.fourth fill.source.fifth
    fill.source.a fill.source.b fill.source.c slot.source.distant later _ localNear

def ChainInputs.payload {slot : ChainSlot} (fill : ChainInputs slot) : Bool :=
  fill.source.payload && (slot.stations fill).all Slot.present

/-- A Boolean read at the first certified terminal clock. -/
def readMarker (high : Bool) (slots : List ChainSlot) (inputs : Fillings slots) (i : Fin slots.length) : Bool :=
  let slot := slots[i.val]
  let stations := slot.stations (inputs i)
  let tip := finish (FiveInput.stoppedSeam slot.source.distance) stations
  evolve (rule high) (49+4*slot.source.distance+duration stations) (initial slots inputs)
    (add slot.source.anchor (marker tip 0))

theorem readMarker_exact (high : Bool) (slots : List ChainSlot) (layout : Spaced high slots)
    (inputs : Fillings slots) (i : Fin slots.length) :
    readMarker high slots inputs i = (inputs i).payload := by
  let slot := slots[i.val]
  let fill := inputs i
  let stations := slot.stations fill
  let tip := finish (FiveInput.stoppedSeam slot.source.distance) stations
  let p := add slot.source.anchor (marker tip 0)
  have near : within 1 (add slot.source.anchor (probe tip 0)) p := by
    change within 1 (add slot.source.anchor (add (add tip.anchor (0,0)) (-10,-7)))
      (add slot.source.anchor (add (add tip.anchor (0,0)) (-9,-7)))
    simp only [add,Prod.fst,Prod.snd]
    omega
  have seen := output high slots layout inputs i 0 p near
  have base : sub (sub p slot.source.anchor) tip.anchor = (-9,-7) := by
    change sub (sub (add slot.source.anchor (add (add tip.anchor (0,0)) (-9,-7))) slot.source.anchor)
      tip.anchor = (-9,-7)
    apply Prod.ext <;> simp [add,sub] <;> omega
  have occupied : finitePattern (glider false).piece.cells (-9,-7) = true := by decide +kernel
  change readMarker high slots inputs i = (fill.payload && orbit false tip.anchor 0 (sub p slot.source.anchor)) at seen
  rw [orbit_zero] at seen
  simpa only [shift,base,occupied,Bool.and_true] using seen

theorem outputs_satisfiable_iff (high : Bool) (slots : List ChainSlot) (layout : Spaced high slots)
    (allowed : (i : Fin slots.length) → ChainInputs slots[i.val] → Prop) (wanted : Fin slots.length → Bool) :
    (∃ fills : Fillings slots, ∀ i, allowed i (fills i) ∧ readMarker high slots fills i = wanted i) ↔
      ∀ i, ∃ fill, allowed i fill ∧ fill.payload = wanted i := by
  constructor
  · rintro ⟨fills,ok⟩ i
    exact ⟨fills i,(ok i).1,(readMarker_exact high slots layout fills i).symm.trans (ok i).2⟩
  · intro localFill
    let fills : Fillings slots := fun i => Classical.choose (localFill i)
    refine ⟨fills,fun i => ?_⟩
    have chosen := Classical.choose_spec (localFill i)
    exact ⟨chosen.1,(readMarker_exact high slots layout fills i).trans chosen.2⟩

/-- A uniform guarantee is required for every filling and longitudinal
    placement, with only the right-hand depth specified. -/
def GuaranteesDepthStride (high : Bool) (depth stride : Nat) : Prop :=
  ∀ (left right : ChainSlot) (a : ChainInputs left) (b : ChainInputs right),
    right.waits.length = depth →
    transverse left.source.anchor+(stride : Int) ≤ transverse right.source.anchor →
    ∀ time, evolve (rule high) time (configOr (left.seed a) (right.seed b)) =
      configOr (evolve (rule high) time (left.seed a)) (evolve (rule high) time (right.seed b))

theorem stride_suffices (high : Bool) (depth stride : Nat) (enough : strideFor high depth ≤ stride) :
    GuaranteesDepthStride high depth stride := by
  intro left right a b size separation duration
  apply evolve_configOr_until_oppositeCorners (supported high)
  intro time _
  have gap : transverse left.source.anchor+(strideFor high right.waits.length : Int) ≤ transverse right.source.anchor := by
    rw [size]
    omega
  exact TransverseBand.oppositeCorners (gapFor high left right time gap)
    (left.evolution_band high a time) (right.evolution_band high b time)

private def depthCase (high : Bool) : Nat := if high then 3 else 10
private def leftCase (high : Bool) : ChainSlot :=
  if high then ⟨⟨(0,0),512,by decide⟩,[]⟩ else ⟨⟨(0,0),163,by decide⟩,[]⟩
private def rightCase (high : Bool) : ChainSlot :=
  ⟨⟨if high then (675,644) else (-289,-391),128,by decide⟩,List.replicate (depthCase high) 0⟩
private def leftFill (high : Bool) : ChainInputs (leftCase high) :=
  ⟨⟨true,!high,false,!high,!high⟩,fun _ => false⟩
private def rightFill (high : Bool) : ChainInputs (rightCase high) :=
  ⟨⟨true,true,true,true,true⟩,fun _ => true⟩
private def mixClock (high : Bool) : Nat := if high then 769 else 1432
private def mixCell (high : Bool) : Point := if high then (836,828) else (18,-18)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 220000000 in
private theorem depthCase_slice : ∀ high : Bool,
    let left := (leftCase high).query high (leftFill high)
    let right := (rightCase high).query high (rightFill high)
    let time := mixClock high
    let p := mixCell high
    step (rule high) (configOr (left time) (right time)) p = true ∧
      left (time+1) p = false ∧ right (time+1) p = false := by
  decide +kernel

/-- The depth reserve is attained at Life depth ten and HighLife depth
    three. One fewer transverse layer already admits a mixed birth. -/
theorem sharp_depth_examples (high : Bool) (stride : Nat) :
    GuaranteesDepthStride high (if high then 3 else 10) stride ↔ strideFor high (if high then 3 else 10) ≤ stride := by
  change GuaranteesDepthStride high (depthCase high) stride ↔ strideFor high (depthCase high) ≤ stride
  constructor
  · intro guarantee
    by_cases enough : strideFor high (depthCase high) ≤ stride
    · exact enough
    exfalso
    have distance : transverse (leftCase high).source.anchor+(stride : Int) ≤ transverse (rightCase high).source.anchor := by
      cases high
      · change ¬ 103 ≤ stride at enough
        change (0 : Int)+(stride : Int) ≤ 102
        omega
      · change ¬ 32 ≤ stride at enough
        change (0 : Int)+(stride : Int) ≤ 31
        omega
    have independent := guarantee (leftCase high) (rightCase high) (leftFill high) (rightFill high)
      (by simp [rightCase]) distance
    let seed := configOr ((leftCase high).seed (leftFill high)) ((rightCase high).seed (rightFill high))
    let time := mixClock high
    let p := mixCell high
    have next := congrFun (independent (time+1)) p
    change step (rule high) (evolve (rule high) time seed) p = _ at next
    rw [independent time,(leftCase high).query_exact high (leftFill high) time,
      (rightCase high).query_exact high (rightFill high) time] at next
    have ⟨born,leftOff,rightOff⟩ := depthCase_slice high
    rw [born,(leftCase high).query_exact high (leftFill high) (time+1),
      (rightCase high).query_exact high (rightFill high) (time+1)] at next
    change true = ((leftCase high).query high (leftFill high) (time+1) p ||
      (rightCase high).query high (rightFill high) (time+1) p) at next
    change (leftCase high).query high (leftFill high) (time+1) p = false at leftOff
    change (rightCase high).query high (rightFill high) (time+1) p = false at rightOff
    simp [leftOff,rightOff] at next
  · exact stride_suffices high (depthCase high) stride

end CVLab.ParallelStoppedChains
