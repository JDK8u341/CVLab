import CVLab.FiveInputStoppedRelay

namespace CVLab.ParallelFiveInputSources
open GuardedGliderOutput FiveInputStoppedRelay

private def sourceA := FiveInput.stoppedInitial 128 [] true false false false false
private def sourceB := FiveInput.stoppedInitial 128 [] false false false false true
private def shiftB : Point := (263,237)
private def site : Point := (256,249)

private def viewA (time : Nat) := queryAt true 128 [] true false false false false time
private def viewB (time : Nat) := shift shiftB (queryAt true 128 [] false false false false true time)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
private theorem highLifeSlice :
    step highLife (configOr (viewA 16) (viewB 16)) site = true ∧
      viewA 17 site = false ∧ viewB 17 site = false := by
  decide +kernel

/-- A transverse stride of 26 does not keep these two HighLife sources
    independent. The local contradiction is between generations 16 and 17. -/
theorem stride26_mixes_highLife :
    let first := FiveInput.stoppedInitial 128 [] true false false false false
    let second := shift (263,237) (FiveInput.stoppedInitial 128 [] false false false false true)
    ¬ ∀ time, evolve highLife time (configOr first second) =
      configOr (evolve highLife time first) (evolve highLife time second) := by
  change ¬ ∀ time, evolve highLife time (configOr sourceA (shift shiftB sourceB)) =
    configOr (evolve highLife time sourceA) (evolve highLife time (shift shiftB sourceB))
  intro independent
  have aTrace (time : Nat) : evolve highLife time sourceA = viewA time :=
    queryAt_exact true 128 [] true false false false false (by decide) time
  have bTrace (time : Nat) : evolve highLife time (shift shiftB sourceB) = viewB time := by
    have trace : evolve highLife time sourceB = queryAt true 128 [] false false false false true time :=
      queryAt_exact true 128 [] false false false false true (by decide) time
    exact (evolve_shift highLife time sourceB shiftB).trans (congrArg (shift shiftB) trace)
  have agreement := congrFun (independent 17) site
  change step highLife (evolve highLife 16 (configOr sourceA (shift shiftB sourceB))) site = _ at agreement
  rw [independent 16,aTrace,bTrace,highLifeSlice.1,aTrace,bTrace] at agreement
  simp [configOr,highLifeSlice.2.1,highLifeSlice.2.2] at agreement

/-- Geometry of a physical slot. Input replacement preserves the anchor
    and the distance used to plant the fourth carrier. -/
structure SourceSlot where
  anchor : Point
  distance : Nat
  distant : 128 ≤ distance

structure SourceInputs where
  fourth : Bool
  fifth : Bool
  a : Bool
  b : Bool
  c : Bool

def SourceInputs.payload (inputs : SourceInputs) : Bool :=
  inputs.a && inputs.b && inputs.c && inputs.fifth && inputs.fourth

def SourceSlot.seed (slot : SourceSlot) (inputs : SourceInputs) : Config :=
  shift slot.anchor (FiveInput.initial slot.distance inputs.fourth inputs.fifth inputs.a inputs.b inputs.c)

private abbrev rule := PlanarRaster.rasterRule

private theorem supported (high : Bool) : rule high = life ∨ rule high = highLife := by
  cases high
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The spacing check depends only on slot geometry. -/
def Spaced (stride : Nat) (slots : List SourceSlot) : Prop :=
  slots.Pairwise (fun left right => transverse left.anchor+(stride : Int) ≤ transverse right.anchor)

def placedSeed (slots : List SourceSlot) (inputs : Fin slots.length → SourceInputs) : Config :=
  overlay ((List.finRange slots.length).map fun i => slots[i.val].seed (inputs i))

private def atSlot (slots : List SourceSlot) (high : Bool) (tick : Nat) (i : Fin slots.length) : TransverseBand :=
  (FiveInput.sourceBand high tick).move (transverse slots[i.val].anchor)

private theorem source_slot_support (high : Bool) (slot : SourceSlot) (inputs : SourceInputs) (tick : Nat) :
    ((FiveInput.sourceBand high tick).move (transverse slot.anchor)).Bounded (evolve (rule high) tick (slot.seed inputs)) := by
  unfold SourceSlot.seed
  rw [evolve_shift]
  exact TransverseBand.Bounded.translate
    (FiveInput.source_band high slot.distance inputs.fourth inputs.fifth inputs.a inputs.b inputs.c slot.distant tick) slot.anchor

private theorem movedBands_apart {high : Bool} {a b : Point}
    (apart : transverse a+(FiveInput.sourceStride high : Int) ≤ transverse b) (tick : Nat) :
    ((FiveInput.sourceBand high tick).move (transverse a)).hi+4 ≤
      ((FiveInput.sourceBand high tick).move (transverse b)).lo := by
  have width := FiveInput.sourceBand_width high tick
  change (FiveInput.sourceBand high tick).hi+transverse a+4 ≤ (FiveInput.sourceBand high tick).lo+transverse b
  omega

private theorem indexOrder (slots : List SourceSlot) {stride : Nat} (spaced : Spaced stride slots) (high : Bool)
    (enough : FiveInput.sourceStride high ≤ stride) (time : Nat) :
    (List.finRange slots.length).Pairwise (fun i j => (atSlot slots high time i).hi+4 ≤ (atSlot slots high time j).lo) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ordered
  have li : i < slots.length := by simpa using hi
  have lj : j < slots.length := by simpa using hj
  have lanes := List.pairwise_iff_getElem.mp spaced i j li lj ordered
  have apart : transverse slots[i].anchor+(FiveInput.sourceStride high : Int) ≤ transverse slots[j].anchor := by omega
  simpa only [atSlot,List.getElem_finRange] using movedBands_apart (high := high) apart time

/-- Simultaneously instantiate any number of slots. Every clocked layer
    is the union of the separately computed layers. -/
theorem placed_evolution (high : Bool) (slots : List SourceSlot)
    (spaced : Spaced (FiveInput.sourceStride high) slots) (inputs : Fin slots.length → SourceInputs) (time : Nat) :
    evolve (rule high) time (placedSeed slots inputs) =
      overlay ((List.finRange slots.length).map fun i => evolve (rule high) time (slots[i.val].seed (inputs i))) :=
  evolve_overlay_bands (supported high) (List.finRange slots.length) (fun i => slots[i.val].seed (inputs i))
    (fun i tick => atSlot slots high tick i) (fun i _ tick => source_slot_support high slots[i.val] (inputs i) tick)
    (indexOrder slots spaced high (Nat.le_refl _)) time

/-- The comparison is uniform over all allowed source distances, input
    assignments and longitudinal offsets. -/
def GuaranteesStride (high : Bool) (stride : Nat) : Prop :=
  ∀ (left right : SourceSlot) (a b : SourceInputs),
    transverse left.anchor+(stride : Int) ≤ transverse right.anchor →
    ∀ tick, evolve (rule high) tick (configOr (left.seed a) (right.seed b)) =
      configOr (evolve (rule high) tick (left.seed a)) (evolve (rule high) tick (right.seed b))

private theorem stride_suffices (high : Bool) (stride : Nat) (enough : FiveInput.sourceStride high ≤ stride) :
    GuaranteesStride high stride := by
  intro left right a b apart time
  apply evolve_configOr_until_oppositeCorners (supported high)
  intro tick _
  apply TransverseBand.oppositeCorners _ (source_slot_support high left a tick) (source_slot_support high right b tick)
  exact movedBands_apart (high := high) (by omega) tick

private theorem empty_slots (d : Nat) (fourth fifth a b c : Bool) :
    FiveInput.stoppedInitial d [] fourth fifth a b c = FiveInput.initial d fourth fifth a b c := by
  funext p
  simp [FiveInput.stoppedInitial,StoppedRelayNetwork.stops,StoppedRelayNetwork.plan,
    RepeatedGliderRelay.schedule,RepeatedGliderRelay.controls,overlay,configOr,emptyConfig]

private theorem origin_shift (input : Config) : shift (0,0) input = input := by
  funext p
  have zero : sub p (0,0) = p := by cases p; simp [sub]
  exact congrArg input zero

theorem guaranteesStride_iff (high : Bool) (stride : Nat) :
    GuaranteesStride high stride ↔ FiveInput.sourceStride high ≤ stride := by
  constructor
  · intro valid
    by_cases enough : FiveInput.sourceStride high ≤ stride
    · exact enough
    exfalso
    cases high
    · let first : SourceSlot := ⟨(0,0),163,by decide⟩
      let second : SourceSlot := ⟨(56,-33),128,by decide⟩
      let inputs : SourceInputs := ⟨true,true,false,true,true⟩
      have separation : transverse first.anchor+(stride : Int) ≤ transverse second.anchor := by
        change (0 : Int)+(stride : Int) ≤ 89
        change ¬ 90 ≤ stride at enough
        omega
      have run := valid first second inputs inputs separation
      change ∀ time, evolve life time (configOr (shift (0,0) _) (shift (56,-33) _)) =
        configOr (evolve life time (shift (0,0) _)) (evolve life time (shift (56,-33) _)) at run
      simp only [origin_shift] at run
      exact FiveInput.stride89_mixes_life run
    · let first : SourceSlot := ⟨(0,0),128,by decide⟩
      let second : SourceSlot := ⟨(263,237),128,by decide⟩
      let a : SourceInputs := ⟨true,false,false,false,false⟩
      let b : SourceInputs := ⟨false,false,false,false,true⟩
      have separation : transverse first.anchor+(stride : Int) ≤ transverse second.anchor := by
        change (0 : Int)+(stride : Int) ≤ 26
        change ¬ 27 ≤ stride at enough
        omega
      have run := valid first second a b separation
      change ∀ time, evolve highLife time (configOr (shift (0,0) _) (shift (263,237) _)) =
        configOr (evolve highLife time (shift (0,0) _)) (evolve highLife time (shift (263,237) _)) at run
      simp only [origin_shift] at run
      apply stride26_mixes_highLife
      simpa only [empty_slots] using run
  · exact stride_suffices high stride

private theorem probeFits (high : Bool) (distance cycle : Nat) (phase : Fin 4) (time : Nat) (p : Point)
    (near : within 1 (FiveInput.outputCenter distance cycle phase) p) :
    (FiveInput.sourceBand high time).contains p := by
  apply FiveInput.sourceBand.of_core
  have relative : -5 ≤ transverse p ∧ transverse p ≤ 0 := by
    change within 1 (add ((distance : Int)+cycle,(distance : Int)+cycle) (FiveInput.center phase)) p at near
    unfold FiveInput.center at near
    unfold transverse
    split at near <;> simp only [add,Prod.fst,Prod.snd] at near <;> omega
  cases high <;> simp only [FiveInput.sourceCoreBand,Bool.false_eq_true,if_false,if_true,TransverseBand.contains] <;> omega

theorem placed_output (high : Bool) (slots : List SourceSlot) (spaced : Spaced (FiveInput.sourceStride high) slots)
    (inputs : Fin slots.length → SourceInputs) (i : Fin slots.length) (cycle : Nat) (phase : Fin 4) :
    let slot := slots[i.val]
    let time := 49+4*slot.distance+(4*cycle+phase)
    agreeWithin 1 (add slot.anchor (FiveInput.outputCenter slot.distance cycle phase))
      (evolve (rule high) time (placedSeed slots inputs))
      (fun p => (inputs i).payload &&
        shift ((slot.distance : Int)+cycle,(slot.distance : Int)+cycle) (finitePattern (FiveInput.outputPhase phase))
          (sub p slot.anchor)) := by
  let slot := slots[i.val]
  let time := 49+4*slot.distance+(4*cycle+phase)
  let frames := fun j : Fin slots.length => evolve (rule high) time (slots[j.val].seed (inputs j))
  change agreeWithin 1 _ (evolve (rule high) time (placedSeed slots inputs)) _
  rw [placed_evolution high slots spaced inputs time]
  intro p near
  have rel : within 1 (FiveInput.outputCenter slot.distance cycle phase) (sub p slot.anchor) := by
    change within 1 (add slot.anchor (FiveInput.outputCenter slot.distance cycle phase)) p at near
    simp only [add,sub,Prod.fst,Prod.snd] at near ⊢
    omega
  have own : (atSlot slots high time i).contains p :=
    (TransverseBand.move_iff _ slot.anchor p).mpr (probeFits high slot.distance cycle phase time _ rel)
  have independent : overlay ((List.finRange slots.length).map frames) p = frames i p := by
    apply Bool.eq_iff_iff.mpr
    rw [overlay_live]
    constructor
    · rintro ⟨frame,mem,live⟩
      obtain ⟨j,present,rfl⟩ := List.mem_map.mp mem
      by_cases same : j.val = i.val
      · rw [Fin.ext same] at live
        exact live
      · have theirs : (atSlot slots high time j).contains p := source_slot_support high slots[j.val] (inputs j) time p live
        have layout := List.pairwise_iff_getElem.mp spaced
        by_cases earlier : j.val < i.val
        · have apart := movedBands_apart (high := high)
            (layout j.val i.val j.isLt i.isLt earlier) time
          have upper := theirs.2
          have lower := own.1
          change (atSlot slots high time j).hi+4 ≤ (atSlot slots high time i).lo at apart
          omega
        · have apart := movedBands_apart (high := high)
            (layout i.val j.val i.isLt j.isLt (by omega)) time
          have upper := own.2
          have lower := theirs.1
          change (atSlot slots high time i).hi+4 ≤ (atSlot slots high time j).lo at apart
          omega
    · intro active
      have member : i ∈ List.finRange slots.length := List.mem_iff_getElem.mpr
        ⟨i.val,by simp,by simp⟩
      exact ⟨frames i,List.mem_map.mpr ⟨i,member,rfl⟩,active⟩
  change overlay ((List.finRange slots.length).map frames) p = _
  rw [independent]
  unfold frames SourceSlot.seed
  rw [evolve_shift]
  exact FiveInput.outputWindow (rule high) (supported high) slot.distance cycle phase (inputs i).fourth
    (inputs i).fifth (inputs i).a (inputs i).b (inputs i).c slot.distant _ rel

def SourceSlot.marker (slot : SourceSlot) : Point :=
  add slot.anchor ((slot.distance : Int)-9,(slot.distance : Int)-7)

def readMarker (high : Bool) (slots : List SourceSlot)
    (inputs : Fin slots.length → SourceInputs) (i : Fin slots.length) : Bool :=
  let slot := slots[i.val]
  evolve (rule high) (49+4*slot.distance) (placedSeed slots inputs) slot.marker

theorem readMarker_exact (high : Bool) (slots : List SourceSlot) (spaced : Spaced (FiveInput.sourceStride high) slots)
    (inputs : Fin slots.length → SourceInputs) (i : Fin slots.length) :
    readMarker high slots inputs i = (inputs i).payload := by
  let slot := slots[i.val]
  let p := slot.marker
  have near : within 1 (add slot.anchor (FiveInput.outputCenter slot.distance 0 0)) p := by
    change within 1 (add slot.anchor (add ((slot.distance : Int)+0,(slot.distance : Int)+0) (-10,-7))) p
    simp only [p,SourceSlot.marker,add,Prod.fst,Prod.snd]
    omega
  have answer := placed_output high slots spaced inputs i 0 0 p near
  have base : sub (sub p slot.anchor) ((slot.distance : Int),(slot.distance : Int)) = (-9,-7) := by
    apply Prod.ext <;> simp [p,SourceSlot.marker,add,sub] <;> omega
  have occupied : finitePattern (FiveInput.outputPhase 0) (-9,-7) = true := by decide +kernel
  change readMarker high slots inputs i =
    ((inputs i).payload && finitePattern (FiveInput.outputPhase 0)
      (sub (sub p slot.anchor) ((slot.distance : Int),(slot.distance : Int)))) at answer
  rw [base,occupied,Bool.and_true] at answer
  exact answer

/-- Arbitrary slot-local restrictions are complete for the family.
    Joint terminal readings are feasible exactly when each slot has a fill. -/
theorem outputs_satisfiable_iff (high : Bool) (slots : List SourceSlot)
    (spaced : Spaced (FiveInput.sourceStride high) slots)
    (allowed : Fin slots.length → SourceInputs → Prop) (wanted : Fin slots.length → Bool) :
    (∃ fills : Fin slots.length → SourceInputs, ∀ i,
      allowed i (fills i) ∧ readMarker high slots fills i = wanted i) ↔
      ∀ i, ∃ fill, allowed i fill ∧ fill.payload = wanted i := by
  constructor
  · rintro ⟨fills,ok⟩ i
    exact ⟨fills i,(ok i).1,(readMarker_exact high slots spaced fills i).symm.trans (ok i).2⟩
  · intro localFill
    let fills := fun i => Classical.choose (localFill i)
    refine ⟨fills,fun i => ?_⟩
    have selected := Classical.choose_spec (localFill i)
    exact ⟨selected.1,(readMarker_exact high slots spaced fills i).trans selected.2⟩

end CVLab.ParallelFiveInputSources
