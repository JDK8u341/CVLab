import CVLab.DiagonalFront
import CVLab.PackedPlanarReplay

namespace CVLab

private def tipOffsets : List Point :=
  [(-2,-2),(-2,-1),(-2,0),(-2,1),(-1,-2),(-1,-1),(-1,0),(0,-2),(0,-1),(1,-2)]

/-- The ten lattice sites in the two-step cone on or behind the old cap. -/
def diagonalTipOffset (i : Fin 10) : Point := tipOffsets[i.val]'(by exact i.isLt)

private theorem tipRange_has (i : Fin 10) : i ∈ List.finRange 10 :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

private theorem tipOffset_exists (p : Point) (near : within 2 (0,0) p) (behind : longitudinal p ≤ -1) :
    ∃ i, diagonalTipOffset i = p := by
  rcases p with ⟨x,y⟩
  have inside : (x,y) ∈ tipOffsets := by
    simp only [tipOffsets,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    simp only [within,longitudinal,Prod.fst,Prod.snd] at near behind
    omega
  obtain ⟨i,below,atIndex⟩ := List.mem_iff_getElem.mp inside
  exact ⟨⟨i,below⟩,atIndex⟩

@[nospecialize] private def tipPatch (bits : Fin 10 → Bool) : Config :=
  fun p => (List.finRange 10).any fun i => decide (p = diagonalTipOffset i) && bits i

/-- A fixed-size Boolean update on the leading diagonal after two steps. -/
@[nospecialize] def diagonalTipUpdate (rule : Rule) (bits : Fin 10 → Bool) : Bool :=
  evolve rule 2 (tipPatch bits) (0,0)

theorem diagonalTipUpdate_exact (rule : Rule) {level : Int} {input : Config}
    (bound : DiagonalBound level input) (target : Point) (atTip : longitudinal target = level+1) :
    evolve rule 2 input target =
      diagonalTipUpdate rule (fun i => input (add target (diagonalTipOffset i))) := by
  let r := fun q => input (add target q)
  have cap (site : Point) (live : r site = true) : longitudinal site ≤ -1 := by
    have below := bound _ live
    simp only [longitudinal,add,Prod.fst,Prod.snd] at below atTip ⊢
    omega
  have fill : agreeWithin 2 (0,0) r (tipPatch (fun i => r (diagonalTipOffset i))) := by
    intro site near
    apply Bool.eq_iff_iff.mpr
    simp only [tipPatch,List.any_eq_true,tipRange_has,true_and,Bool.and_eq_true_iff,decide_eq_true_eq]
    constructor
    · intro live
      obtain ⟨i,rfl⟩ := tipOffset_exists site near (cap site live)
      exact ⟨i,rfl,live⟩
    · rintro ⟨i,rfl,live⟩
      exact live
  have formula := evolve_local rule 2 fill
  have translated : r = shift (-target.1,-target.2) input := by
    funext p
    change input (add target p) = input (sub p (-target.1,-target.2))
    apply congrArg input
    apply Prod.ext <;> simp [add,sub] <;> omega
  rw [translated,evolve_shift] at formula
  have identity : sub (0,0) (-target.1,-target.2) = target := by
    apply Prod.ext <;> simp [sub]
  change evolve rule 2 input (sub (0,0) (-target.1,-target.2)) = _ at formula
  rw [identity,← translated] at formula
  exact formula

private def tipChanges : List (SlotChange (fun _ : Fin 10 => Bool)) :=
  (List.finRange 10).map booleanChange

private def maskState (mask : Fin 1024) (i : Fin 10) : Bool := mask.val.testBit i.val

private def putBit (mask : Fin 1024) (i : Fin 10) (value : Bool) : Fin 1024 :=
  if maskState mask i = value then mask
  else ⟨mask.val ^^^ 2^i.val,Nat.xor_lt_two_pow mask.isLt (Nat.pow_lt_pow_of_lt (by decide) i.isLt)⟩

private theorem putBit_exact (mask : Fin 1024) (i : Fin 10) (value : Bool) :
    setSlot i value (maskState mask) = maskState (putBit mask i value) := by
  funext j
  by_cases hit : j = i
  · subst j
    rw [setSlot_self]
    by_cases bit : maskState mask i = value
    · simpa only [putBit,if_pos bit] using bit.symm
    · rw [putBit,if_neg bit]
      change value = (mask.val ^^^ 2^i.val).testBit i.val
      rw [Nat.testBit_xor,Nat.testBit_two_pow_self]
      change value = Bool.xor (maskState mask i) true
      cases val : maskState mask i <;> cases value <;> simp_all
  · rw [setSlot_other i value (maskState mask) j hit]
    by_cases bit : maskState mask i = value
    · simp only [putBit,if_pos bit]
    · have diff : i.val ≠ j.val := fun h => hit (Fin.ext h.symm)
      rw [putBit,if_neg bit]
      change mask.val.testBit j.val = (mask.val ^^^ 2^i.val).testBit j.val
      simp only [Nat.testBit_xor,Nat.testBit_two_pow_of_ne diff,Bool.xor_false]

@[nospecialize] private def xorMasks (value : Fin 1024 → Bool) : List (Fin 10) → Fin 1024 → Bool
  | [], mask => value mask
  | i::tail, mask => Bool.xor (xorMasks value tail (putBit mask i false)) (xorMasks value tail (putBit mask i true))

private theorem xorMasks_exact (f : (Fin 10 → Bool) → Bool) (value : Fin 1024 → Bool)
    (correct : ∀ mask, f (maskState mask) = value mask) (slots : List (Fin 10)) (mask : Fin 1024) :
    slotDifferences (slots.map booleanChange) f (maskState mask) = xorMasks value slots mask := by
  induction slots generalizing mask with
  | nil => exact correct mask
  | cons i tail ih =>
    change Bool.xor
      (slotDifferences (tail.map booleanChange) f (setSlot i false (maskState mask)))
      (slotDifferences (tail.map booleanChange) f (setSlot i true (maskState mask))) = _
    rw [putBit_exact,putBit_exact,ih,ih]
    rfl

private def tipSeed (bits : Fin 10 → Bool) : List Point :=
  ((List.finRange 10).filter bits).map diagonalTipOffset

private theorem tipSeed_exact (bits : Fin 10 → Bool) :
    finitePattern (tipSeed bits) = tipPatch bits := by
  funext site
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern,tipSeed,tipPatch,List.contains_iff_mem,List.mem_map,List.mem_filter,List.any_eq_true,
    tipRange_has,true_and,Bool.and_eq_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨i,live,equal⟩
    exact ⟨i,equal.symm,live⟩
  · rintro ⟨i,equal,live⟩
    exact ⟨i,live,equal.symm⟩

private def tipRaster : PlanarRaster := ⟨(-5,-5),10,10⟩

@[nospecialize] private def runTip (high : Bool) (mask : Fin 1024) : Option (BitVec tipRaster.capacity) :=
  tipRaster.replay high 2 (tipRaster.encode (tipSeed (maskState mask)))

@[nospecialize] private def packedTip (high : Bool) (mask : Fin 1024) : Bool :=
  (runTip high mask).any fun row => tipRaster.read row (0,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 160000000 in
private theorem runsAccept : ∀ (high : Bool) (mask : Fin 1024), (runTip high mask).isSome = true := by
  decide +kernel

private theorem packedTip_exact (high : Bool) (mask : Fin 1024) :
    diagonalTipUpdate (PlanarRaster.rasterRule high) (maskState mask) = packedTip high mask := by
  have fits (i : Fin 10) : tipRaster.contains (diagonalTipOffset i) := by
    have all : ∀ j : Fin 10, tipRaster.contains (diagonalTipOffset j) := by decide +kernel
    exact all i
  have encode := tipRaster.encode_exact (tipSeed (maskState mask)) (fun p member => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact fits i)
  rw [tipSeed_exact] at encode
  unfold diagonalTipUpdate packedTip
  cases trace : runTip high mask with
  | none =>
    have accepted := runsAccept high mask
    rw [trace] at accepted
    contradiction
  | some row =>
    change tipRaster.replay high 2 (tipRaster.encode (tipSeed (maskState mask))) = some row at trace
    have lands := tipRaster.replay_exact high 2 _ _ trace
    rw [encode] at lands
    exact congrFun lands (0,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
private theorem mixedKernel : ∀ high : Bool, xorMasks (packedTip high) (List.finRange 10) 0 = true := by
  decide +kernel

private theorem tipMixed (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    slotDifferences tipChanges (diagonalTipUpdate rule) (fun _ => false) = true := by
  have vacant : maskState 0 = (fun _ => false) := by funext i; simp [maskState]
  have both (high : Bool) :
      slotDifferences tipChanges (diagonalTipUpdate (PlanarRaster.rasterRule high)) (fun _ => false) = true := by
    rw [← vacant]
    exact (xorMasks_exact _ _ (packedTip_exact high) (List.finRange 10) 0).trans (mixedKernel high)
  rcases supported with rfl | rfl
  · exact both false
  · exact both true

/-- The leading diagonal has maximal degree in its ten local Boolean inputs. -/
theorem diagonalTip_degree (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    SlotDegree 10 (diagonalTipUpdate rule) ∧ ¬ SlotDegree 9 (diagonalTipUpdate rule) := by
  constructor
  · exact slotDegree_of_complete_support (List.finRange 10) tipRange_has
      (diagonalTipUpdate rule)
  · intro lower
    have distinct : (tipChanges.map SlotChange.slot).Nodup := by decide +kernel
    have equation := slotDegree_annihilated lower tipChanges distinct (by decide)
    have zero := congrFun equation (fun _ => false)
    change slotDifferences tipChanges (diagonalTipUpdate rule) (fun _ => false) = false at zero
    rw [tipMixed rule supported] at zero
    contradiction

private def shallowSeed : List Point := [(-2,0),(-2,1),(-1,0)]

/-- Agreement on the first three old diagonals cannot determine the new
    front. The fourth diagonal can change a leading-edge birth. -/
theorem threeDiagonals_insufficient (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let low := finitePattern shallowSeed
    let high := finitePattern ((-2,-2)::shallowSeed)
    DiagonalBound (-1) low ∧ DiagonalBound (-1) high ∧
      (∀ site, -3 ≤ longitudinal site → low site = high site) ∧
      evolve rule 2 low (0,0) = false ∧ evolve rule 2 high (0,0) = true := by
  dsimp
  have bounds (extra : Bool) :
        (if extra then (-2,-2)::shallowSeed else shallowSeed).all (fun p => decide (longitudinal p ≤ -1)) = true := by
    cases extra <;> decide +kernel
  refine ⟨fun p live => of_decide_eq_true (List.all_eq_true.mp (bounds false) p (List.contains_iff_mem.mp live)),
    fun p live => of_decide_eq_true (List.all_eq_true.mp (bounds true) p (List.contains_iff_mem.mp live)),?_,?_⟩
  · intro site near
    apply Bool.eq_iff_iff.mpr
    simp only [finitePattern,List.contains_iff_mem,List.mem_cons]
    have unlike : site ≠ (-2,-2) := by intro same; rw [same] at near; contradiction
    exact ⟨Or.inr,fun live => live.resolve_left unlike⟩
  · rcases supported with rfl | rfl <;> decide +kernel

/-- An exact cap includes a live witness at the bounding diagonal. -/
def HasDiagonalCap (level : Int) (input : Config) : Prop :=
  DiagonalBound level input ∧ ∃ site, longitudinal site = level ∧ input site = true

/-- Retaining only a fixed number of leading diagonals fails as an exact
    state for the next two ticks, even when both caps are attained. -/
theorem fixedDiagonalBand_insufficient (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (positive : 0 < width) :
    let level : Int := (width : Int)-2
    ∃ first second : Config,
      HasDiagonalCap level first ∧ HasDiagonalCap level second ∧
      (∀ site, level+1-(width : Int) ≤ longitudinal site → first site = second site) ∧
      HasDiagonalCap (level+1) (evolve rule 2 first) ∧ HasDiagonalCap (level+1) (evolve rule 2 second) ∧
      evolve rule 2 first (0,0) = false ∧ evolve rule 2 second (0,0) = true := by
  let cap : Int := (width : Int)-2
  let delta : Point := (16,cap-20)
  let distant := shift delta (finitePattern glider1)
  let low : List Point := shallowSeed
  let high : List Point := (-2,-2)::shallowSeed
  obtain ⟨lowCap,highCap,agree,firstRead,secondRead⟩ := threeDiagonals_insufficient rule supported
  have above : ∀ site, distant site = true → 16 ≤ site.1 := by
    intro site seen
    have data : glider1.all (fun p => decide (0 ≤ p.1)) = true := by decide +kernel
    have bound := of_decide_eq_true (List.all_eq_true.mp data _ (List.contains_iff_mem.mp seen))
    simp only [sub,delta,Prod.fst,Prod.snd] at bound
    omega
  have capDistant : DiagonalBound cap distant := by
    have bound := (diagonalBound_sharp rule supported 0).1
    intro site seen
    have old := bound (sub site delta) seen
    simp only [longitudinal,sub,delta,Prod.fst,Prod.snd] at old ⊢
    omega
  have sample (site : Point) : sub (add site delta) delta = site := by
    apply Prod.ext <;> simp [add,sub] <;> omega
  have startLive : distant (add (1,3) delta) = true := by
    change finitePattern glider1 (sub (add (1,3) delta) delta) = true
    rw [sample]
    decide
  have laterLive : evolve rule 2 distant (add (2,3) delta) = true := by
    obtain ⟨_,s₁,s₂,_⟩ := shared_glider_steps supported
    rw [show distant = shift delta (finitePattern glider1) from rfl,evolve_shift]
    change evolve rule 2 (finitePattern glider1) (sub (add (2,3) delta) delta) = true
    rw [sample]
    simp only [evolve,s₁,s₂]
    decide +kernel
  have joined (seed : List Point) (initial : DiagonalBound (-1) (finitePattern seed))
      (side : seed.all (fun p => decide (p.1 ≤ -1)) = true) :
      HasDiagonalCap cap (configOr (finitePattern seed) distant) ∧
      HasDiagonalCap (cap+1) (evolve rule 2 (configOr (finitePattern seed) distant)) ∧
      evolve rule 2 (configOr (finitePattern seed) distant) (0,0) = evolve rule 2 (finitePattern seed) (0,0) := by
    have bounded : DiagonalBound cap (configOr (finitePattern seed) distant) := by
      intro p active
      rcases Bool.or_eq_true_iff.mp active with here | there
      · have inner := initial p here
        dsimp [cap]
        omega
      · exact capDistant p there
    refine ⟨⟨bounded,add (1,3) delta,by simp [longitudinal,add,delta] <;> omega,by simp [configOr,startLive]⟩,
      ⟨(diagonalBound_one_two rule supported bounded).2,add (2,3) delta,by simp [longitudinal,add,delta] <;> omega,?_⟩,?_⟩
    · have apart : agreeWithin 2 (add (2,3) delta) (configOr (finitePattern seed) distant) distant := by
        intro p close
        have nonlive : finitePattern seed p = false := by
          apply Bool.eq_false_iff.mpr
          intro active
          have rel := of_decide_eq_true (List.all_eq_true.mp side p (List.contains_iff_mem.mp active))
          simp only [add,delta,Prod.fst,Prod.snd] at close
          omega
        simp [configOr,nonlive]
      exact (evolve_local rule 2 apart).trans laterLive
    · apply evolve_local rule 2
      intro p close
      have absent : distant p = false := Bool.eq_false_iff.mpr (fun live => by have h := above p live; omega)
      simp [configOr,absent]
  obtain ⟨lowNow,lowLater,lowOutput⟩ := joined low lowCap (by decide +kernel)
  obtain ⟨highNow,highLater,highOutput⟩ := joined high highCap (by decide +kernel)
  refine ⟨configOr (finitePattern low) distant,configOr (finitePattern high) distant,
    lowNow,highNow,?_,lowLater,highLater,lowOutput.trans firstRead,highOutput.trans secondRead⟩
  intro site observed
  have deepEnough : -3 ≤ longitudinal site := by omega
  exact congrArg (fun bit => bit || distant site) (agree site deepEnough)

/-- The two rules share their diagonal speed, but differ in their exact
    leading-edge update on a six-cell input. -/
theorem diagonalTip_rules_differ :
    let seed := finitePattern [(-2,-2),(-2,-1),(-2,0),(-1,-2),(-1,0),(0,-2)]
    evolve life 2 seed (0,0) = false ∧ evolve highLife 2 seed (0,0) = true := by
  decide +kernel

end CVLab
