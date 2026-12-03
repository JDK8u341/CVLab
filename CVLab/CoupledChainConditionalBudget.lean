import CVLab.IndependentChainConditionalBudget

namespace CVLab.CoupledChainConditionalBudget

open HighLifeRowBlocks.Clause
open IndependentGliderQueries (Thresholds)
open IndependentChainConditionalBudget (Layout)
open ThresholdSeamClosure

abbrev widths (n : Nat) : Fin 2 → Nat := fun _ => n

def alignedSeams (n : Nat) : List (Seam (widths n)) :=
  (List.finRange n).flatMap fun i => [⟨0,i,1,i⟩,⟨1,i,0,i⟩]

theorem alignedSeams_exact {n : Nat} (t : Thresholds (widths n)) :
    (∀ e ∈ alignedSeams n, e.fits (fun i => (t i).val)) ↔ t 0 = t 1 := by
  constructor
  · intro fits
    apply (Chain.fixed_markers (List.finRange n)).mpr mem_finRange (t 0) (t 1)
    intro slot _
    have forward : (⟨0,slot,1,slot⟩ : Seam (widths n)) ∈ alignedSeams n :=
      List.mem_flatMap.mpr ⟨slot,mem_finRange slot,by simp⟩
    have reverse : (⟨1,slot,0,slot⟩ : Seam (widths n)) ∈ alignedSeams n :=
      List.mem_flatMap.mpr ⟨slot,mem_finRange slot,by simp⟩
    exact Bool.eq_iff_iff.mpr ⟨fun on => decide_eq_true (fits _ forward (of_decide_eq_true on)),
      fun on => decide_eq_true (fits _ reverse (of_decide_eq_true on))⟩
  · intro same e listed
    obtain ⟨i,_,belongs⟩ := List.mem_flatMap.mp listed
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at belongs
    rcases belongs with rfl | rfl
    · simp [Seam.fits, same]
    · simp [Seam.fits, same]

variable {n : Nat}

def root (layout : Layout (widths n)) : Summary layout.size :=
  MarkerInterface.compile (alignedSeams n) [] layout.name

theorem root_closed (layout : Layout (widths n)) : (root layout).Closed := by
  unfold root MarkerInterface.compile summarizeLocal
  exact summarize_closed _ _

def values (layout : Layout (widths n)) (t : Fin (n+1)) : Fin layout.size → Bool :=
  layout.values (fun _ => t)

theorem root_exact (layout : Layout (widths n)) (v : Fin layout.size → Bool) :
    (root layout).Accepts v ↔ ∃ t, values layout t = v := by
  unfold root
  rw [MarkerInterface.compile_exact]
  constructor
  · rintro ⟨t,admitted,_,same⟩
    have aligned := (alignedSeams_exact t).mp admitted
    have all (i : Fin 2) : t i = t 0 := by
      have bound := i.isLt
      have cases : i.val = 0 ∨ i.val = 1 := by omega
      rcases cases with off | on
      · rw [show i = 0 from Fin.ext off]
      · rw [show i = 1 from Fin.ext on, aligned]
    refine ⟨t 0,funext fun i => ?_⟩
    have matched := same i
    change Chain.bits (t (layout.port i).1) (layout.port i).2 = v i at matched
    rw [all (layout.port i).1] at matched
    exact matched
  · rintro ⟨t,rfl⟩
    exact ⟨fun _ => t, (alignedSeams_exact _).mpr rfl, by simp, fun _ => rfl⟩

def plan (layout : Layout (widths n)) : ProjectedWitness layout.size :=
  (WitnessTransfer.identity layout.size).project (root layout) (List.finRange layout.size)

private theorem plan_exact (layout : Layout (widths n)) (v : Fin layout.size → Bool) (legal : (root layout).Accepts v) :
    (plan layout).read ((plan layout).input v) = (List.finRange layout.size).map v := by
  rw [plan,WitnessTransfer.project_exact _ _ (root_closed layout) _ v legal,WitnessTransfer.run_identity]

private def slots (layout : Layout (widths n)) (keys : List (Fin layout.size)) : List (Fin n) :=
  keys.map fun i => (layout.port i).2

private theorem liftSlots (layout : Layout (widths n)) (marks : List (Fin n)) :
    ∃ key : List (Fin layout.size), slots layout key = marks := by
  classical
  let pick := fun i : Fin n => Classical.choose (layout.covers ⟨0,i⟩)
  refine ⟨marks.map pick, ?_⟩
  rw [slots,List.map_map]
  calc
    _ = marks.map id := List.map_congr_left fun i _ =>
      eq_of_heq (Sigma.ext_iff.mp (Classical.choose_spec (layout.covers ⟨0,i⟩))).2
    _ = _ := List.map_id _

private theorem map_values (layout : Layout (widths n)) (keys : List (Fin layout.size)) (t : Fin (n+1)) :
    keys.map (values layout t) = (slots layout keys).map (Chain.bits t) := by
  rw [slots,List.map_map]
  rfl

private theorem values_injective (layout : Layout (widths n)) (a c : Fin (n+1)) (same : values layout a = values layout c) :
    a = c := by
  have equal := layout.values_injective same
  exact congrFun equal 0

private theorem determines_iff (layout : Layout (widths n)) (outer key : List (Fin layout.size)) (t : Fin (n+1)) :
    (plan layout).DeterminesFiber (root layout) outer (values layout t) key ↔
      let span := Chain.markerBounds (slots layout outer) t
      ∀ i : Fin n, span.1 ≤ i.val → i.val < span.2 → i ∈ slots layout key := by
  dsimp only
  rw [← Chain.interval_markers]
  have admit (x : Fin (n+1)) : (root layout).Accepts (values layout x) := (root_exact layout _).mpr ⟨x,rfl⟩
  have fiber (x : Fin (n+1)) :
      let span := Chain.markerBounds (slots layout outer) t
      span.1 ≤ x.val ∧ x.val ≤ span.2 ↔ outer.map (values layout x) = outer.map (values layout t) := by
    dsimp only
    rw [map_values, map_values, Chain.markerBounds_exact]
  constructor
  · intro works a c lowA highA lowC highC same
    have equalRead := works (values layout a) (values layout c) (admit a) (admit c)
      ((fiber a).mp ⟨lowA,highA⟩) ((fiber c).mp ⟨lowC,highC⟩) (by
        apply List.map_inj_left.mp
        rw [map_values,map_values]
        exact List.map_inj_left.mpr same)
    rw [plan_exact layout _ (admit a),plan_exact layout _ (admit c)] at equalRead
    exact values_injective layout a c (funext fun i => List.map_inj_left.mp equalRead i (mem_finRange i))
  · intro works a c legalA legalC sameA sameC agreement
    obtain ⟨ta,rfl⟩ := (root_exact layout a).mp legalA
    obtain ⟨tc,rfl⟩ := (root_exact layout c).mp legalC
    obtain ⟨lowA,highA⟩ := (fiber ta).mpr sameA
    obtain ⟨lowC,highC⟩ := (fiber tc).mpr sameC
    have agree := List.map_inj_left.mpr agreement
    rw [map_values,map_values] at agree
    rw [works ta tc lowA highA lowC highC (List.map_inj_left.mp agree)]

/-- Aligned bidirectional seams make the two markers of each slot interchangeable. -/
theorem key_width (layout : Layout (widths n)) (outer : List (Fin layout.size)) (t : Fin (n+1)) :
    let span := Chain.markerBounds (slots layout outer) t
    ((plan layout).specialize (root layout) outer (values layout t)).key.length = span.2-span.1 := by
  let span := Chain.markerBounds (slots layout outer) t
  let necessary := Chain.intervalKey span.1 span.2 (Chain.markerBounds_upper ..)
  let key := ((plan layout).specialize (root layout) outer (values layout t)).key
  have admit := (root_exact layout _).mpr ⟨t,rfl⟩
  have minimal := (plan layout).specialize_minimal (root layout) (root_closed layout) outer (values layout t) admit
  have required : ∀ i ∈ necessary, i ∈ slots layout key := by
    intro i appears
    obtain ⟨lo,hi⟩ := (Chain.mem_intervalKey ..).mp appears
    exact (determines_iff layout outer key t).mp minimal.1 i lo hi
  have lower := nodup_length_of_subset necessary (slots layout key) (Chain.intervalKey_distinct ..) required
  obtain ⟨candidate,mapped⟩ := liftSlots layout necessary
  have good := (determines_iff layout outer candidate t).mpr (fun i lo hi => by
    rw [mapped]
    exact (Chain.mem_intervalKey ..).mpr ⟨lo,hi⟩)
  have upper := minimal.2 candidate good
  have size : candidate.length = span.2-span.1 := by
    simpa [slots,necessary,Chain.intervalKey] using congrArg List.length mapped
  exact Nat.le_antisymm (by rwa [← size])
    (by simpa [necessary,Chain.intervalKey,slots] using lower)

theorem exact_budget (layout : Layout (widths n)) (p b : Nat) :
    (∃ outer : List (Fin layout.size), outer.length ≤ p ∧ ∀ t : Fin (n+1),
      ((plan layout).specialize (root layout) outer (values layout t)).key.length ≤ b) ↔
      n+1 ≤ (p+1)*(b+1) := by
  rw [← Chain.two_stage_budget]
  constructor
  · rintro ⟨outer,fits,budget⟩
    refine ⟨slots layout outer, by simpa [slots] using fits, (Chain.fiberWidth_iff_bounds ..).mp ?_⟩
    intro t
    rw [← key_width]
    exact budget t
  · rintro ⟨marks,fits,budget⟩
    obtain ⟨outer,mapped⟩ := liftSlots layout marks
    have size : outer.length = marks.length := by simpa [slots] using congrArg List.length mapped
    refine ⟨outer, by rwa [size], fun t => ?_⟩
    rw [key_width,mapped]
    exact (Chain.fiberWidth_iff_bounds ..).mpr budget t

end CVLab.CoupledChainConditionalBudget
