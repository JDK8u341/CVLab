import CVLab.ThresholdFiberPlan
import CVLab.ThresholdWeightedProbeSearch

namespace CVLab.ThresholdSeamClosure.Fiber

open EndpointSignatures (Legal portName)
open MarkerInterface (Name)
open IndependentChainConditionalBudget (Port Layout)
open IndependentGliderQueries (Thresholds)
open HighLifeRowBlocks.Clause
open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

variable {m : Nat} {widths : Fin m → Nat}

def Plan.box {seams : List (Seam widths)} (plan : Plan seams) : Bounds widths :=
  Bounds.ofFn (fun i => (plan.ends.least i).val) (fun i => (plan.ends.greatest i).val)
    (fun i => Nat.le_of_lt_succ (plan.ends.greatest i).isLt)

private theorem compile_box_exact {seams : List (Seam widths)} {g : Geometry seams}
    {observations : List (Observation widths)} {plan : Plan seams} (found : g.compile observations = some plan)
    (t : Thresholds widths) (legal : Legal seams t) :
    plan.box.Contains t ↔ Matches observations t := by
  obtain ⟨prepared,_,_⟩ := g.compile_exact observations found
  obtain ⟨low,high,between⟩ := prepare_exact seams observations prepared
  constructor
  · intro inside item used
    cases answer : item.2 with
    | false =>
      have bound : (plan.ends.least item.1.1).val ≤ (t item.1.1).val := by
        simpa [Plan.box] using (inside item.1.1).1
      have off := of_decide_eq_false ((low.2 item used).trans answer)
      change ¬ (plan.ends.least item.1.1).val ≤ item.1.2.val at off
      exact decide_eq_false (by change ¬ (t item.1.1).val ≤ item.1.2.val; omega)
    | true =>
      have bound : (t item.1.1).val ≤ (plan.ends.greatest item.1.1).val := by
        simpa [Plan.box] using (inside item.1.1).2
      have on : (plan.ends.greatest item.1.1).val ≤ item.1.2.val := of_decide_eq_true ((high.2 item used).trans answer)
      exact decide_eq_true (Nat.le_trans bound on)
  · intro seen i
    simpa [Plan.box] using between t legal seen i

private theorem clip_nested (a b : Extrema widths)
    (lower : ∀ i, (a.least i).val ≤ (b.least i).val)
    (upper : ∀ i, (b.greatest i).val ≤ (a.greatest i).val) (run : Run m) :
    (run.clip a).clip b = run.clip b := by
  have lo : max (max run.range.lo (a.least run.lane).val) (b.least run.lane).val =
      max run.range.lo (b.least run.lane).val := by
    rw [Nat.max_assoc,Nat.max_eq_right (lower run.lane)]
  have hi : min (min run.range.hi (a.greatest run.lane).val) (b.greatest run.lane).val =
      min run.range.hi (b.greatest run.lane).val := by
    rw [Nat.min_assoc,Nat.min_eq_right (upper run.lane)]
  simp [Run.clip,lo,hi]

private theorem restrict_nested (a b : Extrema widths)
    (lower : ∀ i, (a.least i).val ≤ (b.least i).val)
    (upper : ∀ i, (b.greatest i).val ≤ (a.greatest i).val) (runs : List (Run m)) :
    restrict b (restrict a runs) = restrict b runs := by
  induction runs with
  | nil => rfl
  | cons run rest ih =>
    by_cases active : 0 < (run.clip a).range.size
    · have begin : restrict a (run::rest) = run.clip a :: restrict a rest := by simp [restrict,active]
      rw [begin]
      change (((run.clip a).clip b :: (restrict a rest).map (Run.clip b)).filter _) =
        ((run.clip b :: rest.map (Run.clip b)).filter _)
      rw [clip_nested a b lower upper]
      simpa only [restrict,List.filter_cons,decide_eq_true_eq] using congrArg
        (fun tail => if 0 < (run.clip b).range.size then run.clip b :: tail else tail) ih
    · have hidden : ¬ 0 < (run.clip b).range.size := by
        have lo : max run.range.lo (a.least run.lane).val ≤ max run.range.lo (b.least run.lane).val :=
          Nat.max_le.mpr ⟨Nat.le_max_left ..,Nat.le_trans (lower _) (Nat.le_max_right ..)⟩
        have hi : min run.range.hi (b.greatest run.lane).val ≤ min run.range.hi (a.greatest run.lane).val :=
          Nat.le_min.mpr ⟨Nat.min_le_left ..,Nat.le_trans (Nat.min_le_right ..) (upper _)⟩
        simp only [Run.clip,Projection.Range.size] at active ⊢
        omega
      rw [show restrict a (run::rest) = restrict a rest from by simp [restrict,active],ih]
      simp [restrict,hidden]

/-- Add first reads to an existing closed plan, reusing its bounds and its surviving runs. -/
def Plan.refine {seams : List (Seam widths)} (plan : Plan seams) (additional : List (Observation widths)) :
    Option (Plan seams) :=
  (prepareBox seams (collect plan.box additional)).map fun ends => ⟨ends,restrict ends plan.runs⟩

/-- Incremental refinement returns the same plan as compiling the concatenated transcript. -/
theorem Geometry.refine_exact {seams : List (Seam widths)} (g : Geometry seams)
    (first additional : List (Observation widths)) {plan : Plan seams} (compiled : g.compile first = some plan) :
    plan.refine additional = g.compile (first++additional) := by
  let updated := collect plan.box additional
  let total := first++additional
  have equivalent (t : Thresholds widths) :
      Fits seams updated t ↔ Legal seams t ∧ Matches total t := by
    constructor
    · rintro ⟨legal,within⟩
      obtain ⟨inside,extra⟩ := (collect_exact plan.box additional t).mp within
      exact ⟨legal,(matches_append ..).mpr ⟨(compile_box_exact compiled t legal).mp inside,extra⟩⟩
    · rintro ⟨legal,seen⟩
      obtain ⟨initial,extra⟩ := (matches_append ..).mp seen
      exact ⟨legal,(collect_exact plan.box additional t).mpr ⟨(compile_box_exact compiled t legal).mpr initial,extra⟩⟩
  have domains :
      (prepareBox seams updated).isSome = true ↔ (prepare seams total).isSome = true := by
    rw [prepareBox_some,prepare_some]
    exact exists_congr equivalent
  cases saved : prepareBox seams updated with
  | none =>
    have dead : prepare seams total = none := Option.not_isSome_iff_eq_none.mp (fun live => by
      have impossible := domains.mpr live
      rw [saved] at impossible
      contradiction)
    simp [Plan.refine,Geometry.compile,← show updated = collect plan.box additional from rfl,← show total = first++additional from rfl,
      saved,dead]
  | some ends =>
    have live : (prepare seams total).isSome = true := domains.mp (by simp [saved])
    obtain ⟨rebuilt,fresh⟩ := Option.isSome_iff_exists.mp live
    obtain ⟨low,high,between⟩ := prepareBox_exact seams updated saved
    obtain ⟨lowFresh,highFresh,betweenFresh⟩ := prepare_exact seams total fresh
    have sameLow : ends.least = rebuilt.least := by
      funext i
      apply Fin.ext
      exact Nat.le_antisymm (between _ ((equivalent _).mpr lowFresh) i).1
        (betweenFresh _ ((equivalent _).mp low).1 ((equivalent _).mp low).2 i).1
    have sameHigh : ends.greatest = rebuilt.greatest := by
      funext i
      apply Fin.ext
      exact Nat.le_antisymm (betweenFresh _ ((equivalent _).mp high).1 ((equivalent _).mp high).2 i).2
        (between _ ((equivalent _).mpr highFresh) i).2
    have identical : ends = rebuilt := by cases ends; cases rebuilt; cases sameLow; cases sameHigh; rfl
    subst rebuilt
    have firstLow := ((collect_exact plan.box additional ends.least).mp low.2).1
    have firstHigh := ((collect_exact plan.box additional ends.greatest).mp high.2).1
    unfold Geometry.compile at compiled
    cases initialHit : prepare seams first with
    | none => simp [initialHit] at compiled
    | some prior =>
      have priorPlan : (⟨prior,restrict prior g.runs⟩ : Plan seams) = plan := by simpa [initialHit] using compiled
      have sameEnds : prior = plan.ends := congrArg Plan.ends priorPlan
      have lowers (i : Fin m) : (prior.least i).val ≤ (ends.least i).val := by
        rw [sameEnds]
        simpa [Plan.box] using (firstLow i).1
      have uppers (i : Fin m) : (ends.greatest i).val ≤ (prior.greatest i).val := by
        rw [sameEnds]
        simpa [Plan.box] using (firstHigh i).2
      have reuse : restrict ends plan.runs = restrict ends g.runs := by
        rw [← priorPlan]
        exact restrict_nested prior ends lowers uppers _
      change ((prepareBox seams updated).map fun e => (⟨e,restrict e plan.runs⟩ : Plan seams)) =
        ((prepare seams total).map fun e => (⟨e,restrict e g.runs⟩ : Plan seams))
      rw [saved,fresh]
      simp [reuse]

private def Bounds.sampleAt (bounds : Bounds widths) (sample : Name m → Bool) (lane : Fin m) (slot : Nat) :
    Bounds widths :=
  if inside : slot < widths lane then bounds.observe (⟨lane,⟨slot,inside⟩⟩,sample (lane,slot))
  else bounds

private def scanRun (sample : Name m → Bool) (lane : Fin m) :
    Nat → Nat → Bounds widths → Bounds widths
  | 0, _, box => box
  | n+1, start, box => scanRun sample lane n (start+1) (box.sampleAt sample lane start)

private theorem scanRun_exact (sample : Name m → Bool) (lane : Fin m) (n start : Nat) (box : Bounds widths)
    (t : Thresholds widths) (valid : start+n ≤ widths lane ∨ n = 0) :
    (scanRun sample lane n start box).Contains t ↔ box.Contains t ∧
      ∀ i, start ≤ i → i < start+n → MarkerInterface.bit t (lane,i) = sample (lane,i) := by
  induction n generalizing start box with
  | zero => exact ⟨fun inside => ⟨inside,fun i lo hi => False.elim (by omega)⟩,And.left⟩
  | succ n ih =>
    have inside : start < widths lane := by omega
    rw [scanRun,ih _ _ (by omega),Bounds.sampleAt,dif_pos inside,Bounds.observe_exact]
    change (box.Contains t ∧ MarkerInterface.bit t (lane,start) = sample (lane,start)) ∧
      (∀ i, start+1 ≤ i → i < start+1+n → _) ↔ _
    constructor
    · rintro ⟨⟨prior,first⟩,rest⟩
      refine ⟨prior,fun i lo hi => ?_⟩
      by_cases here : i = start
      · exact here.symm ▸ first
      · exact rest i (by omega) (by omega)
    · rintro ⟨prior,same⟩
      exact ⟨⟨prior,same start (Nat.le_refl _) (by omega)⟩,fun i lo hi => same i (by omega) (by omega)⟩

private def scan (sample : Name m → Bool) (runs : List (Run m)) (box : Bounds widths) : Bounds widths :=
  runs.foldl (fun bounds run => scanRun sample run.lane run.range.size run.range.lo bounds) box

private theorem scan_exact (sample : Name m → Bool) (runs : List (Run m)) (box : Bounds widths)
    (t : Thresholds widths) (valid : ∀ name ∈ expand runs, name.2 < widths name.1) :
    (scan sample runs box).Contains t ↔ box.Contains t ∧
      ∀ name ∈ expand runs, MarkerInterface.bit t name = sample name := by
  induction runs generalizing box with
  | nil => simp [scan,expand]
  | cons run rest ih =>
    have append : expand (run::rest) = run.expand ++ expand rest := rfl
    have validRest (name : Name m) (listed : name ∈ expand rest) : name.2 < widths name.1 :=
      valid name (append ▸ List.mem_append_right _ listed)
    have room : run.range.lo+run.range.size ≤ widths run.lane ∨ run.range.size = 0 := by
      by_cases live : 0 < run.range.size
      · left
        have hi : run.range.lo < run.range.hi := by unfold Projection.Range.size at live; omega
        have last : (run.lane,run.range.hi-1) ∈ run.expand := (Run.expand_exact ..).mpr
          ⟨rfl,by unfold Projection.Range.Has; omega⟩
        have bounds := valid _ (append ▸ List.mem_append_left _ last)
        unfold Projection.Range.size
        dsimp at bounds
        omega
      · exact .inr (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt live))
    rw [show scan sample (run::rest) box =
      scan sample rest (scanRun sample run.lane run.range.size run.range.lo box) from rfl,
      ih _ validRest,scanRun_exact _ _ _ _ _ _ room,append]
    have oneRun : (∀ i, run.range.lo ≤ i → i < run.range.lo+run.range.size →
        MarkerInterface.bit t (run.lane,i) = sample (run.lane,i)) ↔
        ∀ name ∈ run.expand, MarkerInterface.bit t name = sample name := by
      constructor
      · intro hit name listed
        obtain ⟨lane,lo,hi⟩ := (Run.expand_exact ..).mp listed
        obtain ⟨a,j⟩ := name
        change run.lane = a at lane
        subst a
        refine hit j lo ?_
        unfold Projection.Range.size
        change j < run.range.hi at hi
        omega
      · intro hit i lo hi
        apply hit
        refine (Run.expand_exact ..).mpr ⟨rfl,lo,?_⟩
        unfold Projection.Range.size at hi
        change i < run.range.hi
        omega
    simp only [oneRun,List.mem_append,or_imp,forall_and,and_assoc]

/-- Replay already acquired readings without allocating the expanded key. -/
def Plan.replay {seams : List (Seam widths)} (plan : Plan seams) (sample : Name m → Bool) :
    Option (Thresholds widths) :=
  complete seams (scan sample plan.runs plan.box)

theorem Geometry.replay_some {seams : List (Seam widths)} (g : Geometry seams)
    (observations : List (Observation widths)) {plan : Plan seams} (found : g.compile observations = some plan)
    (sample : Name m → Bool) {t : Thresholds widths} (replayed : plan.replay sample = some t) :
    Legal seams t ∧ Matches observations t ∧ ∀ name ∈ expand plan.runs, MarkerInterface.bit t name = sample name := by
  obtain ⟨legal,fits⟩ := complete_fits seams _ replayed
  have bounded (name : Name m) (used : name ∈ expand plan.runs) : name.2 < widths name.1 :=
    ((g.compiled_classes observations found).2.1 name used).1
  obtain ⟨inside,readings⟩ := (scan_exact sample plan.runs plan.box t bounded).mp fits
  exact ⟨legal,(compile_box_exact found t legal).mp inside,readings⟩

theorem Geometry.replay_exact {seams : List (Seam widths)} (g : Geometry seams)
    (observations : List (Observation widths)) {plan : Plan seams} (found : g.compile observations = some plan)
    (sample : Name m → Bool) (t : Thresholds widths) (legal : Legal seams t) (seen : Matches observations t)
    (agrees : ∀ name ∈ expand plan.runs, sample name = MarkerInterface.bit t name) :
    plan.replay sample = some t := by
  have bounded (name : Name m) (used : name ∈ expand plan.runs) : name.2 < widths name.1 :=
    ((g.compiled_classes observations found).2.1 name used).1
  have inside := (compile_box_exact found t legal).mpr seen
  have fits : Fits seams (scan sample plan.runs plan.box) t :=
    ⟨legal,(scan_exact sample plan.runs plan.box t bounded).mpr ⟨inside,fun a used => (agrees a used).symm⟩⟩
  have replayed : plan.replay sample = some (extremes seams (scan sample plan.runs plan.box)).greatest :=
    complete_some seams _ fits
  obtain ⟨legalU,seenU,readU⟩ := g.replay_some observations found sample replayed
  have same := g.determines observations found legalU legal seenU seen (List.map_congr_left fun a used =>
    (readU a used).trans (agrees a used))
  rw [same] at replayed
  exact replayed

theorem Geometry.replay_isSome {seams : List (Seam widths)} (g : Geometry seams)
    (observations : List (Observation widths)) {plan : Plan seams} (found : g.compile observations = some plan)
    (sample : Name m → Bool) :
    (plan.replay sample).isSome = true ↔
      ∃ t, Legal seams t ∧ Matches observations t ∧
        ∀ name ∈ expand plan.runs, MarkerInterface.bit t name = sample name := by
  constructor
  · intro accepted
    obtain ⟨t,replayed⟩ := Option.isSome_iff_exists.mp accepted
    exact ⟨t,g.replay_some observations found sample replayed⟩
  · rintro ⟨t,legal,observed,agrees⟩
    rw [g.replay_exact observations found sample t legal observed (fun name used => (agrees name used).symm)]
    rfl

def evolvedRead (rule : Rule) (time : Nat) (t : Thresholds widths) (name : Name m) : Bool :=
  evolve rule time ((IndependentGliderQueries.grid widths t).decode 0)
    (Glider.marker time name.1.val name.2)

theorem evolvedRead_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat)
    (t : Thresholds widths) (name : Name m) (bounded : name.2 < widths name.1) :
    evolvedRead rule time t name = MarkerInterface.bit t name := by
  unfold evolvedRead
  rw [← IndependentGliderQueries.read_exact rule supported]
  exact IndependentGliderQueries.marker_read widths t time name.1 ⟨name.2,bounded⟩

theorem Geometry.replay_evolution {seams : List (Seam widths)} (g : Geometry seams)
    (first : List (Port widths)) {plan : Plan seams} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (time : Nat) (t : Thresholds widths) (legal : Legal seams t)
    (found : g.compile (first.map (fun p => (p,evolvedRead rule time t (portName p)))) = some plan) :
    plan.replay (evolvedRead rule time t) = some t := by
  refine g.replay_exact _ found _ t legal ?_ (fun name used => evolvedRead_exact rule supported time t name ?_)
  · intro item used
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
    exact (evolvedRead_exact rule supported time t _ p.2.isLt).symm
  · exact ((g.compiled_classes _ found).2.1 name used).1

/-- The earlier worst-case calculation bounds the compact key for each actual first answer. -/
theorem Geometry.count_le_width {seams : List (Seam widths)} (g : Geometry seams)
    (layout : Layout widths) (outer : List (Fin layout.size)) (t : Thresholds widths) (legal : Legal seams t)
    {plan : Plan seams}
    (found : g.compile (outer.map (fun i => (layout.port i,layout.values t i))) = some plan) :
    count plan.runs ≤ EndpointSignatures.width seams (outer.map layout.port) := by
  let root := EndpointSignatures.denseRoot seams layout
  let v := layout.values t
  have accepted : root.Accepts v := (EndpointSignatures.denseRoot_exact ..).mpr ⟨t,legal,rfl⟩
  have budget := (EndpointSignatures.width_exact seams layout outer _).mpr (Nat.le_refl _)
  obtain ⟨key,small,determines⟩ := budget v accepted
  apply Nat.le_trans (g.minimal _ found (key.map layout.port) ?_) (by simpa using small)
  intro a b legalA legalB matchesA matchesB agree
  have atOuter (u : Thresholds widths)
      (fits : Matches (outer.map (fun i => (layout.port i,layout.values t i))) u) :
      outer.map (layout.values u) = outer.map v := by
    apply List.map_congr_left
    intro i used
    exact fits _ (List.mem_map_of_mem used)
  have readSame : key.map (layout.values a) = key.map (layout.values b) := by
    simpa [List.map_map,Function.comp_def,Layout.values,IndependentChainConditionalBudget.read,portName,
      MarkerInterface.bit,Chain.bits] using agree
  exact layout.values_injective (determines _ _
    ((EndpointSignatures.denseRoot_exact ..).mpr ⟨a,legalA,rfl⟩)
    ((EndpointSignatures.denseRoot_exact ..).mpr ⟨b,legalB,rfl⟩)
    (atOuter a matchesA) (atOuter b matchesB) readSame)

/-- The precomputed worst width is precisely the least uniform bound on compiled fiber counts. -/
theorem Geometry.width_le_iff_counts {seams : List (Seam widths)} (g : Geometry seams)
    (layout : Layout widths) (outer : List (Fin layout.size)) (budget : Nat) :
    EndpointSignatures.width seams (outer.map layout.port) ≤ budget ↔
      ∀ t : Thresholds widths, Legal seams t → ∀ plan,
        g.compile (outer.map (fun i => (layout.port i,layout.values t i))) = some plan →
        count plan.runs ≤ budget := by
  constructor
  · intro budgetBound t legal plan compiled
    exact Nat.le_trans (g.count_le_width layout outer t legal compiled) budgetBound
  · intro all
    apply (EndpointSignatures.width_exact seams layout outer budget).mp
    intro v accepted
    obtain ⟨t,legal,rfl⟩ := (EndpointSignatures.denseRoot_exact ..).mp accepted
    let first := outer.map (fun i => (layout.port i,layout.values t i))
    have observed (u : Thresholds widths) (same : outer.map (layout.values u) = outer.map (layout.values t)) :
        Matches first u := by
      intro answer listed
      obtain ⟨i,used,rfl⟩ := List.mem_map.mp listed
      exact List.map_inj_left.mp same i used
    obtain ⟨plan,compiled⟩ := Option.isSome_iff_exists.mp
      ((g.compile_some first).mpr ⟨t,legal,observed t rfl⟩)
    let names := expand plan.runs
    have represented (a : {a // a ∈ names}) : ∃ i, layout.name i = a.val :=
      EndpointSignatures.layout_covers_name layout (((g.compiled_classes first compiled).2.1 a.val a.property).1)
    let index (a : {a // a ∈ names}) := Classical.choose (represented a)
    let key := names.attach.map index
    refine ⟨key,?_,?_⟩
    · simpa [key,names,length_expand] using all t legal plan compiled
    · intro vA vB acceptedA acceptedB firstA firstB second
      obtain ⟨a,legalA,rfl⟩ := (EndpointSignatures.denseRoot_exact ..).mp acceptedA
      obtain ⟨b,legalB,rfl⟩ := (EndpointSignatures.denseRoot_exact ..).mp acceptedB
      have agree : names.map (MarkerInterface.bit a) = names.map (MarkerInterface.bit b) := by
        apply List.map_congr_left
        intro name listed
        let entry : {a // a ∈ names} := ⟨name,listed⟩
        have hit := List.map_inj_left.mp second (index entry) (List.mem_map_of_mem (List.mem_attach ..))
        change MarkerInterface.bit a (layout.name (index entry)) =
          MarkerInterface.bit b (layout.name (index entry)) at hit
        rwa [Classical.choose_spec (represented entry)] at hit
      exact congrArg layout.values (g.determines _ compiled legalA legalB (observed a firstA) (observed b firstB) agree)

end CVLab.ThresholdSeamClosure.Fiber
