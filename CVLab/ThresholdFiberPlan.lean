import CVLab.ThresholdFiberExtrema
import CVLab.ThresholdEndpointProbeWeights

namespace CVLab.ThresholdSeamClosure.Fiber

open EndpointSignatures
open Projection (Range)
open MarkerInterface (Name)
open IndependentChainConditionalBudget (Layout Port)
open IndependentGliderQueries (Thresholds)
open HighLifeRowBlocks.Clause

variable {m : Nat} {widths : Fin m → Nat}

structure Run (m : Nat) where
  lane : Fin m
  range : Range
  deriving Repr, BEq

def Run.singleton (name : Name m) : Run m := ⟨name.1,⟨name.2,name.2+1⟩⟩

def Run.interior (lane : Fin m) (range : Range) : Run m := ⟨lane,⟨range.lo,range.hi-1⟩⟩

def Run.expand (run : Run m) : List (Name m) :=
  (List.range run.range.size).map (fun i => (run.lane,run.range.lo+i))

def expand (runs : List (Run m)) : List (Name m) := runs.flatMap Run.expand

theorem Run.expand_exact (run : Run m) (a : Name m) :
    a ∈ run.expand ↔ run.lane = a.1 ∧ run.range.Has a.2 := by
  constructor
  · intro contains
    obtain ⟨i,within,rfl⟩ := List.mem_map.mp contains
    have short := List.mem_range.mp within
    exact ⟨rfl,by unfold Range.size at short; unfold Range.Has; omega⟩
  · rintro ⟨lane,⟨lo,hi⟩⟩
    have rank : a.2-run.range.lo < run.range.size := by unfold Range.size; omega
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr rank,Prod.ext lane (by dsimp; omega)⟩

theorem Run.expand_nodup (run : Run m) : run.expand.Nodup := by
  apply List.pairwise_map.mpr
  exact List.nodup_range.imp (fun diff eq => diff (by have := congrArg Prod.snd eq; dsimp at this; omega))

def count (runs : List (Run m)) : Nat := (runs.map (fun run => run.range.size)).sum

theorem length_expand (runs : List (Run m)) : (expand runs).length = count runs := by
  simp [expand,count,List.length_flatMap,Run.expand]

/-- Read an ordinal in a plan by skipping whole runs. -/
def at? : List (Run m) → Nat → Option (Name m)
  | [], _ => none
  | run::rest, i =>
    if i < run.range.size then some (run.lane,run.range.lo+i) else at? rest (i-run.range.size)

theorem at?_exact (runs : List (Run m)) (i : Nat) : at? runs i = (expand runs)[i]? := by
  induction runs generalizing i with
  | nil => rfl
  | cons run rest ih =>
    have size : run.expand.length = run.range.size := by simp [Run.expand]
    change at? (run::rest) i = (run.expand ++ expand rest)[i]?
    rw [List.getElem?_append,size]
    unfold at?
    by_cases inside : i < run.range.size
    · have read : run.expand[i]? = some (run.lane,run.range.lo+i) := by
        simp [Run.expand,List.getElem?_map,List.getElem?_range,inside]
      simp [inside,read]
    · simpa [inside] using ih (i-run.range.size)

theorem at?_some (runs : List (Run m)) (i : Nat) :
    (at? runs i).isSome = true ↔ i < count runs := by
  rw [at?_exact,← length_expand]
  simp [getElem?_def]

/-- The geometry is shared across different legal readings of the same seams. -/
structure Geometry (seams : List (Seam widths)) where
  runs : List (Run m)
  exactNames : expand runs = classPool seams []

def geometry (seams : List (Seam widths)) : Geometry seams :=
  let endpoints := (cachedEndpointClasses seams []).map Run.singleton
  let interiors := (List.finRange m).flatMap fun lane => (supported seams [] lane).map (Run.interior lane)
  ⟨endpoints ++ interiors,by
    have one (a : Name m) : (Run.singleton a).expand = [a] := by
      obtain ⟨lane,x⟩ := a
      have size : (x+1)-x = 1 := by omega
      simp [Run.singleton,Run.expand,Range.size,size,List.range_succ]
    have inner (lane : Fin m) (r : Range) : (Run.interior lane r).expand = internalNames lane r := by
      have size : r.hi-1-r.lo = r.hi-r.lo-1 := by omega
      simp [Run.interior,Run.expand,Range.size,size,internalNames]
    simp [endpoints,interiors,expand,classPool,internalPool,List.flatMap_map,List.flatMap_assoc,
      Function.comp_def,one,inner,cachedEndpointClasses_exact]⟩

theorem geometry_length (seams : List (Seam widths)) :
    (geometry seams).runs.length ≤ 2*seams.length + m*(2*seams.length+1) := by
  simp only [geometry,List.length_append,List.length_map,List.length_flatMap,cachedEndpointClasses_exact]
  have perLane (i : Fin m) : (supported seams [] i).length ≤ 2*seams.length+1 := by
    have bound := Projection.compile_length (augmented seams []) (fun _ => 0) widths i
    simpa [supported,augmented] using bound
  have rows (lanes : List (Fin m)) :
      (lanes.map (fun lane => (supported seams [] lane).length)).sum ≤
        lanes.length*(2*seams.length+1) := by
    induction lanes with
    | nil => simp
    | cons i rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.length_map,Nat.add_mul,Nat.one_mul]
      exact Nat.le_trans (Nat.add_le_add (perLane i) ih) (Nat.le_of_eq (Nat.add_comm ..))
  have bound : (endpointClasses seams []).length ≤ 2*seams.length := by
    have ends : (endpoints seams []).length ≤ 2*seams.length := by simpa using endpoints_length seams []
    unfold endpointClasses
    exact Nat.le_trans (List.length_filter_le ..) ends
  exact Nat.add_le_add bound
    (by simpa only [List.length_finRange] using rows (List.finRange m))

def free (ends : Extrema widths) (name : Name m) : Bool :=
  decide ((ends.least name.1).val ≤ name.2 ∧ name.2 < (ends.greatest name.1).val)

def Run.clip (ends : Extrema widths) (run : Run m) : Run m :=
  ⟨run.lane,⟨max run.range.lo (ends.least run.lane).val,min run.range.hi (ends.greatest run.lane).val⟩⟩

private theorem clip_member (ends : Extrema widths) (run : Run m) (name : Name m) :
    name ∈ (run.clip ends).expand ↔ name ∈ run.expand ∧ free ends name = true := by
  rw [Run.expand_exact,Run.expand_exact]
  simp only [Run.clip,Range.Has,Nat.max_le,Nat.lt_min,free,decide_eq_true_eq]
  by_cases same : run.lane = name.1
  · rw [same]
    simp [and_assoc,and_left_comm]
  · simp [same]

private theorem clip_expand (ends : Extrema widths) (run : Run m) :
    (run.clip ends).expand = run.expand.filter (free ends) := by
  have ordered (r : Run m) : r.expand.Pairwise (fun a b : Name m => a.2 < b.2) := by
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp (by intro a b earlier; dsimp; omega)
  have arbitrary {xs ys : List (Name m)} (left : xs.Pairwise (fun a b => a.2 < b.2))
      (right : ys.Pairwise (fun a b => a.2 < b.2))
      (same : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y rest => exact False.elim (List.not_mem_nil ((same y).mpr List.mem_cons_self))
    | cons x tail ih =>
      cases ys with
      | nil => exact False.elim (List.not_mem_nil ((same x).mp List.mem_cons_self))
      | cons y rest =>
        obtain ⟨loX,ordX⟩ := List.pairwise_cons.mp left
        obtain ⟨loY,ordY⟩ := List.pairwise_cons.mp right
        have head : x = y := by
          by_cases eq : x = y
          · exact eq
          · have inXs := (List.mem_cons.mp ((same y).mpr List.mem_cons_self)).resolve_left (Ne.symm eq)
            have inYs := (List.mem_cons.mp ((same x).mp List.mem_cons_self)).resolve_left eq
            exact False.elim (Nat.lt_asymm (loX y inXs) (loY x inYs))
        subst y
        congr 1
        apply ih ordX ordY
        intro a
        constructor
        · intro used
          exact (List.mem_cons.mp ((same a).mp (List.mem_cons_of_mem _ used))).resolve_left
            (fun equal => Nat.lt_irrefl _ (equal ▸ loX a used))
        · intro used
          exact (List.mem_cons.mp ((same a).mpr (List.mem_cons_of_mem _ used))).resolve_left
            (fun equal => Nat.lt_irrefl _ (equal ▸ loY a used))
  exact arbitrary (ordered _) ((ordered _).filter _) (fun a => (clip_member ends run a).trans List.mem_filter.symm)

def restrict (ends : Extrema widths) (runs : List (Run m)) : List (Run m) :=
  (runs.map (Run.clip ends)).filter (fun run => 0 < run.range.size)

theorem restrict_expand (ends : Extrema widths) (runs : List (Run m)) :
    expand (restrict ends runs) = (expand runs).filter (free ends) := by
  induction runs with
  | nil => rfl
  | cons run rest ih =>
    unfold restrict expand at ih ⊢
    by_cases live : 0 < (run.clip ends).range.size
    · simp [live,List.filter_append,clip_expand,ih]
    · have zero : (run.clip ends).range.size = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt live)
      have empty : (run.clip ends).expand = [] := by simp [Run.expand,zero]
      have localNone := (clip_expand ends run).symm.trans empty
      simp [live,List.filter_append,localNone,ih]

/-- Plans retain the seam interface under which their addresses were chosen. -/
structure Plan (seams : List (Seam widths)) where
  ends : Extrema widths
  runs : List (Run m)

def Geometry.compile {seams : List (Seam widths)} (g : Geometry seams) (observations : List (Observation widths)) :
    Option (Plan seams) :=
  (prepare seams observations).map fun ends => ⟨ends,restrict ends g.runs⟩

theorem Geometry.compile_some {seams : List (Seam widths)} (g : Geometry seams) (observations : List (Observation widths)) :
    (g.compile observations).isSome = true ↔ ∃ t, Legal seams t ∧ Matches observations t := by
  simpa [Geometry.compile] using prepare_some seams observations

theorem Geometry.compile_exact {seams : List (Seam widths)} (g : Geometry seams) (observations : List (Observation widths))
    {plan : Plan seams} (found : g.compile observations = some plan) :
    prepare seams observations = some plan.ends ∧
      expand plan.runs = (classPool seams []).filter (free plan.ends) ∧ plan.runs.length ≤ g.runs.length := by
  unfold Geometry.compile at found
  cases prep : prepare seams observations with
  | none => simp [prep] at found
  | some ends =>
    have same : (⟨ends,restrict ends g.runs⟩ : Plan seams) = plan := by simpa [prep] using found
    subst plan
    exact ⟨rfl,(restrict_expand ends _).trans (congrArg (fun names => names.filter (free ends)) g.exactNames),
      by simpa [restrict] using List.length_filter_le (l := g.runs.map (Run.clip ends)) (p := fun r => 0 < r.range.size)⟩

/-- Equivalent legal fibers produce identical extrema and compressed read plans. -/
theorem Geometry.compile_congr {seams : List (Seam widths)} (g : Geometry seams)
    (a b : List (Observation widths)) (same : ∀ t, Legal seams t → (Matches a t ↔ Matches b t)) :
    g.compile a = g.compile b := by
  unfold Geometry.compile
  suffices prepare seams a = prepare seams b by rw [this]
  cases p : prepare seams a with
  | none =>
    cases q : prepare seams b with
    | none => rfl
    | some right =>
      have fit := (prepare_exact seams b q).1
      have someA := (prepare_some seams a).mpr ⟨_,fit.1,(same _ fit.1).mpr fit.2⟩
      simp [p] at someA
  | some left =>
    have fit := (prepare_exact seams a p).1
    obtain ⟨right,q⟩ := Option.isSome_iff_exists.mp
      ((prepare_some seams b).mpr ⟨_,fit.1,(same _ fit.1).mp fit.2⟩)
    obtain ⟨leftLo,leftHi,leftAll⟩ := prepare_exact seams a p
    obtain ⟨rightLo,rightHi,rightAll⟩ := prepare_exact seams b q
    have lo : left.least = right.least := by
      funext i
      apply Fin.ext
      exact Nat.le_antisymm (leftAll _ rightLo.1 ((same _ rightLo.1).mpr rightLo.2) i).1
        (rightAll _ leftLo.1 ((same _ leftLo.1).mp leftLo.2) i).1
    have hi : left.greatest = right.greatest := by
      funext i
      apply Fin.ext
      exact Nat.le_antisymm (rightAll _ leftHi.1 ((same _ leftHi.1).mp leftHi.2) i).2
        (leftAll _ rightHi.1 ((same _ rightHi.1).mpr rightHi.2) i).2
    rw [q]
    cases left
    cases right
    simp_all

theorem free_exact (seams : List (Seam widths)) (observations : List (Observation widths))
    {ends : Extrema widths} (found : prepare seams observations = some ends) (name : Name m) :
    free ends name = true ↔
      (∃ t, Legal seams t ∧ Matches observations t ∧ MarkerInterface.bit t name = true) ∧
      (∃ t, Legal seams t ∧ Matches observations t ∧ MarkerInterface.bit t name = false) := by
  obtain ⟨low,high,between⟩ := prepare_exact seams observations found
  simp only [free,decide_eq_true_eq]
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨⟨_,low.1,low.2,decide_eq_true lo⟩,⟨_,high.1,high.2,decide_eq_false (Nat.not_le_of_lt hi)⟩⟩
  · rintro ⟨⟨a,legalA,seenA,on⟩,⟨b,legalB,seenB,off⟩⟩
    exact ⟨Nat.le_trans (between a legalA seenA name.1).1 (of_decide_eq_true on),
      Nat.lt_of_lt_of_le (Nat.lt_of_not_ge (of_decide_eq_false off)) (between b legalB seenB name.1).2⟩

private theorem twins_free {seams : List (Seam widths)} {observations : List (Observation widths)}
    {ends : Extrema widths} (found : prepare seams observations = some ends) {a b : Name m} (same : Twins seams a b) :
    free ends a = true ↔ free ends b = true := by
  rw [free_exact seams observations found,free_exact seams observations found]
  have transfer (value : Bool) :
      (∃ t, Legal seams t ∧ Matches observations t ∧ MarkerInterface.bit t a = value) ↔
      ∃ t, Legal seams t ∧ Matches observations t ∧ MarkerInterface.bit t b = value := by
    constructor
    · rintro ⟨t,legal,observed,bit⟩
      exact ⟨t,legal,observed,((twins_exact ..).mp same t legal).symm.trans bit⟩
    · rintro ⟨t,legal,observed,bit⟩
      exact ⟨t,legal,observed,((twins_exact ..).mp same t legal).trans bit⟩
  rw [transfer true,transfer false]

/-- The plan contains exactly one representative of each variable class. -/
theorem Geometry.compiled_classes {seams : List (Seam widths)} (g : Geometry seams)
    (observations : List (Observation widths)) {plan : Plan seams} (found : g.compile observations = some plan) :
    (expand plan.runs).Nodup ∧
    (∀ a ∈ expand plan.runs, a.2 < widths a.1 ∧ free plan.ends a = true) ∧
    (∀ a : Name m, a.2 < widths a.1 → free plan.ends a = true → ∃ b ∈ expand plan.runs, Twins seams a b) ∧
    ∀ a ∈ expand plan.runs, ∀ b ∈ expand plan.runs, Twins seams a b → a = b := by
  obtain ⟨prepared,names,_⟩ := g.compile_exact observations found
  rw [names]
  refine ⟨(classPool_distinct seams []).filter _,?_,?_,?_⟩
  · intro a has
    obtain ⟨member,variableBit⟩ := List.mem_filter.mp has
    exact ⟨(classPool_info seams [] member).1,variableBit⟩
  · intro a bounded variableBit
    obtain ⟨b,member,same⟩ := classPool_cover seams [] a bounded rfl
    exact ⟨b,List.mem_filter.mpr ⟨member,(twins_free prepared same).mp variableBit⟩,same⟩
  · intro a inA b inB twin
    exact classPool_unique seams [] (List.mem_filter.mp inA).1 (List.mem_filter.mp inB).1 twin

theorem Geometry.address_bounded {seams : List (Seam widths)} (g : Geometry seams)
    (observations : List (Observation widths)) {plan : Plan seams} (found : g.compile observations = some plan)
    (ordinal : Nat) {name : Name m} (address : at? plan.runs ordinal = some name) : name.2 < widths name.1 := by
  have listed : name ∈ expand plan.runs := List.mem_iff_getElem?.mpr ⟨ordinal,(at?_exact ..).symm.trans address⟩
  exact ((g.compiled_classes observations found).2.1 name listed).1

/-- A legal closed plan distinguishes all legal completions of its first answer. -/
theorem Geometry.determines {seams : List (Seam widths)} (g : Geometry seams)
    (observations : List (Observation widths)) {plan : Plan seams} (found : g.compile observations = some plan)
    {a b : Thresholds widths} (legalA : Legal seams a) (legalB : Legal seams b)
    (seenA : Matches observations a) (seenB : Matches observations b)
    (agree : (expand plan.runs).map (MarkerInterface.bit a) = (expand plan.runs).map (MarkerInterface.bit b)) :
    a = b := by
  have prepared := (g.compile_exact observations found).1
  have between := (prepare_exact seams observations prepared).2.2
  have all (name : Name m) (bounded : name.2 < widths name.1) :
      MarkerInterface.bit a name = MarkerInterface.bit b name := by
    by_cases variableBit : free plan.ends name = true
    · obtain ⟨rep,used,twin⟩ := (g.compiled_classes observations found).2.2.1 name bounded variableBit
      have same := List.map_inj_left.mp agree rep used
      have atA := (twins_exact ..).mp twin a legalA
      have atB := (twins_exact ..).mp twin b legalB
      exact atA.trans (same.trans atB.symm)
    · have aroundA := between a legalA seenA name.1
      have aroundB := between b legalB seenB name.1
      simp only [free,decide_eq_true_eq] at variableBit
      unfold MarkerInterface.bit
      by_cases below : name.2 < (plan.ends.least name.1).val
      · have lowA : ¬ (a name.1).val ≤ name.2 := by omega
        have lowB : ¬ (b name.1).val ≤ name.2 := by omega
        simp [lowA,lowB]
      · have highA : (a name.1).val ≤ name.2 := by omega
        have highB : (b name.1).val ≤ name.2 := by omega
        simp [highA,highB]
  let layout := Layout.build widths
  apply layout.values_injective
  funext i
  exact all (layout.name i) (layout.port i).2.isLt

private noncomputable def indexOf (layout : Layout widths) (p : Port widths) : Fin layout.size :=
  Classical.choose (layout.covers p)

@[simp] private theorem port_index (layout : Layout widths) (p : Port widths) :
    layout.port (indexOf layout p) = p := Classical.choose_spec (layout.covers p)

/-- Every fixed second key for the same first answer needs at least the plan's count. -/
theorem Geometry.minimal {seams : List (Seam widths)} (g : Geometry seams)
    (observations : List (Observation widths)) {plan : Plan seams} (found : g.compile observations = some plan)
    (key : List (Port widths))
    (determines : ∀ a b, Legal seams a → Legal seams b → Matches observations a → Matches observations b →
      key.map (fun p => MarkerInterface.bit a (portName p)) =
        key.map (fun p => MarkerInterface.bit b (portName p)) → a = b) :
    count plan.runs ≤ key.length := by
  classical
  let layout := Layout.build widths
  let root := denseRoot seams layout
  let outer := observations.map (fun entry => indexOf layout entry.1)
  let seed := layout.values plan.ends.least
  let fiber := root.fiberSummary outer seed
  let other := key.map (indexOf layout)
  have prepared := (g.compile_exact observations found).1
  have low := (prepare_exact seams observations prepared).1
  have accepted : root.Accepts seed := (denseRoot_exact ..).mpr ⟨_,low.1,rfl⟩
  have closed : root.Closed := denseRoot_closed ..
  have observed (t : Thresholds widths) : outer.map (layout.values t) = outer.map seed ↔ Matches observations t := by
    rw [List.map_inj_left]
    constructor
    · intro same entry used
      have read := same (indexOf layout entry.1) (List.mem_map_of_mem used)
      have here : layout.values t (indexOf layout entry.1) = MarkerInterface.bit t (portName entry.1) := by
        change MarkerInterface.bit t (portName (layout.port (indexOf layout entry.1))) = _
        rw [port_index]
      have earlier : seed (indexOf layout entry.1) = entry.2 := by
        change MarkerInterface.bit plan.ends.least (portName (layout.port (indexOf layout entry.1))) = _
        rw [port_index]
        exact low.2 entry used
      exact here.symm.trans (read.trans earlier)
    · intro seen i used
      obtain ⟨entry,listed,rfl⟩ := List.mem_map.mp used
      change MarkerInterface.bit t (portName (layout.port (indexOf layout entry.1))) =
        MarkerInterface.bit plan.ends.least (portName (layout.port (indexOf layout entry.1)))
      rw [port_index,seen entry listed,low.2 entry listed]
  have enough : root.FiberDeterminesPorts outer seed other := by
    intro a b legalA legalB seenA seenB agree
    obtain ⟨t,validT,rfl⟩ := (denseRoot_exact ..).mp legalA
    obtain ⟨u,validU,rfl⟩ := (denseRoot_exact ..).mp legalB
    have readSame : key.map (fun p => MarkerInterface.bit t (portName p)) =
        key.map (fun p => MarkerInterface.bit u (portName p)) := by
      apply List.map_congr_left
      intro p used
      have read := List.map_inj_left.mp agree (indexOf layout p) (List.mem_map_of_mem used)
      change MarkerInterface.bit t (portName (layout.port (indexOf layout p))) =
        MarkerInterface.bit u (portName (layout.port (indexOf layout p))) at read
      rwa [port_index] at read
    have equal := determines _ _ validT validU ((observed t).mp seenA) ((observed u).mp seenB) readSame
    subst u
    rfl
  have fiberClosed : fiber.Closed := root.fiberSummary_closed closed outer seed accepted
  have seedIn : fiber.Accepts seed := (root.fiberSummary_exact closed outer seed accepted seed).mpr ⟨accepted,rfl⟩
  have keyIn : fiber.DeterminesPorts other := (root.fiberDeterminesPorts_exact closed accepted outer other).mp enough
  have meets : ∀ i, fiber.Free i → ∃ j ∈ other, fiber.Twin i j :=
    (fiber.determinesPorts_exact fiberClosed seedIn other).mp keyIn
  have variableAt (i : Fin layout.size) (variableName : free plan.ends (layout.name i) = true) : fiber.Free i := by
    obtain ⟨⟨t,validT,seenT,on⟩,⟨u,validU,seenU,off⟩⟩ := (free_exact seams observations prepared _).mp variableName
    have ok (a : Thresholds widths) (valid : Legal seams a) (seen : Matches observations a) :
        fiber.Accepts (layout.values a) := (root.fiberSummary_exact closed outer seed accepted _).mpr
          ⟨(denseRoot_exact ..).mpr ⟨a,valid,rfl⟩,(observed a).mpr seen⟩
    exact ⟨Bool.eq_false_iff.mpr (fun pin => Bool.noConfusion (off.symm.trans ((ok u validU seenU).2.1 i pin))),
      Bool.eq_false_iff.mpr (fun pin => Bool.noConfusion (on.symm.trans ((ok t validT seenT).2.2.1 i pin)))⟩
  have planClasses := g.compiled_classes observations found
  let names := expand plan.runs
  let pick (a : {n // n ∈ names}) : Fin layout.size :=
    Classical.choose (layout_covers_name layout (planClasses.2.1 a.val a.property).1)
  have chosen (a : {n // n ∈ names}) : layout.name (pick a) = a.val :=
    Classical.choose_spec (layout_covers_name layout (planClasses.2.1 a.val a.property).1)
  let canonical := names.attach.map fun a => fiber.representative (pick a)
  have unique : canonical.Nodup := by
    have attached : names.attach.Nodup := by
      have mapped : (names.attach.map Subtype.val).Nodup :=
        (List.attach_map_subtype_val names).symm ▸ planClasses.1
      exact (List.pairwise_map.mp mapped).imp (fun neq eq => neq (congrArg Subtype.val eq))
    apply List.pairwise_map.mpr
    apply attached.imp
    intro a b apart same
    have fiberTwin := (fiber.representative_eq fiberClosed _ _).mp same
    have original : root.Twin (pick a) (pick b) := fiberTwin
    have named := (denseRoot_twin ..).mp original
    rw [chosen a,chosen b] at named
    exact apart (Subtype.ext (planClasses.2.2.2 a.val a.property b.val b.property named))
  have subset (i : Fin layout.size) (used : i ∈ canonical) : i ∈ other.map fiber.representative := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp used
    have live : free plan.ends (layout.name (pick a)) = true := by
      rw [chosen a]
      exact (planClasses.2.1 a.val a.property).2
    obtain ⟨j,inKey,twin⟩ := meets _ (variableAt _ live)
    exact List.mem_map.mpr ⟨j,inKey,((fiber.representative_eq fiberClosed _ _).mpr twin).symm⟩
  have bound := nodup_length_of_subset canonical (other.map fiber.representative) unique subset
  simpa only [canonical,names,other,List.length_map,List.length_attach,length_expand] using bound

end CVLab.ThresholdSeamClosure.Fiber
