import CVLab.HighLifeChainConditionalBudget
import CVLab.ThresholdMarkerInterface

namespace CVLab.IndependentChainConditionalBudget

open HighLifeRowBlocks.Clause
open IndependentGliderQueries (Thresholds)

variable {m : Nat} {widths : Fin m → Nat}

abbrev Port (widths : Fin m → Nat) := (i : Fin m) × Fin (widths i)

def read (thresholds : Thresholds widths) (port : Port widths) : Bool :=
  Chain.bits (thresholds port.1) port.2

private def onLane (i : Fin m) (port : Port widths) : Option (Fin (widths i)) :=
  if same : port.1 = i then some (same ▸ port.2) else none

/-- Project an interleaved key onto one lane, preserving multiplicity and order. -/
def laneSlots (ports : List (Port widths)) (i : Fin m) : List (Fin (widths i)) :=
  ports.filterMap (onLane i)

private theorem onLane_some (i : Fin m) (port : Port widths) (slot : Fin (widths i)) :
    onLane i port = some slot ↔ port = ⟨i,slot⟩ := by
  obtain ⟨j,val⟩ := port
  by_cases same : j = i
  · subst j
    simp [onLane]
  · simp [onLane, same]

theorem mem_laneSlots (ports : List (Port widths)) (i : Fin m) (slot : Fin (widths i)) :
    slot ∈ laneSlots ports i ↔ (⟨i,slot⟩ : Port widths) ∈ ports := by
  simp [laneSlots,List.mem_filterMap,onLane_some]

def total (f : Fin m → Nat) : Nat := ((List.finRange m).map f).sum

private theorem sum_mono (xs : List α) (f g : α → Nat) (le : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (le a (by simp)) (ih fun x listed => le x (List.mem_cons_of_mem _ listed))

theorem total_mono (f g : Fin m → Nat) (le : ∀ i, f i ≤ g i) : total f ≤ total g :=
  sum_mono _ f g (fun i _ => le i)

private theorem sum_map_add (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem sum_single (xs : List (Fin m)) (j : Fin m) (nodup : xs.Nodup) :
    (xs.map (fun i => if j = i then 1 else 0)).sum = (if j ∈ xs then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nodup
    by_cases same : j = a
    · subst a
      simp [ih tail, fresh]
    · simp [ih tail, same]

theorem laneSlots_total (ports : List (Port widths)) :
    total (fun i => (laneSlots ports i).length) = ports.length := by
  induction ports with
  | nil =>
    simp [total,laneSlots]
    induction List.finRange m <;> simp_all
  | cons head tail ih =>
    have length (i : Fin m) : (laneSlots (head :: tail) i).length =
        (if head.1 = i then 1 else 0) + (laneSlots tail i).length := by
      by_cases same : head.1 = i <;> simp [laneSlots,onLane,same,Nat.add_comm]
    simp only [total] at ih ⊢
    simp only [length,sum_map_add,sum_single _ _ (finRange_distinct m),mem_finRange,if_true,ih,List.length_cons,Nat.add_comm]

def joinSlots (slots : (i : Fin m) → List (Fin (widths i))) : List (Port widths) :=
  (List.finRange m).flatMap fun i => (slots i).map (fun j => ⟨i,j⟩)

theorem joinSlots_length (slots : (i : Fin m) → List (Fin (widths i))) :
    (joinSlots slots).length = total (fun i => (slots i).length) := by
  simp [joinSlots,total,List.length_flatMap]

private theorem mem_joinSlots (slots : (i : Fin m) → List (Fin (widths i))) (i : Fin m) (j : Fin (widths i)) :
    (⟨i,j⟩ : Port widths) ∈ joinSlots slots ↔ j ∈ slots i := by
  simp only [joinSlots,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨a,_,b,used,eq⟩
    have same := congrArg Sigma.fst eq
    change a = i at same
    subst a
    have sameSlot : b = j := eq_of_heq (Sigma.ext_iff.mp eq).2
    exact sameSlot ▸ used
  · intro used
    exact ⟨i,mem_finRange i,j,used,rfl⟩

private theorem joinSlots_distinct (slots : (i : Fin m) → List (Fin (widths i)))
    (distinct : ∀ i, (slots i).Nodup) : (joinSlots slots).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_, (finRange_distinct m).imp ?_⟩
  · intro i _
    apply List.pairwise_map.mpr
    exact (distinct i).imp fun neq eq => neq (by simpa using eq)
  · intro a b different _ memA _ memB same
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp memA
    obtain ⟨k,_,eq⟩ := List.mem_map.mp memB
    exact different (congrArg Sigma.fst (same.trans eq.symm))

theorem laneSlots_join (slots : (i : Fin m) → List (Fin (widths i))) (j : Fin m) :
    laneSlots (joinSlots slots) j = slots j := by
  rw [laneSlots,joinSlots,List.filterMap_flatMap]
  have slice (i : Fin m) :
      List.filterMap (onLane j) (List.map (fun k => (⟨i,k⟩ : Port widths)) (slots i)) =
        if same : i = j then same ▸ slots i else [] := by
    rw [List.filterMap_map]
    by_cases same : i = j
    · subst i
      simp [Function.comp_def,onLane]
    · simp [Function.comp_def,onLane,same]
  simp only [slice]
  have select (lanes : List (Fin m)) (distinct : lanes.Nodup) :
      (lanes.flatMap fun i => if same : i = j then same ▸ slots i else []) =
        if j ∈ lanes then slots j else [] := by
    induction lanes with
    | nil => simp
    | cons i tail ih =>
      obtain ⟨unused,good⟩ := List.nodup_cons.mp distinct
      by_cases same : i = j
      · subst i
        simp [ih good, unused]
      · simp [ih good, same, Ne.symm same]
  rw [select _ (finRange_distinct m), if_pos (mem_finRange j)]

def span (outer : List (Port widths)) (t : Thresholds widths) (i : Fin m) : Nat × Nat :=
  Chain.markerBounds (laneSlots outer i) (t i)

def innerKey (outer : List (Port widths)) (t : Thresholds widths) : List (Port widths) :=
  joinSlots fun i => Chain.intervalKey (span outer t i).1 (span outer t i).2 (Chain.markerBounds_upper ..)

def widthSum (outer : List (Port widths)) (t : Thresholds widths) : Nat :=
  total fun i => (span outer t i).2 - (span outer t i).1

theorem innerKey_length (outer : List (Port widths)) (t : Thresholds widths) :
    (innerKey outer t).length = widthSum outer t := by
  simp [innerKey, widthSum,joinSlots_length,Chain.intervalKey]

theorem fiber_exact (outer : List (Port widths)) (t a : Thresholds widths) :
    outer.map (read a) = outer.map (read t) ↔ ∀ i, (span outer t i).1 ≤ (a i).val ∧ (a i).val ≤ (span outer t i).2 := by
  simp only [span,Chain.markerBounds_exact,List.map_inj_left,mem_laneSlots]
  exact ⟨fun same i k listed => same ⟨i,k⟩ listed, fun same ⟨i,k⟩ listed => same i k listed⟩

/-- One second batch must work for every threshold vector in the first answer's fiber. -/
def Determines (outer : List (Port widths)) (t : Thresholds widths) (key : List (Port widths)) : Prop :=
  ∀ a c : Thresholds widths, outer.map (read a) = outer.map (read t) →
    outer.map (read c) = outer.map (read t) → key.map (read a) = key.map (read c) → a = c

theorem determines_exact (outer : List (Port widths)) (t : Thresholds widths) (key : List (Port widths)) :
    Determines outer t key ↔ ∀ port ∈ innerKey outer t, port ∈ key := by
  constructor
  · intro determines ⟨i,j⟩ used
    rw [innerKey,mem_joinSlots,Chain.mem_intervalKey] at used
    apply (mem_laneSlots key i j).mp
    apply (Chain.interval_markers (span outer t i).1 (span outer t i).2 (laneSlots key i)).mp _ j used.1 used.2
    intro a c lowA highA lowC highC agree
    let fix (val : Fin (widths i+1)) (lane : Fin m) : Fin (widths lane+1) :=
      if here : i = lane then here ▸ val else t lane
    have here (val : Fin (widths i+1)) : fix val i = val := by simp [fix]
    have admissible (val : Fin (widths i+1)) (lo : (span outer t i).1 ≤ val.val) (hi : val.val ≤ (span outer t i).2) :
        outer.map (read (fix val)) = outer.map (read t) := by
      apply (fiber_exact outer t _).mpr
      intro lane
      by_cases same : i = lane
      · subst lane
        simpa [here] using And.intro lo hi
      · simpa [fix,same] using (fiber_exact outer t t).mp rfl lane
    have exactBoth := determines (fix a) (fix c) (admissible a lowA highA) (admissible c lowC highC) (by
      apply List.map_inj_left.mpr
      intro ⟨lane,slot⟩ member
      by_cases same : i = lane
      · subst lane
        simpa [read,here] using agree slot ((mem_laneSlots key i slot).mpr member)
      · simp [read,fix,same])
    simpa [here] using congrFun exactBoth i
  · intro required a c legalA legalC agree
    funext i
    have aRange := (fiber_exact outer t a).mp legalA i
    have cRange := (fiber_exact outer t c).mp legalC i
    apply (Chain.interval_markers (span outer t i).1 (span outer t i).2 (laneSlots key i)).mpr _ (a i) (c i)
      aRange.1 aRange.2 cRange.1 cRange.2
    · intro slot member
      exact List.map_inj_left.mp agree ⟨i,slot⟩ ((mem_laneSlots key i slot).mp member)
    · intro slot lo hi
      apply (mem_laneSlots key i slot).mpr
      apply required
      rw [innerKey,mem_joinSlots,Chain.mem_intervalKey]
      exact ⟨lo,hi⟩

theorem innerKey_optimal (outer : List (Port widths)) (t : Thresholds widths) :
    Determines outer t (innerKey outer t) ∧ ∀ other, Determines outer t other → widthSum outer t ≤ other.length := by
  refine ⟨(determines_exact outer t _).mpr (fun _ x => x), fun other fits => ?_⟩
  rw [← innerKey_length]
  classical
  exact nodup_length_of_subset _ _ (joinSlots_distinct _ fun i => Chain.intervalKey_distinct ..)
    ((determines_exact outer t other).mp fits)

private theorem lane_worst {n : Nat} (outer : List (Fin n)) :
    ∃ t : Fin (n+1), ∀ a : Fin (n+1),
      (Chain.markerBounds outer a).2-(Chain.markerBounds outer a).1 ≤
        (Chain.markerBounds outer t).2-(Chain.markerBounds outer t).1 := by
  let score := fun t : Fin (n+1) => (Chain.markerBounds outer t).2-(Chain.markerBounds outer t).1
  let scores := (List.finRange (n+1)).map score
  cases peak : scores.max? with
  | none =>
    have empty := List.max?_eq_none_iff.mp peak
    have length := congrArg List.length empty
    simp [scores] at length
  | some max =>
    obtain ⟨present, largest⟩ := List.max?_eq_some_iff'.mp peak
    obtain ⟨t,_,atMax⟩ := List.mem_map.mp present
    rw [← atMax] at largest
    exact ⟨t,fun a => largest _ (List.mem_map_of_mem (mem_finRange a))⟩

/-- For independent lanes all individual worst fibers can occur in a single request. -/
theorem simultaneous_worst (outer : List (Port widths)) :
    ∃ t : Thresholds widths, ∀ i (x : Fin (widths i+1)),
      (Chain.markerBounds (laneSlots outer i) x).2-(Chain.markerBounds (laneSlots outer i) x).1 ≤
        (span outer t i).2-(span outer t i).1 := by
  classical
  exact ⟨fun i => Classical.choose (lane_worst (laneSlots outer i)),
    fun i => Classical.choose_spec (lane_worst (laneSlots outer i))⟩

def laneBudget (n first : Nat) : Nat := n/(first+1)

theorem laneBudget_exact (n p b : Nat) : laneBudget n p ≤ b ↔ n+1 ≤ (p+1)*(b+1) := by
  unfold laneBudget
  have next := Nat.div_lt_iff_lt_mul (k := p+1) (x := n) (y := b+1) (Nat.succ_pos _)
  rw [Nat.mul_comm (b+1)] at next
  omega

/-- A constructive first batch for any lane allocation. -/
def balancedKey (widths : Fin m → Nat) (first : Fin m → Nat) : List (Port widths) :=
  joinSlots fun i => Chain.balancedMarkers (widths i) (first i) (laneBudget (widths i) (first i))

theorem balancedKey_cost (widths : Fin m → Nat) (first : Fin m → Nat) (t : Thresholds widths) :
    (balancedKey widths first).length ≤ total first ∧
      widthSum (balancedKey widths first) t ≤ total (fun i => laneBudget (widths i) (first i)) := by
  let localKey := fun i => Chain.balancedMarkers (widths i) (first i) (laneBudget (widths i) (first i))
  have fits (i : Fin m) : (widths i)+1 ≤ (first i+1)*(laneBudget (widths i) (first i)+1) :=
    (laneBudget_exact ..).mp (Nat.le_refl _)
  have localCost (i : Fin m) := Chain.balancedMarkers_cost (fits i)
  constructor
  · rw [balancedKey,joinSlots_length]
    exact total_mono _ _ (fun i => (localCost i).1)
  · apply total_mono
    intro i
    change (Chain.markerBounds (laneSlots (joinSlots localKey) i) (t i)).2 -
      (Chain.markerBounds (laneSlots (joinSlots localKey) i) (t i)).1 ≤ _
    rw [laneSlots_join]
    exact (Chain.fiberWidth_iff_bounds ..).mpr (localCost i).2 (t i)

def HasBudget (widths : Fin m → Nat) (first second : Nat) : Prop :=
  ∃ outer : List (Port widths), outer.length ≤ first ∧ ∀ t : Thresholds widths,
    ∃ inner : List (Port widths), inner.length ≤ second ∧ Determines outer t inner

/-- The global budget reduces exactly to assigning a first-batch count to each lane. -/
theorem budget_exact (widths : Fin m → Nat) (first second : Nat) :
    HasBudget widths first second ↔
      ∃ allocation : Fin m → Nat, total allocation ≤ first ∧
        total (fun i => laneBudget (widths i) (allocation i)) ≤ second := by
  constructor
  · rintro ⟨outer,within,solves⟩
    let allocation := fun i => (laneSlots outer i).length
    obtain ⟨t,worst⟩ := simultaneous_worst outer
    obtain ⟨inner,small,works⟩ := solves t
    let peak := fun i => (span outer t i).2-(span outer t i).1
    have lower (i : Fin m) : laneBudget (widths i) (allocation i) ≤ peak i := by
      apply (laneBudget_exact ..).mpr
      apply (Chain.two_stage_budget ..).mp
      exact ⟨laneSlots outer i, Nat.le_refl _, (Chain.fiberWidth_iff_bounds ..).mp (worst i)⟩
    refine ⟨allocation, ?_, Nat.le_trans (total_mono _ _ lower)
      (Nat.le_trans ((innerKey_optimal outer t).2 inner works) small)⟩
    rwa [laneSlots_total]
  · rintro ⟨allocation,firstFits,secondFits⟩
    let outer := balancedKey widths allocation
    have initial := (balancedKey_cost widths allocation (fun _ => 0)).1
    refine ⟨outer, Nat.le_trans initial firstFits, fun t => ⟨innerKey outer t, ?_, (innerKey_optimal outer t).1⟩⟩
    rw [innerKey_length]
    exact Nat.le_trans (balancedKey_cost widths allocation t).2 secondFits

/-- Named ports may be laid out in any order, as long as each occurs exactly once. -/
structure Layout (widths : Fin m → Nat) where
  size : Nat
  port : Fin size → Port widths
  covers : ∀ p, ∃ i, port i = p
  distinct : ∀ {i j}, port i = port j → i = j

def Layout.build (widths : Fin m → Nat) : Layout widths :=
  let names := joinSlots (fun i => List.finRange (widths i))
  let indexed : Vector (Port widths) names.length := ⟨names.toArray, List.size_toArray⟩
  have same (i : Fin names.length) : indexed.get i = names.get i := by
    simp [indexed,Vector.get,List.get_eq_getElem]
  ⟨names.length, indexed.get, fun ⟨lane,slot⟩ => by
    obtain ⟨i,named⟩ := List.get_of_mem
      ((mem_joinSlots (fun i => List.finRange (widths i)) lane slot).mpr (mem_finRange slot))
    exact ⟨i,(same i).trans named⟩,
    fun {i j} equals => by
      have unique := joinSlots_distinct (fun lane => List.finRange (widths lane)) (fun _ => finRange_distinct _)
      have distinct := List.pairwise_iff_getElem.mp unique
      have matchGet : names[i.val] = names[j.val] := by simpa [same,List.get_eq_getElem] using equals
      rcases Nat.lt_trichotomy i.val j.val with before | eq | after
      · exact (distinct i.val j.val i.isLt j.isLt before matchGet).elim
      · exact Fin.ext eq
      · exact (distinct j.val i.val j.isLt i.isLt after matchGet.symm).elim⟩

def Layout.name (layout : Layout widths) (i : Fin layout.size) : Fin m × Nat :=
  ((layout.port i).1,(layout.port i).2.val)

def Layout.values (layout : Layout widths) (t : Thresholds widths) : Fin layout.size → Bool :=
  read t ∘ layout.port

def Layout.root (layout : Layout widths) : Summary layout.size :=
  CVLab.ThresholdSeamClosure.MarkerInterface.compile (widths := widths) [] [] layout.name

theorem Layout.root_exact (layout : Layout widths) (v : Fin layout.size → Bool) :
    layout.root.Accepts v ↔ ∃ t : Thresholds widths, layout.values t = v := by
  unfold root
  rw [CVLab.ThresholdSeamClosure.MarkerInterface.compile_exact]
  constructor
  · rintro ⟨t,_,_,h⟩
    exact ⟨t,funext h⟩
  · rintro ⟨t,eq⟩
    exact ⟨t,by simp,by simp,congrFun eq⟩

theorem Layout.root_closed (layout : Layout widths) : layout.root.Closed := by
  unfold root CVLab.ThresholdSeamClosure.MarkerInterface.compile summarizeLocal
  exact summarize_closed _ _

def Layout.plan (layout : Layout widths) : ProjectedWitness layout.size :=
  (WitnessTransfer.identity layout.size).project layout.root (List.finRange layout.size)

theorem Layout.plan_exact (layout : Layout widths) (v : Fin layout.size → Bool) (legal : layout.root.Accepts v) :
    layout.plan.read (layout.plan.input v) = (List.finRange layout.size).map v := by
  rw [plan,WitnessTransfer.project_exact _ _ layout.root_closed _ v legal,WitnessTransfer.run_identity]

theorem Layout.values_injective (layout : Layout widths) {a c : Thresholds widths}
    (same : layout.values a = layout.values c) : a = c := by
  funext i
  apply (Chain.fixed_markers (List.finRange (widths i))).mpr mem_finRange (a i) (c i)
  intro slot _
  obtain ⟨j,named⟩ := layout.covers ⟨i,slot⟩
  have answer := congrFun same j
  change read a (layout.port j) = read c (layout.port j) at answer
  rw [named] at answer
  exact answer

private theorem Layout.determines_iff (layout : Layout widths) (outer key : List (Fin layout.size)) (t : Thresholds widths) :
    layout.plan.DeterminesFiber layout.root outer (layout.values t) key ↔
      Determines (outer.map layout.port) t (key.map layout.port) := by
  have legal (a : Thresholds widths) : layout.root.Accepts (layout.values a) :=
    (layout.root_exact _).mpr ⟨a,rfl⟩
  constructor
  · intro works a c sameA sameC agrees
    have out := works (layout.values a) (layout.values c) (legal a) (legal c)
      (by simpa [values,List.map_map] using sameA) (by simpa [values,List.map_map] using sameC)
      (List.map_inj_left.mp (by simpa [values,List.map_map] using agrees))
    rw [layout.plan_exact _ (legal a),layout.plan_exact _ (legal c)] at out
    exact layout.values_injective (funext fun i => (List.map_inj_left.mp out) i (mem_finRange i))
  · intro works a c admitA admitC sameA sameC agrees
    obtain ⟨ta,rfl⟩ := (layout.root_exact a).mp admitA
    obtain ⟨tc,rfl⟩ := (layout.root_exact c).mp admitC
    have equal := works ta tc (by simpa [List.map_map,values] using sameA) (by simpa [List.map_map,values] using sameC)
      (by simpa [List.map_map,values] using List.map_inj_left.mpr agrees)
    rw [equal]

/-- The persistent compiler's inner key attains the interval count on each joint fiber. -/
theorem Layout.specialized_key_length (layout : Layout widths) (outer : List (Fin layout.size)) (t : Thresholds widths) :
    (layout.plan.specialize layout.root outer (layout.values t)).key.length = widthSum (outer.map layout.port) t := by
  let inner := (layout.plan.specialize layout.root outer (layout.values t)).key
  have legal := (layout.root_exact _).mpr ⟨t,rfl⟩
  have optimal := layout.plan.specialize_minimal layout.root layout.root_closed outer (layout.values t) legal
  have interval := innerKey_optimal (outer.map layout.port) t
  have lower := interval.2 (inner.map layout.port) ((layout.determines_iff outer inner t).mp optimal.1)
  classical
  let toIndex := fun port => Classical.choose (layout.covers port)
  let candidate := (innerKey (outer.map layout.port) t).map toIndex
  have roundTrip : candidate.map layout.port = innerKey (outer.map layout.port) t := by
    rw [List.map_map]
    calc
      _ = (innerKey (outer.map layout.port) t).map id :=
        List.map_congr_left (fun p _ => Classical.choose_spec (layout.covers p))
      _ = _ := List.map_id _
  have fits := (layout.determines_iff outer candidate t).mpr (roundTrip.symm ▸ interval.1)
  have upper := optimal.2 candidate fits
  exact Nat.le_antisymm (by simpa [candidate,innerKey_length] using upper) (by simpa only [List.length_map] using lower)

end CVLab.IndependentChainConditionalBudget
