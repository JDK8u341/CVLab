import CVLab.CausalSeparator
import CVLab.ColumnTransfer

namespace CVLab.CausalStrip

abbrev Observation := SpacetimeSite × Bool

def rank (p : SpacetimeSite) : Int := p.2.1

def inStrip (base : Int) (height horizon : Nat) (p : SpacetimeSite) : Prop :=
  p.1 ≤ horizon ∧ base ≤ p.2.2 ∧ p.2.2 < base+(height : Int)

/-- A column retains only the causal halo for the corresponding time.
    Radius zero is the last time, and radius `horizon` is time zero. -/
def column (base x : Int) (height horizon : Nat) : List SpacetimeSite :=
  (List.range (horizon+1)).flatMap fun radius =>
    (List.range (height+2*radius)).map fun (offset : Nat) => (horizon-radius,(x,base-(radius : Int)+(offset : Int)))

theorem column_length (base x : Int) (height horizon : Nat) :
    (column base x height horizon).length = (horizon+1)*(height+horizon) := by
  have sum (t : Nat) : ((List.range (t+1)).map (fun r => height+2*r)).sum = (t+1)*(height+t) := by
    have sumAppend (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
      induction a with
      | nil => simp
      | cons first rest ih => simp [ih,Nat.add_assoc]
    induction t with
    | zero => simp [show List.range 1 = [0] by decide]
    | succ t ih =>
      rw [List.range_succ,List.map_append,sumAppend,ih]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      calc
        (t+1)*(height+t)+(height+2*(t+1)) =
            (t+1)*(height+(t+1))+(height+(t+1)) := by
              simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
              omega
        _ = (t+1+1)*(height+(t+1)) := by simp only [Nat.add_mul,Nat.one_mul]
  simpa only [column,List.length_flatMap,List.length_map,List.length_range] using sum horizon

theorem mem_column_of_bounds (base : Int) (height horizon : Nat) (p : SpacetimeSite)
    (time : p.1 ≤ horizon)
    (lower : base-((horizon-p.1 : Nat) : Int) ≤ p.2.2)
    (upper : p.2.2 < base+(height : Int)+((horizon-p.1 : Nat) : Int)) :
    p ∈ column base (rank p) height horizon := by
  let r := horizon-p.1
  let offset := (p.2.2-(base-(r : Int))).toNat
  have earlier : horizon-r = p.1 := by dsimp [r]; omega
  have fits : offset < height+2*r := by dsimp [offset,r]; omega
  have y : base-(r : Int)+(offset : Int) = p.2.2 := by dsimp [offset,r]; omega
  apply List.mem_flatMap.mpr
  refine ⟨r,List.mem_range.mpr (by dsimp [r]; omega),List.mem_map.mpr ⟨offset,List.mem_range.mpr fits,?_⟩⟩
  exact Prod.ext earlier (Prod.ext rfl y)

theorem column_rank (base x : Int) (height horizon : Nat) (p : SpacetimeSite)
    (member : p ∈ column base x height horizon) : rank p = x := by
  obtain ⟨rad,_,around⟩ := List.mem_flatMap.mp member
  obtain ⟨off,_,rfl⟩ := List.mem_map.mp around
  rfl

inductive Action where
  | update (event : SpacetimeSite)
  | pin (cell : SpacetimeSite) (value : Bool)

namespace Action

def owner : Action → Int
  | .update event => rank event
  | .pin cell _ => rank cell

def clause (rule : Rule) : Action → LocalClause SpacetimeSite
  | .update event => CausalSeparator.updateClause rule event
  | .pin cell value => CausalSeparator.pinClause cell value

def causal : Action → CausalSeparator
  | .update event => .update event
  | .pin cell value => .pin cell value

theorem distinct (r : Rule) (a : Action) : (a.clause r).sites.Nodup := by
  cases a with
  | pin site value => exact List.nodup_cons.mpr ⟨by simp,List.nodup_nil⟩
  | update event =>
    rcases event with ⟨t,p⟩
    change ((t+1,p)::(t,p)::(moore.map fun d => (t,add p d))).Nodup
    apply List.nodup_cons.mpr
    constructor
    · intro inside
      rcases List.mem_cons.mp inside with same | neighbor
      · have eq := congrArg Prod.fst same
        simp only [Prod.fst] at eq
        omega
      · obtain ⟨d,_,eq⟩ := List.mem_map.mp neighbor
        have same := congrArg Prod.fst eq
        simp only [Prod.fst] at same
        omega
    · apply List.nodup_cons.mpr
      constructor
      · intro inside
        obtain ⟨d,known,eq⟩ := List.mem_map.mp inside
        have x := congrArg (fun e : SpacetimeSite => e.2.1) eq
        have y := congrArg (fun e : SpacetimeSite => e.2.2) eq
        simp only [add] at x y
        have zero : d = (0,0) := Prod.ext (by omega) (by omega)
        rw [zero] at known
        exact (by decide : (0,0) ∉ moore) known
      · apply List.pairwise_map.mpr
        apply (by decide : moore.Nodup).imp
        intro a b ne same
        have x := congrArg (fun e : SpacetimeSite => e.2.1) same
        have y := congrArg (fun e : SpacetimeSite => e.2.2) same
        simp only [add] at x y
        exact ne (Prod.ext (by omega) (by omega))

end Action

def raw (observed : List Observation) : List Action :=
  (distinctPlanarChecks (observed.map Prod.fst)).map Action.update ++
    observed.map (fun pin => Action.pin pin.1 pin.2)

@[nospecialize] def actions (observed : List Observation) : List Action :=
  ColumnSweep.orderBy Action.owner (raw observed)

theorem actions_perm (observed : List Observation) : (actions observed).Perm (raw observed) :=
  ColumnSweep.orderBy_perm ..

theorem actions_sorted (observed : List Observation) : (actions observed).Pairwise (fun a b => a.owner ≤ b.owner) :=
  ColumnSweep.orderBy_sorted ..

@[nospecialize] def layout : List Action → CausalSeparator
  | [] => .empty
  | a::tail => .join a.causal (layout tail)

theorem compile_layout (r : Rule) (commands : List Action) :
    (layout commands).compile r = ColumnSweep.tree (Action.clause r) commands := by
  induction commands with
  | nil => rfl
  | cons a tail ih =>
    simp only [layout,ColumnSweep.tree,CausalSeparator.compile,ih]
    cases a <;> rfl

private theorem checks_layout (commands : List Action) (event : SpacetimeSite) :
    event ∈ (layout commands).checks ↔ Action.update event ∈ commands := by
  induction commands with
  | nil => simp [layout,CausalSeparator.checks]
  | cons a rest ih => cases a <;> simp [layout,Action.causal,CausalSeparator.checks,ih,eq_comm]

private theorem pins_layout (commands : List Action) (pin : Observation) :
    pin ∈ (layout commands).pins ↔ Action.pin pin.1 pin.2 ∈ commands := by
  induction commands with
  | nil => simp [layout,CausalSeparator.pins]
  | cons a rest ih =>
    cases pin
    cases a <;> simp [layout,Action.causal,CausalSeparator.pins,ih,eq_comm]

private theorem update_mem (observed : List Observation) (event : SpacetimeSite) :
    Action.update event ∈ actions observed ↔ event ∈ distinctPlanarChecks (observed.map Prod.fst) := by
  rw [(actions_perm observed).mem_iff]
  simp [raw,List.mem_map]

private theorem pin_mem (observed : List Observation) (pin : Observation) :
    Action.pin pin.1 pin.2 ∈ actions observed ↔ pin ∈ observed := by
  rcases pin with ⟨cell,value⟩
  rw [(actions_perm observed).mem_iff]
  simp [raw,List.mem_map]

theorem ancestor_locality (targets : List SpacetimeSite) (base : Int) (height horizon : Nat)
    (band : ∀ p ∈ targets, inStrip base height horizon p)
    (event : SpacetimeSite) (check : event ∈ planarObservationChecks targets)
    (p : SpacetimeSite) (listed : p ∈ updateSupport event) :
    p ∈ column base (rank p) height horizon ∧ rank event-1 ≤ rank p ∧ rank p ≤ rank event+1 := by
  obtain ⟨target,sees,earlier,radius⟩ := (mem_planarObservationChecks _ _).mp check
  have ⟨later,down,up⟩ := band target sees
  simp only [updateSupport,List.mem_cons,List.mem_map] at listed
  rcases listed with rfl | rfl | ⟨d,neighbor,rfl⟩
  · refine ⟨mem_column_of_bounds base height horizon _ (by simp only [Prod.fst]; omega) ?_ ?_,?_⟩
    · simp only [Prod.fst,Prod.snd] at *
      omega
    · simp only [Prod.fst,Prod.snd] at *
      omega
    · simp only [rank,Prod.snd]
      omega
  · refine ⟨mem_column_of_bounds base height horizon _ (by omega)
      (by simp only [Prod.fst,Prod.snd]; omega) (by simp only [Prod.fst,Prod.snd]; omega),?_⟩
    simp only [rank,Prod.snd]
    omega
  · have bounds := moore_bounds neighbor
    refine ⟨mem_column_of_bounds base height horizon _ (by simp only [Prod.fst]; omega) ?_ ?_,?_⟩
    · simp only [add,Prod.fst,Prod.snd] at *
      omega
    · simp only [add,Prod.fst,Prod.snd] at *
      omega
    · simp only [rank,add,Prod.snd]
      omega

private theorem update_locality (r : Rule) (observed : List Observation) (base : Int) (height horizon : Nat)
    (band : ∀ pin ∈ observed, inStrip base height horizon pin.1)
    (event : SpacetimeSite) (selected : Action.update event ∈ actions observed)
    (p : SpacetimeSite) (listed : p ∈ ((Action.update event).clause r).sites) :
    p ∈ column base (rank p) height horizon ∧ rank event-1 ≤ rank p ∧ rank p ≤ rank event+1 := by
  apply ancestor_locality (observed.map Prod.fst) base height horizon _ event
    (mem_distinctPlanarChecks.mp ((update_mem observed event).mp selected)) p listed
  intro site included
  obtain ⟨pin,seen,rfl⟩ := List.mem_map.mp included
  exact band pin seen

private theorem clause_locality (r : Rule) (observed : List Observation) (base : Int) (height horizon : Nat)
    (band : ∀ pin ∈ observed, inStrip base height horizon pin.1) (a : Action) (chosen : a ∈ actions observed)
    (p : SpacetimeSite) (listed : p ∈ (a.clause r).sites) :
    p ∈ column base (rank p) height horizon ∧ a.owner-1 ≤ rank p ∧ rank p ≤ a.owner+1 := by
  cases a with
  | update event => exact update_locality r observed base height horizon band event chosen p listed
  | pin cell value =>
    change p ∈ [cell] at listed
    rw [List.mem_singleton] at listed
    subst p
    have atCell : inStrip base height horizon cell := band (cell,value) ((pin_mem observed (cell,value)).mp chosen)
    obtain ⟨time,lower,upper⟩ := atCell
    refine ⟨mem_column_of_bounds base height horizon cell time (by omega) (by omega),?_⟩
    change rank cell-1 ≤ rank cell ∧ rank cell ≤ rank cell+1
    omega

def fromPins (observed : List Observation) : CausalSeparator :=
  layout (actions observed)

theorem fromPins_correct (r : Rule) (observed : List Observation) :
    (fromPins observed).solve r = true ↔ ∃ initial : Config, ∀ pin ∈ observed,
      evolve r pin.1.1 initial pin.1.2 = pin.2 := by
  have pins (pin : Observation) : pin ∈ (fromPins observed).pins ↔ pin ∈ observed :=
    (pins_layout (actions observed) pin).trans (pin_mem observed pin)
  have complete : (fromPins observed).covers := by
    intro event relevant
    obtain ⟨target,listed,time,close⟩ := (mem_planarObservationChecks _ _).mp relevant
    obtain ⟨pin,here,rfl⟩ := List.mem_map.mp listed
    apply (checks_layout (actions observed) event).mpr
    apply (update_mem observed event).mpr
    apply mem_distinctPlanarChecks.mpr
    apply (mem_planarObservationChecks _ _).mpr
    exact ⟨pin.1,List.mem_map.mpr ⟨pin,(pins pin).mp here,rfl⟩,time,close⟩
  simp only [CausalSeparator.solve_exact r _ complete,pins]

theorem width_le (r : Rule) (observed : List Observation) (base : Int) (height horizon : Nat)
    (band : ∀ pin ∈ observed, inStrip base height horizon pin.1) :
    ((fromPins observed).compile r).width [] ≤ 3*((horizon+1)*(height+horizon)) := by
  rw [fromPins,compile_layout]
  apply ColumnSweep.width_le (Action.clause r) rank Action.owner
    (fun x => column base x height horizon) ((horizon+1)*(height+horizon))
  · intro x
    rw [column_length]
    exact Nat.le_refl _
  · exact actions_sorted observed
  · exact clause_locality r observed base height horizon band
  · exact fun a _ => Action.distinct r a

theorem nodeCount (r : Rule) (observed : List Observation) :
    ((fromPins observed).compile r).nodeCount =
      2*((distinctPlanarChecks (observed.map Prod.fst)).length + observed.length)+1 := by
  rw [fromPins,compile_layout,ColumnSweep.nodes,(actions_perm observed).length_eq]
  simp only [raw,List.length_append,List.length_map]

theorem candidateBound_le (r : Rule) (observed : List Observation) (base : Int) (height horizon : Nat)
    (band : ∀ pin ∈ observed, inStrip base height horizon pin.1) :
    ((fromPins observed).compile r).candidateBound [] ≤
      (2*((distinctPlanarChecks (observed.map Prod.fst)).length + observed.length)+1) *
        2^(9*((horizon+1)*(height+horizon))) := by
  have bound := SeparatorTree.candidateBound_le ((fromPins observed).compile r) []
    (3*((horizon+1)*(height+horizon))) (width_le r observed base height horizon band)
  rw [nodeCount] at bound
  simpa only [← Nat.mul_assoc,show 3*3 = 9 from rfl] using bound

@[nospecialize] def solve (r : Rule) (base : Int) (height horizon : Nat) (observed : List Observation) : Bool :=
  ColumnSweep.feasible (Action.clause r) (fun x => column base x height horizon) Action.owner (actions observed)

/-- The bounded state scan and the general separator solver have the same
    answer whenever the pins lie in the specified strip and time interval. -/
theorem solve_eq (r : Rule) (base : Int) (height horizon : Nat) (observed : List Observation)
    (band : ∀ pin ∈ observed, inStrip base height horizon pin.1) :
    solve r base height horizon observed = (fromPins observed).solve r := by
  apply Bool.eq_iff_iff.mpr
  unfold solve
  rw [ColumnSweep.feasible_exact (Action.clause r) rank (fun x => column base x height horizon) Action.owner
    (actions observed) (fun x p => column_rank base x height horizon p) (actions_sorted observed)
    (clause_locality r observed base height horizon band)]
  rw [CausalSeparator.solve,SeparatorTree.feasible_exact _ [] (by simp),fromPins,compile_layout]
  simp [SeparatorTree.realizes]

theorem solve_correct (r : Rule) (base : Int) (height horizon : Nat) (observed : List Observation)
    (band : ∀ pin ∈ observed, inStrip base height horizon pin.1) :
    solve r base height horizon observed = true ↔ ∃ initial : Config, ∀ pin ∈ observed,
      evolve r pin.1.1 initial pin.1.2 = pin.2 := by
  rw [solve_eq r base height horizon observed band,fromPins_correct]

theorem scheduled_actions (observed : List Observation) :
    (actions observed).length = (distinctPlanarChecks (observed.map Prod.fst)).length + observed.length := by
  rw [(actions_perm observed).length_eq]
  simp only [raw,List.length_append,List.length_map]

theorem indexed_rowVisits_le (observed : List Observation) (base : Int) (height horizon : Nat) :
    ColumnSweep.rowVisits (fun x => column base x height horizon) Action.owner (actions observed) ≤
      ((distinctPlanarChecks (observed.map Prod.fst)).length + observed.length) *
        (2*2^(3*((horizon+1)*(height+horizon)))) := by
  have measured := ColumnSweep.rowVisits_le (fun x => column base x height horizon) ((horizon+1)*(height+horizon))
    (fun x => by rw [column_length]; exact Nat.le_refl _) Action.owner (actions observed)
  rwa [scheduled_actions] at measured

private def stripColumns (base first : Int) (span height horizon : Nat) : List SpacetimeSite :=
  (List.range span).flatMap fun offset : Nat => column base (first+(offset : Int)) height horizon

private theorem stripColumns_length (base first : Int) (span height horizon : Nat) :
    (stripColumns base first span height horizon).length = span*((horizon+1)*(height+horizon)) := by
  simp only [stripColumns,List.length_flatMap,column_length,List.map_const',List.length_range,List.sum_replicate_nat]

private theorem stripColumns_mem (base first : Int) (span height horizon : Nat) (p : SpacetimeSite)
    (left : first ≤ rank p) (right : rank p < first+(span : Int))
    (loc : p ∈ column base (rank p) height horizon) :
    p ∈ stripColumns base first span height horizon := by
  let offset := (rank p-first).toNat
  have offsetBound : offset < span := by dsimp [offset]; omega
  have position : first+(offset : Int) = rank p := by dsimp [offset]; omega
  exact List.mem_flatMap.mpr ⟨offset,List.mem_range.mpr offsetBound,by rwa [position]⟩

def inRectangle (base first : Int) (span height horizon : Nat) (p : SpacetimeSite) : Prop :=
  inStrip base height horizon p ∧ first ≤ rank p ∧ rank p < first+(span : Int)

theorem updates_le_span (r : Rule) (observed : List Observation) (base first : Int) (span height horizon : Nat)
    (box : ∀ pin ∈ observed, inRectangle base first span height horizon pin.1) :
    (distinctPlanarChecks (observed.map Prod.fst)).length ≤
      (span+2*horizon)*((horizon+1)*(height+horizon)) := by
  let updates := distinctPlanarChecks (observed.map Prod.fst)
  let container := stripColumns base (first-(horizon : Int)) (span+2*horizon) height horizon
  have distinct : updates.Nodup := by
    dsimp only [updates,distinctPlanarChecks]
    exact Std.TreeSet.distinct_toList.imp (fun different same => different (Std.compare_eq_iff_eq.mpr same))
  have subset (event : SpacetimeSite) (listed : event ∈ updates) : event ∈ container := by
    obtain ⟨target,found,time,near⟩ := (mem_planarObservationChecks _ _).mp (mem_distinctPlanarChecks.mp listed)
    obtain ⟨pin,seen,rfl⟩ := List.mem_map.mp found
    obtain ⟨inBand,lo,hi⟩ := box pin seen
    have horizonBound := inBand.1
    have atColumn := (update_locality r observed base height horizon (fun a h => (box a h).1) event
      ((update_mem observed event).mpr listed) event (by simp [Action.clause,CausalSeparator.updateClause,updateSupport])).1
    apply stripColumns_mem base (first-(horizon : Int)) (span+2*horizon) height horizon event _ _ atColumn
    · simp only [rank] at *
      omega
    · simp only [rank] at *
      omega
  have bound := nodup_length_of_subset updates container distinct subset
  rwa [stripColumns_length] at bound

theorem indexed_rowVisits_le_span (r : Rule) (observed : List Observation) (base first : Int) (span height horizon : Nat)
    (box : ∀ pin ∈ observed, inRectangle base first span height horizon pin.1) :
    ColumnSweep.rowVisits (fun x => column base x height horizon) Action.owner (actions observed) ≤
      (((span+2*horizon)*((horizon+1)*(height+horizon))) + observed.length) *
        (2*2^(3*((horizon+1)*(height+horizon)))) :=
  Nat.le_trans (indexed_rowVisits_le observed base height horizon) (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (updates_le_span r observed base first span height horizon box) _))

end CVLab.CausalStrip
