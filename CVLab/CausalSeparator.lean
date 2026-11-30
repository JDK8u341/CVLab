import CVLab.SeparatorTree
import CVLab.PlanarTemporalCut

namespace CVLab

/-- A binary decomposition of real space-time checks and observable pins.
    Leaves carry at most ten coordinates. Moving a leaf changes the induced
    separators, while the set of physical constraints is preserved. -/
inductive CausalSeparator where
  | empty
  | update (check : SpacetimeSite)
  | port (site : SpacetimeSite)
  | pin (site : SpacetimeSite) (value : Bool)
  | join (left right : CausalSeparator)

namespace CausalSeparator

def checks : CausalSeparator → List SpacetimeSite
  | .empty | .port .. | .pin .. => []
  | .update event => [event]
  | .join left right => left.checks ++ right.checks

def pins : CausalSeparator → List (SpacetimeSite × Bool)
  | .empty | .port .. | .update .. => []
  | .pin site value => [(site,value)]
  | .join left right => left.pins ++ right.pins

def covers (tree : CausalSeparator) : Prop :=
  ∀ check ∈ planarObservationChecks (tree.pins.map Prod.fst), check ∈ tree.checks

def coversBoundary (tree : CausalSeparator) (boundary : List SpacetimeSite) : Prop :=
  ∀ check ∈ planarObservationChecks (boundary ++ tree.pins.map Prod.fst), check ∈ tree.checks

private def updateClause (r : Rule) (check : SpacetimeSite) : LocalClause SpacetimeSite where
  sites := updateSupport check
  accepts := fun trace => trace (check.1+1,check.2) == step r (layer trace check.1) check.2
  localCongr := by
    intro a b agrees
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact (SpacetimeSystem r).depends check a b agrees

private def pinClause (site : SpacetimeSite) (value : Bool) : LocalClause SpacetimeSite where
  sites := [site]
  accepts := fun trace => trace site == value
  localCongr := by
    intro a b agrees
    change (a site == value) = (b site == value)
    rw [agrees site List.mem_cons_self]

def compile (r : Rule) : CausalSeparator → SeparatorTree SpacetimeSite
  | .empty => .leaf ⟨[],fun _ => true,fun _ _ _ => rfl⟩
  | .update event => .leaf (updateClause r event)
  | .port site => .leaf ⟨[site],fun _ => true,fun _ _ _ => rfl⟩
  | .pin site value => .leaf (pinClause site value)
  | .join left right => .join (compile r left) (compile r right)

theorem compile_exact (r : Rule) (tree : CausalSeparator) (trace : Trace) :
    (tree.compile r).accepts trace = true ↔
      ((SpacetimeSystem r).ValidOn (· ∈ tree.checks) trace) ∧
        ∀ pin ∈ tree.pins, trace pin.1 = pin.2 := by
  induction tree with
  | empty => simp [compile,SeparatorTree.accepts,ConstraintSystem.ValidOn,checks,pins]
  | update event =>
    simp [compile,SeparatorTree.accepts,updateClause,ConstraintSystem.ValidOn,checks,pins,SpacetimeSystem]
  | port site => simp [compile,SeparatorTree.accepts,ConstraintSystem.ValidOn,checks,pins]
  | pin site value =>
    simp [compile,SeparatorTree.accepts,pinClause,ConstraintSystem.ValidOn,checks,pins]
  | join left right lo hi =>
    change ((left.compile r).accepts trace && (right.compile r).accepts trace) = true ↔ _
    simp only [Bool.and_eq_true,lo,hi,ConstraintSystem.ValidOn,checks,pins,List.forall_mem_append]
    constructor
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
      exact ⟨⟨a,c⟩,⟨b,d⟩⟩
    · rintro ⟨⟨a,c⟩,⟨b,d⟩⟩
      exact ⟨⟨a,b⟩,⟨c,d⟩⟩

def solve (r : Rule) (tree : CausalSeparator) : Bool :=
  (tree.compile r).feasible [] (fun _ => false)

/-- The entire relation of time-stamped ports is computed by the separators.
    Observation pins are unary constraints and need no root table coordinates. -/
theorem boundaryTable_exact (r : Rule) (tree : CausalSeparator) (boundary : List SpacetimeSite)
    (complete : tree.coversBoundary boundary)
    (portsPresent : ∀ cell ∈ boundary, cell ∈ (tree.compile r).scope) (wants : Trace) :
    (∃ row ∈ (tree.compile r).table boundary, ∀ cell ∈ boundary, row cell = wants cell) ↔
      ∃ initial : Config, (∀ pin ∈ tree.pins, planarTrace r initial pin.1 = pin.2) ∧
        ∀ cell ∈ boundary, planarTrace r initial cell = wants cell := by
  rw [SeparatorTree.table_exact _ _ portsPresent]
  simp only [SeparatorTree.realizes,compile_exact]
  constructor
  · rintro ⟨trace,⟨valid,assigned⟩,onPorts⟩
    let targets := boundary ++ tree.pins.map Prod.fst
    have closed : (SpacetimeSystem r).ValidOn (· ∈ planarObservationChecks targets) trace :=
      fun event inside => valid event (complete event inside)
    have exactCell (cell : SpacetimeSite) (seen : cell ∈ targets) :
        planarTrace r (layer trace 0) cell = trace cell :=
      (planarObservation_sound r targets trace closed cell seen).symm
    refine ⟨layer trace 0,?_,?_⟩
    · intro pin present
      exact (exactCell pin.1 (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨pin,present,rfl⟩)))).trans (assigned pin present)
    · intro cell present
      exact (exactCell cell (List.mem_append.mpr (Or.inl present))).trans (onPorts cell present)
  · rintro ⟨initial,assigned,onPorts⟩
    exact ⟨planarTrace r initial,⟨fun ⟨_,_⟩ _ => rfl,assigned⟩,onPorts⟩

/-- Any decomposition that includes all observed causal checks gives the
    same answer as exact evolution on the unrestricted plane. -/
theorem solve_exact (r : Rule) (tree : CausalSeparator) (complete : tree.covers) :
    tree.solve r = true ↔ ∃ initial : Config, ∀ pin ∈ tree.pins,
      evolve r pin.1.1 initial pin.1.2 = pin.2 := by
  rw [solve,SeparatorTree.feasible_exact _ [] (by simp)]
  simp only [SeparatorTree.realizes,List.not_mem_nil,false_implies,imp_true_iff,and_true,compile_exact]
  constructor
  · rintro ⟨trace,valid,assigned⟩
    have closed : (SpacetimeSystem r).ValidOn (· ∈ planarObservationChecks (tree.pins.map Prod.fst)) trace :=
      fun event inside => valid event (complete event inside)
    refine ⟨layer trace 0,?_⟩
    intro pin present
    have actual := planarObservation_sound r (tree.pins.map Prod.fst) trace closed pin.1
      (List.mem_map.mpr ⟨pin,present,rfl⟩)
    exact actual.symm.trans (assigned pin present)
  · rintro ⟨initial,assigned⟩
    exact ⟨planarTrace r initial,fun ⟨_,_⟩ _ => rfl,assigned⟩

private def pinTree : List (SpacetimeSite × Bool) → CausalSeparator
  | [] => .empty
  | (cell,value)::more => .join (.pin cell value) (pinTree more)

private theorem pinTree_pins (observed : List (SpacetimeSite × Bool)) :
    (pinTree observed).pins = observed := by
  induction observed with
  | nil => rfl
  | cons next more ih => simp [pinTree,pins,ih]

private def openPorts : List SpacetimeSite → CausalSeparator → CausalSeparator
  | [], tail => tail
  | site::rest, tail => .join (.port site) (openPorts rest tail)

private theorem openPorts_pins (exposed : List SpacetimeSite) (tail : CausalSeparator) :
    (openPorts exposed tail).pins = tail.pins := by
  induction exposed with
  | nil => rfl
  | cons site rest ih => simp [openPorts,pins,ih]

private theorem openPorts_scope (r : Rule) (exposed : List SpacetimeSite) (tail : CausalSeparator) :
    ∀ p ∈ exposed, p ∈ ((openPorts exposed tail).compile r).scope := by
  induction exposed with
  | nil => simp
  | cons site rest ih =>
    intro p member
    rcases List.mem_cons.mp member with rfl | next
    · exact (SeparatorTree.mem_join_scope ..).mpr (Or.inl List.mem_cons_self)
    · exact (SeparatorTree.mem_join_scope ..).mpr (Or.inr (ih p next))

private def attachUpdates : List SpacetimeSite → CausalSeparator → CausalSeparator
  | [], tail => tail
  | event::more, tail => .join (.update event) (attachUpdates more tail)

private theorem attachUpdates_pins (events : List SpacetimeSite) (tail : CausalSeparator) :
    (attachUpdates events tail).pins = tail.pins := by
  induction events with
  | nil => rfl
  | cons event rest ih => simp [attachUpdates,pins,ih]

private theorem attachUpdates_checks (events : List SpacetimeSite) (tail : CausalSeparator) :
    (attachUpdates events tail).checks = events ++ tail.checks := by
  induction events with
  | nil => rfl
  | cons event rest ih => simp [attachUpdates,checks,ih]

private theorem attachUpdates_scope (r : Rule) (events : List SpacetimeSite) (tail : CausalSeparator) :
    ∀ p ∈ (tail.compile r).scope, p ∈ ((attachUpdates events tail).compile r).scope := by
  induction events with
  | nil => exact fun _ h => h
  | cons event rest ih =>
    intro p known
    exact (SeparatorTree.mem_join_scope ..).mpr (Or.inr (ih p known))

def fromBoundary (observed : List (SpacetimeSite × Bool)) (exposed : List SpacetimeSite) : CausalSeparator :=
  attachUpdates (distinctPlanarChecks (exposed ++ observed.map Prod.fst)) (openPorts exposed (pinTree observed))

theorem fromBoundary_pins (observed : List (SpacetimeSite × Bool)) (exposed : List SpacetimeSite) :
    (fromBoundary observed exposed).pins = observed := by
  rw [fromBoundary,attachUpdates_pins,openPorts_pins,pinTree_pins]

theorem fromBoundary_covers (observed : List (SpacetimeSite × Bool)) (exposed : List SpacetimeSite) :
    (fromBoundary observed exposed).coversBoundary exposed := by
  unfold coversBoundary
  rw [fromBoundary_pins]
  intro event present
  rw [fromBoundary,attachUpdates_checks,List.mem_append]
  exact Or.inl (mem_distinctPlanarChecks.mpr present)

theorem table_fromBoundary (r : Rule) (observed : List (SpacetimeSite × Bool)) (exposed : List SpacetimeSite)
    (wants : Trace) :
    (∃ row ∈ ((fromBoundary observed exposed).compile r).table exposed, ∀ p ∈ exposed, row p = wants p) ↔
      ∃ initial : Config, (∀ pin ∈ observed, planarTrace r initial pin.1 = pin.2) ∧
        ∀ p ∈ exposed, planarTrace r initial p = wants p := by
  have included : ∀ p ∈ exposed, p ∈ ((fromBoundary observed exposed).compile r).scope :=
    fun p h => attachUpdates_scope r _ _ p (openPorts_scope r exposed _ p h)
  rw [boundaryTable_exact r _ _ (fromBoundary_covers observed exposed) included,fromBoundary_pins]

def fromPins (observed : List (SpacetimeSite × Bool)) : CausalSeparator :=
  fromBoundary observed []

theorem fromPins_pins (observed : List (SpacetimeSite × Bool)) :
    (fromPins observed).pins = observed :=
  fromBoundary_pins observed []

theorem fromPins_covers (observed : List (SpacetimeSite × Bool)) : (fromPins observed).covers :=
  fromBoundary_covers observed []

theorem solve_fromPins (r : Rule) (observed : List (SpacetimeSite × Bool)) :
    (fromPins observed).solve r = true ↔ ∃ initial : Config, ∀ pin ∈ observed,
      evolve r pin.1.1 initial pin.1.2 = pin.2 := by
  rw [solve_exact r (fromPins observed) (fromPins_covers observed),fromPins_pins]

end CausalSeparator
end CVLab
