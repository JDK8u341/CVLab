import CVLab.AffineSeamSolver

namespace CVLab

private def affineTriple {size : Nat} (a b c : Fin size → Bool) : Fin size → Bool :=
  fun port => Bool.xor (Bool.xor (a port) (b port)) (c port)

private theorem affineTriple_eval {size : Nat} (row : AffinePort size) (a b c : Fin size → Bool) :
    row.eval (affineTriple a b c) = Bool.xor (Bool.xor (row.eval a) (row.eval b)) (row.eval c) := by
  have pair (port : Fin size) : Bool.xor (affineTriple a b c port) (c port) = Bool.xor (a port) (b port) := by
    have cancel : ∀ x y z : Bool, Bool.xor (Bool.xor (Bool.xor x y) z) z = Bool.xor x y := by decide
    exact cancel _ _ _
  have equal := row.eval_preserves_pairs (affineTriple a b c) c a b pair
  have recover : ∀ w x y z : Bool, Bool.xor w z = Bool.xor x y → w = Bool.xor (Bool.xor x y) z := by decide
  exact recover _ _ _ _ equal

namespace AffineSeamTable

variable {size : Nat}

private theorem realizable_triple (table : AffineSeamTable size) {a b c : Fin size → Bool}
    (wa : table.realizable a) (wb : table.realizable b) (wc : table.realizable c) :
    table.realizable (affineTriple a b c) := by
  rcases wa with ⟨ea,fa⟩
  rcases wb with ⟨eb,fb⟩
  rcases wc with ⟨ec,fc⟩
  refine ⟨affineTriple ea eb ec,?_⟩
  intro port
  rw [affineTriple_eval]
  change Bool.xor (Bool.xor (a port) (b port)) (c port) = _
  rw [fa port,fb port,fc port]

def Determines (table : AffineSeamTable size) (observations : List (AffinePort size)) (target : AffinePort size) : Prop :=
  ∀ a b, table.realizable a → table.realizable b →
    (∀ row ∈ observations, row.eval a = row.eval b) → target.eval a = target.eval b

private def reference (table : AffineSeamTable size) : Fin size → Bool :=
  fun port => (table.row port).eval (fun _ => false)

private theorem reference_realizable (table : AffineSeamTable size) : table.realizable table.reference :=
  ⟨fun _ => false,fun _ => rfl⟩

/-- One affine fiber determines whether an observation varies on any fiber
    of the indicated projection. This follows from closure under triple XOR. -/
theorem determines_fiber (table : AffineSeamTable size) (observations : List (AffinePort size))
    (target : AffinePort size) {point : Fin size → Bool} (accepted : table.realizable point) :
    table.Determines observations target ↔
      ∀ values, table.realizable values → (∀ row ∈ observations, row.eval values = row.eval point) →
        target.eval values = target.eval point := by
  constructor
  · exact fun determines values allowed rows => determines values point allowed accepted rows
  · intro fiber a b left right same
    have observes (row : AffinePort size) (listed : row ∈ observations) :
        row.eval (affineTriple a b point) = row.eval point := by
      rw [affineTriple_eval,same row listed,Bool.xor_self,Bool.false_xor]
    have forced := fiber (affineTriple a b point) (realizable_triple table left right accepted) observes
    rw [affineTriple_eval] at forced
    have beforeCancel : Bool.xor (Bool.xor (target.eval a) (target.eval b)) (target.eval point) =
        Bool.xor false (target.eval point) := forced.trans (Bool.false_xor _).symm
    have sameTarget := Bool.xor_left_inj.mp beforeCancel
    have law : ∀ a b : Bool, Bool.xor a b = false → a = b := by decide
    exact law _ _ sameTarget

private theorem constant_iff (row : AffinePort size) :
    row.pivot = none ↔ ∀ env, row.eval env = row.offset := by
  constructor
  · exact fun absent env => row.eval_no_coeff env (AffinePort.pivot_none absent)
  · intro all
    cases chosen : row.pivot with
    | none => rfl
    | some key =>
      have nonzero := AffinePort.pivot_some chosen
      have constant := all (AffinePort.flipped key (fun _ => false))
      rw [AffinePort.eval_flip,AffinePort.eval_zero,nonzero,Bool.xor_true] at constant
      have different : ∀ x : Bool, (!x) ≠ x := by decide
      exact False.elim (different _ constant)

private def fiberEquations (table : AffineSeamTable size) (observations : List (AffinePort size)) :
    List (AffinePort size) :=
  observations.map fun row => row.add (AffinePort.constant size (row.eval table.reference))

private theorem compiled_fiber {table final : AffineSeamTable size} {observations : List (AffinePort size)}
    (compiled : table.imposeAll (table.fiberEquations observations) = some final) (bits : Fin size → Bool) :
    final.realizable bits ↔
      table.realizable bits ∧ ∀ row ∈ observations, row.eval bits = row.eval table.reference := by
  have exactness := imposeAll_iff table (table.fiberEquations observations) bits
  have constraints : final.realizable bits ↔ table.realizable bits ∧
      ∀ eq ∈ table.fiberEquations observations, eq.eval bits = false := by simpa [compiled] using exactness
  have parity : ∀ a b : Bool, Bool.xor a b = false ↔ a = b := by decide
  rw [constraints]
  constructor
  · rintro ⟨feasible,fixes⟩
    refine ⟨feasible,fun row member => ?_⟩
    have equal := fixes _ (List.mem_map.mpr ⟨row,member,rfl⟩)
    simpa only [AffinePort.eval_add,AffinePort.eval_constant,parity] using equal
  · rintro ⟨feasible,fixes⟩
    refine ⟨feasible,?_⟩
    intro eq member
    obtain ⟨row,listed,rfl⟩ := List.mem_map.mp member
    simpa only [AffinePort.eval_add,AffinePort.eval_constant,parity] using fixes row listed

/-- Test determinacy by grounding just one affine fiber and inspecting the
    reduced target coefficients. The test uses only affine elimination. -/
def determines (table : AffineSeamTable size) (observations : List (AffinePort size))
    (target : AffinePort size) : Bool :=
  (table.imposeAll (table.fiberEquations observations)).elim false
    (fun final => (target.subst final.row).pivot.isNone)

theorem determines_iff (table : AffineSeamTable size) (observations : List (AffinePort size))
    (target : AffinePort size) :
    table.determines observations target = true ↔ table.Determines observations target := by
  have targetValue (final : AffineSeamTable size) (env bits : Fin size → Bool)
      (reads : final.reads env bits) : (target.subst final.row).eval env = target.eval bits := by
    rw [AffinePort.eval_subst,show (fun name => (final.row name).eval env) = bits from (funext reads).symm]
  have reference := reference_realizable table
  have fiber := determines_fiber table observations target reference
  unfold determines
  cases computed : table.imposeAll (table.fiberEquations observations) with
  | none =>
    have ready : ∀ eq ∈ table.fiberEquations observations, eq.eval table.reference = false := by
      intro eq member
      obtain ⟨row,_,rfl⟩ := List.mem_map.mp member
      simp
    obtain ⟨_,solved,_⟩ := (imposeAll_iff table _ _).mpr ⟨reference,ready⟩
    rw [computed] at solved
    contradiction
  | some final =>
    have base := (compiled_fiber computed table.reference).mpr ⟨reference,fun _ _ => rfl⟩
    obtain ⟨env,asReference⟩ := base
    have option : ∀ input : Option (Fin size), input.isNone = true ↔ input = none := by
      intro value
      cases value <;> simp
    simp only [Option.elim_some,option,constant_iff,fiber]
    constructor
    · intro constant bits allowed observes
      obtain ⟨values,reads⟩ := (compiled_fiber computed bits).mpr ⟨allowed,observes⟩
      exact (targetValue final values bits reads).symm.trans
        ((constant values).trans ((constant env).symm.trans (targetValue final env _ asReference)))
    · intro slice values
      let bits := fun port => (final.row port).eval values
      let origin := fun port => (final.row port).eval (fun _ => false)
      have a := (compiled_fiber computed bits).mp ⟨values,fun _ => rfl⟩
      have b := (compiled_fiber computed origin).mp ⟨fun _ => false,fun _ => rfl⟩
      have equality := (slice bits a.1 a.2).trans (slice origin b.1 b.2).symm
      have raw := (targetValue final values bits (fun _ => rfl)).trans
        (equality.trans (targetValue final (fun _ => false) origin (fun _ => rfl)).symm)
      simpa only [AffinePort.eval_zero] using raw

/-- Each assignment of the selected affine observations has a completion.
    This excludes both dependent rows and constant rows in a selected basis. -/
def IndependentlyAssignable (table : AffineSeamTable size) (selected : List (AffinePort size)) : Prop :=
  ∀ wanted : {row : AffinePort size // row ∈ selected} → Bool,
    ∃ values, table.realizable values ∧
      ∀ row member, row.eval values = wanted ⟨row,member⟩

private theorem independentlyAssignable_add (table : AffineSeamTable size)
    (selected : List (AffinePort size)) (target : AffinePort size)
    (free : ¬ table.Determines selected target) (previous : table.IndependentlyAssignable selected) :
    table.IndependentlyAssignable (target :: selected) := by
  intro wanted
  let restrict : {row : AffinePort size // row ∈ selected} → Bool :=
    fun row => wanted ⟨row.val,List.mem_cons_of_mem target row.property⟩
  obtain ⟨base,ready,old⟩ := previous restrict
  let goal := wanted ⟨target,List.mem_cons_self⟩
  have desired : ∃ values, table.realizable values ∧
      (∀ row ∈ selected, row.eval values = row.eval base) ∧ target.eval values = goal := by
    by_cases correct : target.eval base = goal
    · exact ⟨base,ready,fun _ _ => rfl,correct⟩
    · apply Classical.byContradiction
      intro none
      apply free
      apply (determines_fiber table selected target ready).mpr
      intro values known equal
      apply Classical.byContradiction
      intro differs
      have two : ∀ value base wanted : Bool, base ≠ wanted → value ≠ base → value = wanted := by decide
      have other : target.eval values = goal := two _ _ _ correct differs
      exact none ⟨values,known,equal,other⟩
  obtain ⟨values,allowed,same,new⟩ := desired
  refine ⟨values,allowed,?_⟩
  intro row member
  rcases List.mem_cons.mp member with rfl | inside
  · exact new
  · exact (same row inside).trans (old row inside)

private def extendProjectionBasis (table : AffineSeamTable size) (selected : List (AffinePort size)) :
    List (AffinePort size) → List (AffinePort size)
  | [] => selected
  | row :: rest =>
    if table.determines selected row then table.extendProjectionBasis selected rest
    else table.extendProjectionBasis (row :: selected) rest

private theorem extendProjectionBasis_exact (table : AffineSeamTable size) (selected remaining : List (AffinePort size))
    (free : table.IndependentlyAssignable selected) :
    let basis := table.extendProjectionBasis selected remaining
    table.IndependentlyAssignable basis ∧
      (∀ row ∈ selected ++ remaining, table.Determines basis row) ∧
      (∀ row ∈ basis, row ∈ selected ++ remaining) := by
  induction remaining generalizing selected with
  | nil =>
    refine ⟨free,?_,?_⟩
    · intro row belongs a b _ _ same
      exact same row (by simpa using belongs)
    · intro row member
      simpa using member
  | cons row rest ih =>
    cases redundant : table.determines selected row
    · have novel : ¬ table.Determines selected row := fun reads =>
        Bool.noConfusion (redundant.symm.trans ((determines_iff ..).mpr reads))
      have smaller := ih (row::selected) (independentlyAssignable_add table selected row novel free)
      simp only [extendProjectionBasis,redundant,Bool.false_eq_true,if_false]
      refine ⟨smaller.1,?_,?_⟩
      · intro target known
        apply smaller.2.1
        simp only [List.mem_append,List.mem_cons] at known ⊢
        rcases known with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · intro target belongs
        have used := smaller.2.2 target belongs
        simp only [List.mem_append,List.mem_cons] at used ⊢
        rcases used with (h | h) | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · have old := (determines_iff table selected row).mp redundant
      have smaller := ih selected free
      simp only [extendProjectionBasis,redundant,if_true]
      refine ⟨smaller.1,?_,?_⟩
      · intro target known
        rcases List.mem_append.mp known with before | after
        · exact smaller.2.1 target (List.mem_append_left _ before)
        · rcases List.mem_cons.mp after with rfl | inside
          · intro a b fitsA fitsB agrees
            apply old a b fitsA fitsB
            intro stored listed
            exact smaller.2.1 stored (List.mem_append_left _ listed) a b fitsA fitsB agrees
          · exact smaller.2.1 target (List.mem_append_right _ inside)
      · intro target belongs
        rcases List.mem_append.mp (smaller.2.2 target belongs) with before | after
        · exact List.mem_append_left _ before
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ after)

/-- Select independent observations sufficient to determine all requested
    affine observations, using only elimination on a reference fiber. -/
def projectionBasis (table : AffineSeamTable size) (observations : List (AffinePort size)) :
    List (AffinePort size) :=
  table.extendProjectionBasis [] observations

theorem projectionBasis_exact (table : AffineSeamTable size) (observations : List (AffinePort size)) :
    let basis := table.projectionBasis observations
    table.IndependentlyAssignable basis ∧
      (∀ row ∈ observations, table.Determines basis row) ∧
      (∀ row ∈ basis, row ∈ observations) := by
  have blank : table.IndependentlyAssignable [] := by
    intro wanted
    exact ⟨table.reference,reference_realizable table,fun _ member => False.elim (List.not_mem_nil member)⟩
  simpa only [projectionBasis,List.nil_append] using extendProjectionBasis_exact table [] observations blank

private theorem extendProjectionBasis_nodup (table : AffineSeamTable size)
    (selected remaining : List (AffinePort size)) (distinct : selected.Nodup) :
    (table.extendProjectionBasis selected remaining).Nodup := by
  induction remaining generalizing selected with
  | nil => exact distinct
  | cons target remaining ih =>
    cases redundant : table.determines selected target
    · have absent : target ∉ selected := by
        intro listed
        have already : table.Determines selected target := fun a b _ _ agrees => agrees target listed
        have reports := (determines_iff table selected target).mpr already
        rw [redundant] at reports
        contradiction
      simpa only [extendProjectionBasis,redundant,Bool.false_eq_true,if_false] using
        ih (target :: selected) (List.nodup_cons.mpr ⟨absent,distinct⟩)
    · simpa only [extendProjectionBasis,redundant,if_true] using ih selected distinct

theorem projectionBasis_nodup (table : AffineSeamTable size) (observations : List (AffinePort size)) :
    (table.projectionBasis observations).Nodup :=
  extendProjectionBasis_nodup table [] observations List.nodup_nil

private theorem extendProjectionBasis_length (table : AffineSeamTable size)
    (selected remaining : List (AffinePort size)) :
    (table.extendProjectionBasis selected remaining).length ≤ selected.length+remaining.length := by
  induction remaining generalizing selected with
  | nil => simp [extendProjectionBasis]
  | cons target remaining ih =>
    cases redundant : table.determines selected target
    · simp only [extendProjectionBasis,redundant,Bool.false_eq_true,if_false,List.length_cons]
      have bound := ih (target::selected)
      simp only [List.length_cons] at bound
      omega
    · simp only [extendProjectionBasis,redundant,if_true,List.length_cons]
      have bound := ih selected
      omega

theorem projectionBasis_length (table : AffineSeamTable size) (observations : List (AffinePort size)) :
    (table.projectionBasis observations).length ≤ observations.length := by
  simpa only [projectionBasis,List.length_nil,Nat.zero_add] using
    extendProjectionBasis_length table [] observations

/-- Independent coordinates survive projection-basis selection exactly
    once each. This identifies the split variables in the free-boundary case. -/
theorem initialCoordinateBasis_iff (observations : List (Fin size)) (name : Fin size) :
    AffinePort.coordinate name ∈ (initial size).projectionBasis (observations.map AffinePort.coordinate) ↔
      name ∈ observations := by
  let requested := observations.map AffinePort.coordinate
  let basis := (initial size).projectionBasis requested
  have includes := (projectionBasis_exact (initial size) requested)
  let pulse (port : Fin size) := decide (port = name)
  have read (bits : Fin size → Bool) : (initial size).realizable bits := by
    refine ⟨bits,?_⟩
    intro port
    simp [initial,row,AffinePort.eval_variable]
  have different (other : Fin size) (agrees : AffinePort.coordinate other = AffinePort.coordinate name) :
      other = name := by
    have hit := congrArg (fun row => AffinePort.eval row pulse) agrees
    simp only [AffinePort.eval_variable,pulse,decide_true,decide_eq_true_eq] at hit
    exact hit
  change AffinePort.coordinate name ∈ basis ↔ _
  constructor
  · intro present
    obtain ⟨other,listed,agrees⟩ := List.mem_map.mp (includes.2.2 _ present)
    exact different other agrees ▸ listed
  · intro wanted
    apply Classical.byContradiction
    intro hidden
    have forbids (row : AffinePort size) (listed : row ∈ basis) :
        row.eval (fun _ => false) = row.eval pulse := by
      obtain ⟨other,_,rfl⟩ := List.mem_map.mp (includes.2.2 _ listed)
      have away : other ≠ name := fun equal => hidden (equal ▸ listed)
      rw [AffinePort.eval_variable,AffinePort.eval_variable]
      simp [pulse,away]
    have same := includes.2.1 (AffinePort.coordinate name) (List.mem_map.mpr ⟨name,wanted,rfl⟩)
      _ _ (read (fun _ => false)) (read pulse) forbids
    rw [AffinePort.eval_variable,AffinePort.eval_variable] at same
    simp [pulse] at same

end AffineSeamTable

end CVLab
