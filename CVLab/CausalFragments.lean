import CVLab.LocalPolynomialEvolution
import CVLab.SpacetimeFrames

namespace CVLab

def causalReads (check : SpacetimeSite) : List SpacetimeSite :=
  (check.1,check.2) :: moore.map fun offset => (check.1,add check.2 offset)

theorem causalReads_time {check site : SpacetimeSite} (listed : site ∈ causalReads check) :
    site.1 = check.1 := by
  rcases List.mem_cons.mp listed with center | neighbor
  · exact congrArg Prod.fst center
  · obtain ⟨offset,_,rfl⟩ := List.mem_map.mp neighbor
    rfl

def causalOutput (check : SpacetimeSite) : SpacetimeSite :=
  (check.1+1,check.2)

theorem updateSupport_causal (check : SpacetimeSite) :
    updateSupport check = causalOutput check :: causalReads check := rfl

def causalWritten (enabled : SpacetimeSite → Bool) : SpacetimeSite → Bool
  | (0,_) => false
  | (t+1,p) => enabled (t,p)

def CausalInput (enabled : SpacetimeSite → Bool) (site : SpacetimeSite) : Prop :=
  causalWritten enabled site = false ∧
    ∃ check, enabled check = true ∧ site ∈ causalReads check

private def causalLayer {rule : Rule} (encoding : LocalPolynomialRule rule)
    (enabled : SpacetimeSite → Bool) (boundary : Trace) : Nat → Config
  | 0 => fun p => boundary (0,p)
  | t+1 => fun p =>
    if enabled (t,p) then encoding.formula.eval (fun offset => causalLayer encoding enabled boundary t (add p offset))
    else boundary (t+1,p)

def causalTrace {rule : Rule} (encoding : LocalPolynomialRule rule)
    (enabled : SpacetimeSite → Bool) (boundary : Trace) : Trace :=
  fun site => causalLayer encoding enabled boundary site.1 site.2

theorem causalTrace_unwritten {rule : Rule} (encoding : LocalPolynomialRule rule)
    (enabled : SpacetimeSite → Bool) (boundary : Trace) (site : SpacetimeSite)
    (unwritten : causalWritten enabled site = false) :
    causalTrace encoding enabled boundary site = boundary site := by
  rcases site with ⟨t,p⟩
  cases t with
  | zero => rfl
  | succ t => simp [causalTrace,causalLayer,show enabled (t,p) = false from unwritten]

theorem causalTrace_valid {rule : Rule} (encoding : LocalPolynomialRule rule)
    (enabled : SpacetimeSite → Bool) (boundary : Trace) (check : SpacetimeSite)
    (active : enabled check = true) :
    (SpacetimeSystem rule).holds check (causalTrace encoding enabled boundary) := by
  rcases check with ⟨t,p⟩
  change causalTrace encoding enabled boundary (t+1,p) =
    step rule (layer (causalTrace encoding enabled boundary) t) p
  simp [causalTrace,causalLayer,active,encoding.sound]
  rfl

/-- An arbitrary mask of local update gates has a unique completion when its
    unwritten cells are prescribed. The induction uses only time ordering. -/
theorem causalTrace_iff {rule : Rule} (encoding : LocalPolynomialRule rule)
    (enabled : SpacetimeSite → Bool) (boundary trace : Trace) :
    trace = causalTrace encoding enabled boundary ↔
      (∀ site, causalWritten enabled site = false → trace site = boundary site) ∧
      (SpacetimeSystem rule).ValidOn (fun check => enabled check = true) trace := by
  constructor
  · rintro rfl
    exact ⟨causalTrace_unwritten encoding enabled boundary,causalTrace_valid encoding enabled boundary⟩
  · rintro ⟨outside,valid⟩
    have layers (t : Nat) : layer trace t = layer (causalTrace encoding enabled boundary) t := by
      induction t with
      | zero => funext p; exact outside (0,p) rfl
      | succ t previous =>
        funext p
        change trace (t+1,p) = causalTrace encoding enabled boundary (t+1,p)
        cases active : enabled (t,p)
        · exact (outside (t+1,p) active).trans (causalTrace_unwritten encoding enabled boundary (t+1,p) active).symm
        · have left := valid (t,p) active
          have right := causalTrace_valid encoding enabled boundary (t,p) active
          change trace (t+1,p) = step rule (layer trace t) p at left
          change causalTrace encoding enabled boundary (t+1,p) =
            step rule (layer (causalTrace encoding enabled boundary) t) p at right
          rw [left,previous,right]
    funext site
    exact congrFun (layers site.1) site.2

theorem step_agrees_causalReads (rule : Rule) (check : SpacetimeSite) {a b : Trace}
    (same : ∀ site ∈ causalReads check, a site = b site) :
    step rule (layer a check.1) check.2 = step rule (layer b check.1) check.2 := by
  have center := same (check.1,check.2) List.mem_cons_self
  have counts : neighborCount (layer a check.1) check.2 = neighborCount (layer b check.1) check.2 := by
    apply congrArg List.length
    apply List.filter_congr
    intro offset listed
    apply same
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨offset,listed,rfl⟩)
  unfold step
  have sameCenter : layer a check.1 check.2 = layer b check.1 check.2 := center
  rw [sameCenter,counts]

/-- Only unwritten sites read by a local gate can affect the fragment's
    computed outputs. Retaining these sites is a sufficient input interface. -/
theorem causalTrace_congr_inputs {rule : Rule} (encoding : LocalPolynomialRule rule)
    (enabled : SpacetimeSite → Bool) {a b : Trace}
    (same : ∀ site, CausalInput enabled site → a site = b site) :
    ∀ site, causalWritten enabled site = true →
      causalTrace encoding enabled a site = causalTrace encoding enabled b site := by
  have perTime (t : Nat) (p : Point) (written : causalWritten enabled (t,p) = true) :
      causalTrace encoding enabled a (t,p) = causalTrace encoding enabled b (t,p) := by
    induction t generalizing p with
    | zero => contradiction
    | succ t ih =>
      have left := causalTrace_valid encoding enabled a (t,p) written
      have right := causalTrace_valid encoding enabled b (t,p) written
      change causalTrace encoding enabled a (t+1,p) = step rule (layer (causalTrace encoding enabled a) t) p at left
      change causalTrace encoding enabled b (t+1,p) = step rule (layer (causalTrace encoding enabled b) t) p at right
      rw [left,right]
      apply step_agrees_causalReads rule (t,p)
      intro site listed
      cases isWritten : causalWritten enabled site
      · rw [causalTrace_unwritten encoding enabled a site isWritten,
          causalTrace_unwritten encoding enabled b site isWritten]
        exact same site ⟨isWritten,(t,p),written,listed⟩
      · have time := causalReads_time listed
        rcases site with ⟨s,q⟩
        change s = t at time
        subst s
        exact ih q isWritten
  rintro ⟨t,p⟩ written
  exact perTime t p written

/-- Sequential substitution through a causal cut. An earlier fragment may
    supply values to a later one, and each local rule is checked in its
    owning fragment. -/
theorem causalTrace_compose {rule : Rule} (encoding : LocalPolynomialRule rule)
    (first second : SpacetimeSite → Bool) (boundary : Trace)
    (separate : ∀ check, first check = true → second check = false)
    (past : ∀ site, CausalInput first site → causalWritten second site = false) :
    causalTrace encoding second (causalTrace encoding first boundary) =
      causalTrace encoding (fun check => first check || second check) boundary := by
  apply (causalTrace_iff encoding _ _ _).mpr
  have writtenUnion (site : SpacetimeSite) :
      causalWritten (fun check => first check || second check) site =
        (causalWritten first site || causalWritten second site) := by
    rcases site with ⟨t,p⟩
    cases t <;> rfl
  have ifFirst (site : SpacetimeSite) (writes : causalWritten first site = true) :
      causalWritten second site = false := by
    rcases site with ⟨t,p⟩
    cases t with
    | zero => contradiction
    | succ t => exact separate (t,p) writes
  constructor
  · intro site absent
    rw [writtenUnion,Bool.or_eq_false_iff] at absent
    rw [causalTrace_unwritten encoding second _ _ absent.2,causalTrace_unwritten encoding first _ _ absent.1]
  · intro check active
    change (first check || second check) = true at active
    rcases Bool.or_eq_true_iff.mp active with early | late
    · apply ((SpacetimeSystem rule).depends check _ (causalTrace encoding first boundary) ?_).mpr
        (causalTrace_valid encoding first boundary check early)
      intro site listed
      apply causalTrace_unwritten encoding second _ _
      change site ∈ updateSupport check at listed
      rw [updateSupport_causal] at listed
      rcases List.mem_cons.mp listed with rfl | reads
      · exact separate check early
      · cases writes : causalWritten first site
        · exact past site ⟨writes,check,early,reads⟩
        · exact ifFirst site writes
    · exact causalTrace_valid encoding second _ check late

/-- All slots of a causally ordered spacetime fragment share one unique
    completion, including slots whose local checks read each other's outputs
    at earlier times. Slot types and ownership require no enumeration. -/
theorem causalSlots_exact {Slot : Type} {rule : Rule} (encoding : LocalPolynomialRule rule)
    (owner : SpacetimeSite → Option Slot) (boundary trace : Trace) :
    trace = causalTrace encoding (fun check => (owner check).isSome) boundary ↔
      (∀ site, causalWritten (fun check => (owner check).isSome) site = false → trace site = boundary site) ∧
      ∀ slot check, owner check = some slot → (SpacetimeSystem rule).holds check trace := by
  rw [causalTrace_iff]
  apply and_congr_right
  intro _
  constructor
  · intro valid slot check owns
    exact valid check (by simp [owns])
  · intro valid check active
    cases owns : owner check with
    | none => simp [owns] at active
    | some slot => exact valid slot check owns

def replayCausalChecks {rule : Rule} (encoding : LocalPolynomialRule rule)
    (checks : List SpacetimeSite) (trace : Trace) : Bool :=
  checks.all fun check => trace (causalOutput check) ==
    encoding.formula.eval (fun offset => trace (check.1,add check.2 offset))

theorem replayCausalChecks_iff {rule : Rule} (encoding : LocalPolynomialRule rule)
    (checks : List SpacetimeSite) (trace : Trace) :
    replayCausalChecks encoding checks trace = true ↔
      (SpacetimeSystem rule).ValidOn (fun check => check ∈ checks) trace := by
  simp only [replayCausalChecks,List.all_eq_true,beq_iff_eq,ConstraintSystem.ValidOn]
  constructor
  · rintro valid ⟨t,p⟩ listed
    exact (valid (t,p) listed).trans (encoding.sound (layer trace t) p)
  · rintro valid ⟨t,p⟩ listed
    exact (valid (t,p) listed).trans (encoding.sound (layer trace t) p).symm

end CVLab
