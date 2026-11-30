import CVLab.CausalSynthesis
import CVLab.PolynomialCone

namespace CVLab

/-- The coordinates of one Moore light-cone cross section. -/
def coneSquare (center : Point) (radius : Nat) : List Point :=
  (List.finRange (2*radius+1)).flatMap fun x =>
    (List.finRange (2*radius+1)).map fun y => rectPoint (center.1-radius,center.2-radius) x y

theorem mem_coneSquare {center site : Point} {radius : Nat} :
    site ∈ coneSquare center radius ↔ within radius center site := by
  simp only [coneSquare,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨x,_,y,_,rfl⟩
    have hx := x.isLt
    have hy := y.isLt
    simp only [rectPoint,Prod.fst,Prod.snd]
    omega
  · intro near
    have inside : inRect (center.1-radius,center.2-radius) (2*radius+1) (2*radius+1) site := by
      omega
    obtain ⟨x,y,location⟩ := represented_in_rect inside
    exact ⟨x,List.mem_ofFn.mpr ⟨x,rfl⟩,y,List.mem_ofFn.mpr ⟨y,rfl⟩,location⟩

theorem length_coneSquare (center : Point) (radius : Nat) :
    (coneSquare center radius).length = (2*radius+1)^2 := by
  simp [coneSquare,List.length_flatMap,List.map_const',Nat.pow_two]

private def coneChecksFor (target : SpacetimeSite) : List SpacetimeSite :=
  (List.range target.1).flatMap fun radius =>
    (coneSquare target.2 radius).map fun site => (target.1-(radius+1),site)

private theorem mem_coneChecksFor {target check : SpacetimeSite} :
    check ∈ coneChecksFor target ↔ check.1 < target.1 ∧ within (target.1-(check.1+1)) target.2 check.2 := by
  simp only [coneChecksFor,List.mem_flatMap,List.mem_range,List.mem_map,mem_coneSquare]
  constructor
  · rintro ⟨radius,bound,site,near,rfl⟩
    simp only [Prod.fst,Prod.snd]
    exact ⟨by omega,by simpa only [show target.1-(target.1-(radius+1)+1) = radius by omega] using near⟩
  · rintro ⟨past,near⟩
    refine ⟨target.1-(check.1+1),by omega,check.2,near,?_⟩
    apply Prod.ext
    · simp only [Prod.fst]
      omega
    · rfl

private theorem length_coneChecksFor (target : SpacetimeSite) :
    (coneChecksFor target).length = polynomialConeUpdates target.1 := by
  rcases target with ⟨time,center⟩
  induction time with
  | zero => rfl
  | succ time ih =>
    simp only [coneChecksFor,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_flatMap,List.length_append,List.length_map,length_coneSquare,
      polynomialConeUpdates,Prod.fst,Prod.snd] at ih ⊢
    simpa only [List.length_map,length_coneSquare] using congrArg (· + (2*time+1)^2) ih

/-- Check every proper ancestor of the requested readouts. Duplicate
    checks across cones can be shared by the existing sparse scheduler. -/
def planarObservationChecks (targets : List SpacetimeSite) : List SpacetimeSite :=
  targets.flatMap coneChecksFor

theorem mem_planarObservationChecks (targets : List SpacetimeSite) (check : SpacetimeSite) :
    check ∈ planarObservationChecks targets ↔ ∃ target ∈ targets,
      check.1 < target.1 ∧ within (target.1-(check.1+1)) target.2 check.2 := by
  simp only [planarObservationChecks,List.mem_flatMap,mem_coneChecksFor]

theorem length_planarObservationChecks (targets : List SpacetimeSite) :
    (planarObservationChecks targets).length = (targets.map fun target => polynomialConeUpdates target.1).sum := by
  induction targets with
  | nil => rfl
  | cons goal tail ih =>
    simp only [planarObservationChecks,List.flatMap_cons,List.length_append,length_coneChecksFor,
      List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

def distinctPlanarChecks (targets : List SpacetimeSite) : List SpacetimeSite :=
  (Std.TreeSet.ofList (planarObservationChecks targets)).toList

theorem mem_distinctPlanarChecks {targets : List SpacetimeSite} {check : SpacetimeSite} :
    check ∈ distinctPlanarChecks targets ↔ check ∈ planarObservationChecks targets := by
  simp [distinctPlanarChecks,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem]

theorem length_distinctPlanarChecks_le (targets : List SpacetimeSite) :
    (distinctPlanarChecks targets).length ≤ (targets.map fun target => polynomialConeUpdates target.1).sum := by
  rw [distinctPlanarChecks,Std.TreeSet.length_toList,← length_planarObservationChecks]
  exact Std.TreeSet.size_ofList_le

/-- Any trace satisfying the cone stencil checks agrees on the readout
    with the actual full-plane evolution of its initial layer. -/
theorem planarObservation_sound (rule : Rule) (targets : List SpacetimeSite) (trace : Trace)
    (valid : (SpacetimeSystem rule).ValidOn (fun check => check ∈ planarObservationChecks targets) trace)
    (target : SpacetimeSite) (observed : target ∈ targets) :
    trace target = evolve rule target.1 (layer trace 0) target.2 := by
  have perLayer (time : Nat) (point : Point) (earlier : time ≤ target.1)
      (near : within (target.1-time) target.2 point) :
      trace (time,point) = evolve rule time (layer trace 0) point := by
    induction time generalizing point with
    | zero => rfl
    | succ time ih =>
      have belongs : (time,point) ∈ coneChecksFor target := mem_coneChecksFor.mpr ⟨by omega,near⟩
      have update := valid (time,point) (List.mem_flatMap.mpr ⟨target,observed,belongs⟩)
      change trace (time+1,point) = step rule (layer trace time) point at update
      rw [update]
      apply step_local rule
      intro site neighbor
      apply ih site (by omega)
      omega
  have result := perLayer target.1 target.2 (Nat.le_refl _) (by omega)
  exact result

def planarTrace (rule : Rule) (input : Config) : Trace :=
  fun cell => evolve rule cell.1 input cell.2

/-- Keeping all finite ancestors makes local satisfiability equivalent
    to a full-plane initial-value solution for any polynomial condition. -/
theorem planarObservationSynthesis_iff (rule : Rule) (condition : BooleanPolynomial SpacetimeSite) :
    (∃ input : Config, condition.eval (planarTrace rule input) = true) ↔
      ∃ trace, (SpacetimeSystem rule).ValidOn
        (fun check => check ∈ planarObservationChecks condition.variables) trace ∧ condition.eval trace = true := by
  constructor
  · rintro ⟨input,passes⟩
    exact ⟨planarTrace rule input,fun ⟨_,_⟩ _ => rfl,passes⟩
  · rintro ⟨trace,valid,passes⟩
    refine ⟨layer trace 0,?_⟩
    rw [show condition.eval (planarTrace rule (layer trace 0)) = condition.eval trace by
      apply BooleanPolynomial.eval_congr
      intro cell read
      exact (planarObservation_sound rule condition.variables trace valid cell read).symm]
    exact passes

/-- Execute one update per distinct ancestor with the existing sparse
    scheduler. All observations read from the supplied time-zero layer. -/
@[nospecialize] def evaluatePlanarCondition {rule : Rule} (encoding : LocalPolynomialRule rule)
    (condition : BooleanPolynomial SpacetimeSite) (initial : Config) : Bool :=
  let checks := distinctPlanarChecks condition.variables
  condition.eval (sparseCausalObserve encoding checks condition.variables
    (fun cell => if cell.1 = 0 then initial cell.2 else false))

theorem evaluatePlanarCondition_exact {rule : Rule} (encoding : LocalPolynomialRule rule)
    (condition : BooleanPolynomial SpacetimeSite) (initial : Config) :
    evaluatePlanarCondition encoding condition initial = condition.eval (planarTrace rule initial) := by
  let checks := distinctPlanarChecks condition.variables
  let boundary : Trace := fun cell => if cell.1 = 0 then initial cell.2 else false
  let trace := sparseCausalTrace encoding checks boundary
  have valid : (SpacetimeSystem rule).ValidOn
      (fun check => check ∈ planarObservationChecks condition.variables) trace := by
    intro check listed
    change (SpacetimeSystem rule).holds check (sparseCausalTrace encoding checks boundary)
    rw [sparseCausalTrace_sound]
    exact causalTrace_valid encoding checks.contains boundary check
      (List.contains_iff_mem.mpr (mem_distinctPlanarChecks.mpr listed))
  have base : layer trace 0 = initial := by
    funext point
    change sparseCausalTrace encoding checks boundary (0,point) = initial point
    rw [sparseCausalTrace_sound,causalTrace_unwritten _ _ _ _ rfl]
    rfl
  apply BooleanPolynomial.eval_congr
  intro cell listed
  have exactCell := planarObservation_sound rule condition.variables trace valid cell listed
  rw [base] at exactCell
  exact (sparseCausalObserve_sound encoding checks condition.variables boundary cell listed).trans exactCell

/-- The spatial interface at an intermediate time for a finite family
    of later observations. Earlier observations belong to the prefix. -/
def planarCutFrontier (cut : Nat) (targets : List SpacetimeSite) : List Point :=
  targets.flatMap fun site => if cut ≤ site.1 then coneSquare site.2 (site.1-cut) else []

theorem mem_planarCutFrontier {cut : Nat} {targets : List SpacetimeSite} {point : Point} :
    point ∈ planarCutFrontier cut targets ↔
      ∃ target ∈ targets, cut ≤ target.1 ∧ within (target.1-cut) target.2 point := by
  simp only [planarCutFrontier,List.mem_flatMap]
  apply exists_congr
  intro target
  by_cases future : cut ≤ target.1 <;> simp [future,mem_coneSquare]

theorem length_planarCutFrontier (cut : Nat) (targets : List SpacetimeSite) :
    (planarCutFrontier cut targets).length =
      (targets.map fun site => if cut ≤ site.1 then (2*(site.1-cut)+1)^2 else 0).sum := by
  rw [planarCutFrontier,List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro site _
  by_cases future : cut ≤ site.1 <;> simp [future,length_coneSquare]

private theorem within_compose_iff (center point : Point) (first second : Nat) :
    within (first+second) center point ↔
      ∃ middle, within first center middle ∧ within second middle point := by
  constructor
  · intro near
    let middle : Point :=
      (max (center.1 - first) (point.1 - second),max (center.2 - first) (point.2 - second))
    refine ⟨middle,?_⟩
    change (center.1 - ↑first ≤ max _ _ ∧ max _ _ ≤ center.1 + ↑first ∧
      center.2 - ↑first ≤ max _ _ ∧ max _ _ ≤ center.2 + ↑first) ∧
      (max _ _ - ↑second ≤ point.1 ∧ point.1 ≤ max _ _ + ↑second ∧
        max _ _ - ↑second ≤ point.2 ∧ point.2 ≤ max _ _ + ↑second)
    simp only [Int.max_def]
    split <;> split <;> omega
  · rintro ⟨middle,inside,outer⟩
    omega

/-- Pulling a frontier through two consecutive cuts gives precisely
    the frontier for the full interval, as a set of physical cells. -/
theorem planarCutFrontier_nested (first middle : Nat) (order : first ≤ middle)
    (targets : List SpacetimeSite) (future : ∀ target ∈ targets, middle ≤ target.1)
    (point : Point) :
    point ∈ planarCutFrontier first ((planarCutFrontier middle targets).map fun port => (middle,port)) ↔
      point ∈ planarCutFrontier first targets := by
  simp only [mem_planarCutFrontier,List.mem_map]
  constructor
  · rintro ⟨atMiddle,⟨port,⟨target,listed,late,near⟩,rfl⟩,_,reaches⟩
    have total : target.1-first = (target.1-middle)+(middle-first) := by omega
    exact ⟨target,listed,by omega,total ▸ (within_compose_iff _ _ _ _).mpr ⟨port,near,reaches⟩⟩
  · rintro ⟨target,listed,_,near⟩
    have late := future target listed
    have total : target.1-first = (target.1-middle)+(middle-first) := by omega
    rw [total] at near
    obtain ⟨port,firstStep,lastStep⟩ := (within_compose_iff _ _ _ _).mp near
    exact ⟨(middle,port),⟨port,⟨target,listed,late,firstStep⟩,rfl⟩,order,lastStep⟩

abbrev PlanarCutBoundary (cut : Nat) (targets : List SpacetimeSite) :=
  {point : Point // point ∈ planarCutFrontier cut targets} → Bool

def extendPlanarCutBoundary {cut : Nat} {targets : List SpacetimeSite}
    (ports : PlanarCutBoundary cut targets) : Config :=
  fun point => if listed : point ∈ planarCutFrontier cut targets then ports ⟨point,listed⟩ else false

def readPlanarCut (rule : Rule) (cut : Nat) (targets : List SpacetimeSite) (initial : Config) :
    PlanarCutBoundary cut targets :=
  fun point => evolve rule cut initial point.val

/-- The transfer from one typed cut to the next evaluates only the
    needed outputs. The exterior of the supplied interface is irrelevant. -/
def advancePlanarCut (rule : Rule) (first next : Nat) (targets : List SpacetimeSite)
    (ports : PlanarCutBoundary first targets) : PlanarCutBoundary next targets :=
  fun point => evolve rule (next-first) (extendPlanarCutBoundary ports) point.val

theorem advancePlanarCut_reads (rule : Rule) (first next : Nat) (order : first ≤ next)
    (targets : List SpacetimeSite) (initial : Config) :
    advancePlanarCut rule first next targets (readPlanarCut rule first targets initial) =
      readPlanarCut rule next targets initial := by
  funext point
  obtain ⟨target,present,future,near⟩ := mem_planarCutFrontier.mp point.property
  have time : next = first + (next-first) := by omega
  have steps := congrFun (evolve_add rule first (next-first) initial) point.val
  rw [← time] at steps
  change evolve rule (next-first) _ point.val = evolve rule next initial point.val
  rw [steps]
  apply evolve_local rule (next-first)
  intro site reach
  have member : site ∈ planarCutFrontier first targets :=
    mem_planarCutFrontier.mpr ⟨target,present,by omega,by omega⟩
  exact dif_pos member

/-- Flatten any two successive transfers, including transfers applied
    to arbitrary values on the first frontier. -/
theorem advancePlanarCut_assoc (rule : Rule) (first middle next : Nat)
    (order : first ≤ middle) (after : middle ≤ next) (targets : List SpacetimeSite)
    (ports : PlanarCutBoundary first targets) :
    advancePlanarCut rule middle next targets (advancePlanarCut rule first middle targets ports) =
      advancePlanarCut rule first next targets ports := by
  let initial := extendPlanarCutBoundary ports
  funext point
  obtain ⟨target,present,future,near⟩ := mem_planarCutFrontier.mp point.property
  change evolve rule (next-middle)
      (extendPlanarCutBoundary (advancePlanarCut rule first middle targets ports)) point.val =
    evolve rule (next-first) initial point.val
  have duration : next-first = (middle-first)+(next-middle) := by omega
  rw [duration,evolve_add]
  apply evolve_local rule (next-middle)
  intro site reach
  have member : site ∈ planarCutFrontier middle targets :=
    mem_planarCutFrontier.mpr ⟨target,present,by omega,by omega⟩
  exact dif_pos member

def evaluateAfterCut (rule : Rule) (cut : Nat) (condition : BooleanPolynomial SpacetimeSite)
    (ports : PlanarCutBoundary cut condition.variables) : Bool :=
  condition.eval (fun site => evolve rule (site.1-cut) (extendPlanarCutBoundary ports) site.2)

theorem evaluateAfterCut_exact (rule : Rule) (cut : Nat) (condition : BooleanPolynomial SpacetimeSite)
    (future : ∀ target ∈ condition.variables, cut ≤ target.1) (initial : Config) :
    evaluateAfterCut rule cut condition (readPlanarCut rule cut condition.variables initial) =
      condition.eval (planarTrace rule initial) := by
  apply BooleanPolynomial.eval_congr
  intro target observed
  have late := future target observed
  have splitTime : target.1 = cut + (target.1-cut) := by omega
  change evolve rule (target.1-cut) (extendPlanarCutBoundary (readPlanarCut rule cut condition.variables initial))
    target.2 = evolve rule target.1 initial target.2
  have later := evolve_add rule cut (target.1-cut) initial
  rw [← splitTime] at later
  rw [later]
  apply evolve_local rule (target.1-cut)
  intro point near
  have member : point ∈ planarCutFrontier cut condition.variables :=
    mem_planarCutFrontier.mpr ⟨target,observed,late,near⟩
  exact dif_pos member

/-- For a fixed suffix, the full agreement interface can be projected
    further precisely when the suffix factors through the proposed cells. -/
def SufficientCut (rule : Rule) (targets : List SpacetimeSite) (cells : Point → Prop) : Prop :=
  ∀ first second : Config, (∀ point, cells point → first point = second point) →
    ∀ target ∈ targets, evolve rule target.1 first target.2 = evolve rule target.1 second target.2

theorem sufficientCut_frontier (rule : Rule) (targets : List SpacetimeSite) :
    SufficientCut rule targets (· ∈ planarCutFrontier 0 targets) := by
  intro first second agrees target member
  apply evolve_local rule target.1
  intro point near
  apply agrees
  exact mem_planarCutFrontier.mpr ⟨target,member,Nat.zero_le _,by simpa using near⟩

/-- Temporal substitution may project the entire prefix to a finite
    interface, provided its realizability relation is retained. -/
theorem planarCutSynthesis_iff (rule : Rule) (cut : Nat) (prefixCondition : Config → Prop)
    (suffix : BooleanPolynomial SpacetimeSite) (future : ∀ target ∈ suffix.variables, cut ≤ target.1) :
    (∃ initial : Config, prefixCondition initial ∧ suffix.eval (planarTrace rule initial) = true) ↔
      ∃ boundary : PlanarCutBoundary cut suffix.variables,
        (∃ initial : Config, prefixCondition initial ∧ readPlanarCut rule cut suffix.variables initial = boundary) ∧
          evaluateAfterCut rule cut suffix boundary = true := by
  constructor
  · rintro ⟨initial,fits,accepts⟩
    exact ⟨readPlanarCut rule cut suffix.variables initial,⟨initial,fits,rfl⟩,
      (evaluateAfterCut_exact rule cut suffix future initial).trans accepts⟩
  · rintro ⟨_,⟨initial,fits,rfl⟩,accepts⟩
    exact ⟨initial,fits,(evaluateAfterCut_exact rule cut suffix future initial).symm.trans accepts⟩

theorem planarSparseSynthesis_iff {rule : Rule} (encoding : LocalPolynomialRule rule)
    (condition : BooleanPolynomial SpacetimeSite) :
    (∃ initial : Config, condition.eval (planarTrace rule initial) = true) ↔
      ∃ ports : PlanarCutBoundary 0 condition.variables,
        evaluatePlanarCondition encoding condition (extendPlanarCutBoundary ports) = true := by
  simp only [evaluatePlanarCondition_exact]
  constructor
  · rintro ⟨initial,passed⟩
    refine ⟨readPlanarCut rule 0 condition.variables initial,?_⟩
    exact (evaluateAfterCut_exact rule 0 condition (fun _ _ => Nat.zero_le _) initial).trans passed
  · rintro ⟨ports,passed⟩
    exact ⟨extendPlanarCutBoundary ports,passed⟩

end CVLab
