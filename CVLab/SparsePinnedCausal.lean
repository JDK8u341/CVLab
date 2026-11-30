import CVLab.PinnedStencil
import CVLab.SparseCausalProgram

namespace CVLab

abbrev CausalPins := SpacetimeSite → Option Bool
abbrev CausalPinTable := Std.TreeMap SpacetimeSite (Option Bool)

def MatchesCausalPins (pins : CausalPins) (trace : Trace) : Prop :=
  ∀ site value, pins site = some value → trace site = value

/-- A deliberately unknown value is stored at a written site to shadow any
    boundary value that was associated with that site. -/
def runCausalPinCheck (rule : Rule) (boundary : CausalPins)
    (computed : CausalPinTable) (check : SpacetimeSite) : CausalPinTable :=
  computed.insert (causalOutput check)
    (pinnedPlaneValue rule (fun p => readCausalValues boundary computed (check.1,p)) check.2)

theorem runCausalPinCheck_sound {rule : Rule} (encoding : LocalPolynomialRule rule)
    (boundaryPins : CausalPins) (boundaryValues : Trace) (pins : CausalPinTable) (values : SparseCausalValues)
    (check : SpacetimeSite) (before : MatchesCausalPins (readCausalValues boundaryPins pins)
      (readCausalValues boundaryValues values)) :
    MatchesCausalPins (readCausalValues boundaryPins (runCausalPinCheck rule boundaryPins pins check))
      (readCausalValues boundaryValues (runCausalCheck encoding boundaryValues values check)) := by
  intro site value known
  unfold runCausalPinCheck at known
  rw [readCausalValues_insert] at known
  unfold runCausalCheck
  rw [readCausalValues_insert]
  by_cases written : site = causalOutput check
  · rw [if_pos written] at known ⊢
    let localPins (p : Point) := readCausalValues boundaryPins pins (check.1,p)
    let actual := layer (readCausalValues boundaryValues values) check.1
    have same : completePinnedConfig localPins actual = actual := by
      funext p
      cases choice : localPins p with
      | none => simp [completePinnedConfig,choice]
      | some v =>
        exact (show completePinnedConfig localPins actual p = v by simp [completePinnedConfig,choice]).trans
          (before (check.1,p) v choice).symm
    have output := (pinnedPlaneValue_iff rule localPins check.2 value).mp known actual
    rw [same] at output
    exact (encoding.sound actual check.2).trans output
  · rw [if_neg written] at known ⊢
    exact before site value known

private theorem foldCausalPins_sound {rule : Rule} (encoding : LocalPolynomialRule rule)
    (checks : List SpacetimeSite) (boundaryPins : CausalPins) (boundaryValues : Trace)
    (pins : CausalPinTable) (values : SparseCausalValues)
    (before : MatchesCausalPins (readCausalValues boundaryPins pins) (readCausalValues boundaryValues values)) :
    MatchesCausalPins (readCausalValues boundaryPins (checks.foldl (runCausalPinCheck rule boundaryPins) pins))
      (readCausalValues boundaryValues (checks.foldl (runCausalCheck encoding boundaryValues) values)) := by
  induction checks generalizing pins values with
  | nil => exact before
  | cons check tail ih =>
    exact ih _ _ (runCausalPinCheck_sound encoding boundaryPins boundaryValues pins values check before)

def sparseCausalPins (rule : Rule) (checks : List SpacetimeSite) (boundary : CausalPins) : CausalPins :=
  readCausalValues boundary ((sparseCausalSchedule checks).foldl (runCausalPinCheck rule boundary) ∅)

/-- Every propagated constant is valid for all completions of the boundary.
    The computation visits the same sparse schedule as the exact solver. -/
theorem sparseCausalPins_sound {rule : Rule} (encoding : LocalPolynomialRule rule)
    (checks : List SpacetimeSite) (boundaryPins : CausalPins) (boundaryValues : Trace)
    (initial : MatchesCausalPins boundaryPins boundaryValues) :
    MatchesCausalPins (sparseCausalPins rule checks boundaryPins) (sparseCausalTrace encoding checks boundaryValues) := by
  apply foldCausalPins_sound encoding (sparseCausalSchedule checks) _ _ ∅ ∅
  intro site value known
  simpa [readCausalValues,Std.TreeMap.getElem?_emptyc] using
    initial site value (by simpa [readCausalValues,Std.TreeMap.getElem?_emptyc] using known)

private def pinUpdate (rule : Rule) (previous : CausalPins) (check : SpacetimeSite) : CausalPins :=
  fun site => if site = causalOutput check then pinnedPlaneValue rule (fun p => previous (check.1,p)) check.2
    else previous site

private theorem pinUpdate_read (rule : Rule) (boundary : CausalPins) (computed : CausalPinTable)
    (check : SpacetimeSite) :
    readCausalValues boundary (runCausalPinCheck rule boundary computed check) =
      pinUpdate rule (readCausalValues boundary computed) check := by
  funext site
  exact readCausalValues_insert _ _ _ _ _

private def valueUpdate (rule : Rule) (previous : Trace) (check : SpacetimeSite) : Trace :=
  fun site => if site = causalOutput check then step rule (layer previous check.1) check.2 else previous site

private theorem valueUpdate_read {rule : Rule} (encoding : LocalPolynomialRule rule) (boundary : Trace)
    (computed : SparseCausalValues) (check : SpacetimeSite) :
    readCausalValues boundary (runCausalCheck encoding boundary computed check) =
      valueUpdate rule (readCausalValues boundary computed) check :=
  funext (readCausalValues_after encoding boundary computed check)

private def sharedInputSite : SpacetimeSite := (0,(0,-1))
private def sharedInputOutput : SpacetimeSite := (2,(0,0))

private def sharedInputChecks : List SpacetimeSite :=
  [(0,(-1,-1)),(0,(1,-1)),(1,(0,0))]

private def sharedInputPins : CausalPins := fun site =>
  if site = sharedInputSite then none
  else some ([(0,(0,-2)),(0,(0,0)),(1,(0,1)),(1,(1,1))].contains site)

private def sharedInputBoundary (value : Bool) : Trace := fun site =>
  if site = sharedInputSite then value else (sharedInputPins site).getD false

private theorem sharedInputSchedule : sparseCausalSchedule sharedInputChecks = sharedInputChecks :=
  sparseCausalSchedule_eq _ (by decide +kernel)

set_option maxRecDepth 55000 in
set_option maxHeartbeats 100000000 in
private theorem sharedInput_checks :
    sparseCausalPins life sharedInputChecks sharedInputPins sharedInputOutput = none ∧
    sparseCausalPins highLife sharedInputChecks sharedInputPins sharedInputOutput = none ∧
    ∀ v : Bool,
      sparseCausalTrace lifeLocalPolynomial sharedInputChecks (sharedInputBoundary v) sharedInputOutput = false ∧
      sparseCausalTrace highLifeLocalPolynomial sharedInputChecks (sharedInputBoundary v) sharedInputOutput = false := by
  simp only [sparseCausalPins,sparseCausalTrace,sharedInputSchedule]
  simp only [sharedInputChecks,List.foldl_cons,List.foldl_nil,pinUpdate_read,valueUpdate_read,readCausalValues_empty]
  decide +kernel

/-- Three checks suffice for a loss of precision. The first two checks copy
    the same unknown bit, so the third output is forced, although independent
    pins still describe both copies as unknown. -/
theorem sparseCausalPins_sharedInput_counterexample :
    ∃ (checks : List SpacetimeSite) (pins : CausalPins) (input output : SpacetimeSite),
      checks.length = 3 ∧ (∀ site, pins site = none ↔ site = input) ∧
      sparseCausalPins life checks pins output = none ∧ sparseCausalPins highLife checks pins output = none ∧
      ∀ boundary : Trace, MatchesCausalPins pins boundary →
        sparseCausalTrace lifeLocalPolynomial checks boundary output = false ∧
        sparseCausalTrace highLifeLocalPolynomial checks boundary output = false := by
  refine ⟨sharedInputChecks,sharedInputPins,sharedInputSite,sharedInputOutput,rfl,?_,
    sharedInput_checks.1,sharedInput_checks.2.1,?_⟩
  · intro site
    by_cases choice : site = sharedInputSite <;> simp [sharedInputPins,choice]
  · intro boundary agrees
    have canonical : boundary = sharedInputBoundary (boundary sharedInputSite) := by
      funext site
      by_cases query : site = sharedInputSite
      · simp [sharedInputBoundary,query]
      · have marked : sharedInputPins site =
            some ([(0,(0,-2)),(0,(0,0)),(1,(0,1)),(1,(1,1))].contains site) := by
          simp [sharedInputPins,query]
        simpa only [sharedInputBoundary,if_neg query,marked,Option.getD_some] using agrees site _ marked
    exact canonical.symm ▸ sharedInput_checks.2.2 (boundary sharedInputSite)

end CVLab
