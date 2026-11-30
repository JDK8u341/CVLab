import CVLab.StencilLayout

namespace CVLab.StencilCompletion

/-- The five outside stencils each fix a distinct zero around the
    saturated center. All six requests are needed to reject the layout. -/
def sixRequests : List Request :=
  [((0,0),511),((-2,-2),0),((-2,1),16),((1,-2),64),((0,2),5),((2,0),33)]

theorem sixRequests_length : sixRequests.length = 6 := rfl

theorem sixRequests_rejected (high : Bool) : checkLayout high sixRequests = false := by
  cases high <;> decide +kernel

private def removeRequest (r : Request) : List Request :=
  sixRequests.filter (· != r)

private theorem all_deletions (high : Bool) :
    sixRequests.all (fun r => checkLayout high (removeRequest r)) = true := by
  cases high <;> decide +kernel

private theorem sixRequests_distinct : sixRequests.Nodup := by decide

theorem sixRequests_proper (high : Bool) (localRequests : List Request)
    (included : ∀ r ∈ localRequests, r ∈ sixRequests)
    (absent : ∃ r ∈ sixRequests, r ∉ localRequests) : checkLayout high localRequests = true := by
  obtain ⟨removed,shown,missing⟩ := absent
  obtain ⟨state,witness⟩ := (checkLayout_iff high _).mp (List.all_eq_true.mp (all_deletions high) _ shown)
  apply (checkLayout_iff high _).mpr
  refine ⟨state,fun r known => witness r ?_⟩
  apply List.mem_filter.mpr
  exact ⟨included r known,bne_iff_ne.mpr fun eq => missing (eq ▸ known)⟩

theorem sixRequests_small (high : Bool) (localRequests : List Request) (short : localRequests.length < 6)
    (included : ∀ r ∈ localRequests, r ∈ sixRequests) : checkLayout high localRequests = true := by
  apply sixRequests_proper high localRequests included
  apply Classical.byContradiction
  intro allIncluded
  have subset : ∀ r ∈ sixRequests, r ∈ localRequests := fun r known =>
    Classical.byContradiction fun missing => allIncluded ⟨r,known,missing⟩
  have tooLong := nodup_length_of_subset sixRequests localRequests sixRequests_distinct subset
  rw [sixRequests_length] at tooLong
  omega

/-- Six is the exact projection size for one-step contextual labels on
    finite planar layouts, for either rule. -/
theorem layout_arity_exact (high : Bool) (k : Nat) :
    (∀ requests : List Request,
      (∀ localRequests : List Request, localRequests.length ≤ k →
        (∀ r ∈ localRequests, r ∈ requests) → checkLayout high localRequests = true) →
      checkLayout high requests = true) ↔ 6 ≤ k := by
  constructor
  · intro exactness
    by_cases enough : 6 ≤ k
    · exact enough
    · have invalid := exactness sixRequests (fun near bound included =>
        sixRequests_small high near (by omega) included)
      rw [sixRequests_rejected] at invalid
      cases invalid
  · intro enough requests fits
    exact (layout_six_iff high requests).mpr
      (fun nearby bound included => fits nearby (Nat.le_trans bound enough) included)

private def firstLayer : List Request := [((1,1),0)]
private def secondLayer : List Request := [((0,0),1)]
private def witnesses : List Point := [(-2,-2),(0,-2),(-2,0)]

private def observe (high : Bool) (state : Config) : Mask :=
  representative high (readMask (0,0) (step (if high then highLife else life) state))

set_option maxRecDepth 16000 in
private theorem twoLayer_readouts (high : Bool) :
    representative high (readMask (1,1) (finitePattern witnesses)) = 0 ∧
      observe high (finitePattern witnesses) = 1 ∧
      observe high (largestState high firstLayer) = 80 := by
  cases high <;> decide +kernel

/-- The maximal configuration selected for one layer can fail the next
    layer even when the combined requirements have a three-cell witness. -/
theorem maximal_state_fails_over_time (high : Bool) :
    let r := if high then highLife else life
    Fits high firstLayer (largestState high firstLayer) ∧
      (∃ cells : List Point, cells.length = 3 ∧
        Fits high firstLayer (finitePattern cells) ∧ Fits high secondLayer (step r (finitePattern cells))) ∧
      ¬ Fits high secondLayer (step r (largestState high firstLayer)) := by
  obtain ⟨start,after,maximal⟩ := twoLayer_readouts high
  have firstOK : checkLayout high firstLayer = true := by cases high <;> decide +kernel
  refine ⟨fun atSite listed => beq_iff_eq.mp (List.all_eq_true.mp firstOK atSite listed),
    ⟨witnesses,rfl,?_,?_⟩,?_⟩
  · intro entry listed
    rw [List.mem_singleton.mp listed]
    exact start
  · intro entry listed
    rw [List.mem_singleton.mp listed]
    exact after
  · intro full
    have bad := full ((0,0),1) (by simp [secondLayer])
    change observe high (largestState high firstLayer) = 1 at bad
    rw [maximal] at bad
    exact (by decide : (80 : Mask) ≠ 1) bad

end CVLab.StencilCompletion
