import CVLab.SpacetimeFrames
import CVLab.Stack

namespace CVLab

private def isolatedCells (left : Bool) : List Point :=
  if left then [(-1, 0)] else [(0, 0), (1, 0)]

private def isolatedTrace (left : Bool) : Trace :=
  fun (t, p) => if t = 0 then finitePattern (isolatedCells left) p else false

private def separatingOwner (site : SpacetimeSite) : Option Bool := some (decide (site.2.1 < 0))

private theorem isolated_dies (left : Bool) : step life (finitePattern (isolatedCells left)) = emptyConfig := by
  cases left with
  | false =>
    exact certify_step life (by decide) (0, 0) 2 1 [(0, 0), (1, 0)] []
      (by decide) (by decide) (by decide +kernel)
  | true =>
    exact certify_step life (by decide) (-1, 0) 1 1 [(-1, 0)] []
      (by decide) (by decide) (by decide +kernel)

private theorem isolated_valid (left : Bool) :
    (SpacetimeSystem life).ValidOn (fun _ => True) (isolatedTrace left) := by
  rintro ⟨t, p⟩ _
  have neverLive (s : Nat) : layer (isolatedTrace left) (s + 1) = emptyConfig := by
    funext point
    simp [layer, isolatedTrace, emptyConfig]
  change layer (isolatedTrace left) (t + 1) p = step life (layer (isolatedTrace left) t) p
  rw [neverLive]
  cases t with
  | zero =>
    rw [show layer (isolatedTrace left) 0 = finitePattern (isolatedCells left) by rfl, isolated_dies]
  | succ t => rw [neverLive, step_empty life (by decide)]

private theorem combined_birth : ¬ (SpacetimeSystem life).holds (0, (0, 1))
    (ConstraintSystem.fill separatingOwner (fun _ => false) isolatedTrace) := by
  change ¬ (false : Bool) = true
  decide

/-- Even valid infinite traces can violate an update once their half-planes are combined. -/
theorem internal_checks_do_not_suffice :
    ∃ (owner : SpacetimeSite → Option Bool) (background : Trace) (patch : Bool → Trace),
      (∀ i, (SpacetimeSystem life).ValidOn (fun _ => True) (patch i)) ∧
      (SpacetimeSystem life).Ready (fun _ => True) owner background ∧
      ¬ (SpacetimeSystem life).ValidOn (fun _ => True) (ConstraintSystem.fill owner background patch) := by
  refine ⟨separatingOwner, fun _ => false, isolatedTrace, isolated_valid, ?_, ?_⟩
  · rintro ⟨t,p⟩ _ _
    change false = step life emptyConfig p
    rw [step_empty life (by decide)]
    rfl
  · exact fun alleged => combined_birth (alleged (0, (0, 1)) trivial)

/-- Each of the three selected input cells is essential for this cross-boundary birth. -/
theorem seam_birth_requires_all_three (a b c : Bool) :
    step life (fun p => (a && p == (-1, 0)) || (b && p == (0, 0)) || (c && p == (1, 0))) (0, 1)
      = (a && b && c) :=
  (by decide : ∀ a b c : Bool,
    step life (fun p => (a && p == (-1, 0)) || (b && p == (0, 0)) || (c && p == (1, 0))) (0, 1)
      = (a && b && c)) a b c

end CVLab
