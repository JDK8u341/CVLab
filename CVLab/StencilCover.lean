import CVLab.SeparatedTravel

namespace CVLab

variable {Index : Type}

def selectFrame (choose : Point → Index) (frames : Index → Config) : Config :=
  fun p => frames (choose p) p

private theorem selected_overlay_at {frames : Index → Config} {choose : Point → Index}
    {indices : List Index} {p : Point}
    (unique : ∀ q i, frames i q = true → choose q = i)
    (covers : ∀ i, frames i p = true → i ∈ indices) :
    selectFrame choose frames p = overlay (indices.map frames) p := by
  apply Bool.eq_iff_iff.mpr
  rw [overlay_live]
  constructor
  · intro alive
    exact ⟨frames (choose p),List.mem_map.mpr ⟨choose p,covers (choose p) alive,rfl⟩,alive⟩
  · rintro ⟨frame,member,alive⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    change frames (choose p) p = true
    rwa [unique p i alive]

private theorem must_read_live {rule : Rule} (quiet : rule false 0 = false) {frame : Config} {p : Point}
    (alive : step rule frame p = true) : ∃ q, within 1 p q ∧ frame q = true := by
  classical
  by_cases sees : ∃ q, within 1 p q ∧ frame q = true
  · exact sees
  · have agree : agreeWithin 1 p frame emptyConfig := fun q near =>
      Bool.eq_false_iff.mpr (fun lit => sees ⟨q,near,lit⟩)
    have dark := step_local rule agree
    rw [step_empty rule quiet] at dark
    rw [dark] at alive
    contradiction

/-- A finite cover of possible contributors turns an arbitrary selected
    layout into exact per-stencil tests. A template can change which
    coordinates belong to its support in the next frame. -/
theorem step_selected_iff (rule : Rule) (quiet : rule false 0 = false) (frames : Index → Config)
    (before after : Point → Index) (candidates : Point → List Index)
    (selectBefore : ∀ p i, frames i p = true → before p = i)
    (selectAfter : ∀ p i, step rule (frames i) p = true → after p = i)
    (covers : ∀ p q i, within 1 p q → frames i q = true → i ∈ candidates p) :
    step rule (selectFrame before frames) = selectFrame after (fun i => step rule (frames i)) ↔
      ∀ p, step rule (overlay ((candidates p).map frames)) p =
          overlay ((candidates p).map (fun i => step rule (frames i))) p := by
  have reads (p : Point) : step rule (selectFrame before frames) p =
      step rule (overlay ((candidates p).map frames)) p := by
    apply step_local
    intro q near
    exact selected_overlay_at selectBefore (fun i lit => covers p q i near lit)
  have writes (p : Point) : selectFrame after (fun i => step rule (frames i)) p =
      overlay ((candidates p).map (fun i => step rule (frames i))) p :=
    selected_overlay_at selectAfter (fun i alive => by
      obtain ⟨q,near,lit⟩ := must_read_live quiet alive
      exact covers p q i near lit)
  constructor
  · intro law p
    rw [← reads,law,writes]
  · intro law
    funext p
    rw [reads,writes,law]

end CVLab
