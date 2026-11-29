import CVLab.SpacetimeFrames
import CVLab.Stack

namespace CVLab

abbrev Quadrant := Bool × Bool

def quadrant (p : Point) : Quadrant := (decide (p.1 < 0), decide (p.2 < 0))

def quadrantOwner (site : SpacetimeSite) : Option Quadrant := some (quadrant site.2)

def nearCut (coordinate : Int) : Prop := -2 ≤ coordinate ∧ coordinate ≤ 1

def quadrantCollar (p : Point) : Prop := nearCut p.1 ∨ nearCut p.2

theorem updateSupport_neighbor (t : Nat) (p d : Point) (member : d ∈ moore) :
    (t, add p d) ∈ updateSupport (t, p) := by
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨d, member, rfl⟩

theorem updateSupport_spatial {t : Nat} {p : Point} {site : SpacetimeSite}
    (member : site ∈ updateSupport (t, p)) : within 1 p site.2 := by
  simp only [updateSupport, List.mem_cons, List.mem_map] at member
  rcases member with rfl | rfl | ⟨d, found, rfl⟩
  · change within 1 p p
    omega
  · change within 1 p p
    omega
  · have bounds := moore_bounds found
    simp only [add]
    omega

private theorem opposite_sides (x : Int) (crosses : x = -1 ∨ x = 0) :
    decide (x + (-1) < 0) ≠ decide (x + 1 < 0) := by
  have negative : x + (-1) < 0 := by omega
  have nonnegative : ¬ x + 1 < 0 := by omega
  simp [negative, nonnegative]

theorem quadrant_external_iff (rule : Rule) (t : Nat) (p : Point) :
    (SpacetimeSystem rule).External quadrantOwner (t, p) ↔
      (p.1 = -1 ∨ p.1 = 0) ∨ (p.2 = -1 ∨ p.2 = 0) := by
  constructor
  · intro external
    apply Decidable.byContradiction
    intro separated
    apply external
    refine ⟨quadrant p, ?_⟩
    intro site membership
    have bounds := updateSupport_spatial membership
    change some (quadrant site.2) = some (quadrant p)
    apply congrArg some
    apply Prod.ext
    · have same : (site.2.1 < 0) ↔ (p.1 < 0) := by omega
      apply Bool.eq_iff_iff.mpr
      simpa only [quadrant, decide_eq_true_eq] using same
    · have same : (site.2.2 < 0) ↔ (p.2 < 0) := by omega
      apply Bool.eq_iff_iff.mpr
      simpa only [quadrant, decide_eq_true_eq] using same
  · rintro (horizontal | vertical) ⟨i, withinSlot⟩
    · have left := withinSlot (t, add p (-1, 0)) (updateSupport_neighbor t p _ (by decide))
      have right := withinSlot (t, add p (1, 0)) (updateSupport_neighbor t p _ (by decide))
      have both := congrArg Prod.fst (Option.some.inj (left.trans right.symm) :
        quadrant (add p (-1, 0)) = quadrant (add p (1, 0)))
      exact opposite_sides p.1 horizontal both
    · have up := withinSlot (t, add p (0, -1)) (updateSupport_neighbor t p _ (by decide))
      have down := withinSlot (t, add p (0, 1)) (updateSupport_neighbor t p _ (by decide))
      have both := congrArg Prod.snd (Option.some.inj (up.trans down.symm) :
        quadrant (add p (0, -1)) = quadrant (add p (0, 1)))
      exact opposite_sides p.2 vertical both

theorem quadrant_port_iff (rule : Rule) (i : Quadrant) (site : SpacetimeSite) :
    (SpacetimeSystem rule).Port (fun _ => True) quadrantOwner i site ↔
      quadrantOwner site = some i ∧ quadrantCollar site.2 := by
  rcases site with ⟨time, x, y⟩
  constructor
  · rintro ⟨chosen, ⟨t, p⟩, _, external, member⟩
    refine ⟨chosen, ?_⟩
    have bounds := updateSupport_spatial member
    rcases (quadrant_external_iff rule t p).mp external with onX | onY
    · left
      unfold nearCut
      omega
    · right
      unfold nearCut
      omega
  · rintro ⟨chosen, collar⟩
    refine ⟨chosen, ?_⟩
    rcases collar with onX | onY
    · let center := if x < 0 then (-1 : Int) else 0
      have seam : center = -1 ∨ center = 0 := by unfold center; split <;> simp_all
      have external := (quadrant_external_iff rule time (center, y)).mpr (Or.inl seam)
      refine ⟨(time, (center, y)), trivial, external, ?_⟩
      have sites : x = center - 1 ∨ x = center ∨ x = center + 1 := by
        unfold center
        change nearCut x at onX
        unfold nearCut at onX
        split <;> omega
      rcases sites with atLeft | atCenter | atRight
      · have member := updateSupport_neighbor time (center, y) (-1, 0) (by decide)
        simpa [add, atLeft, Int.sub_eq_add_neg] using member
      · change (time, (x, y)) ∈ updateSupport (time, (center, y))
        simp [updateSupport, atCenter]
      · have member := updateSupport_neighbor time (center, y) (1, 0) (by decide)
        simpa [add, atRight] using member
    · let center := if y < 0 then (-1 : Int) else 0
      have seam : center = -1 ∨ center = 0 := by unfold center; split <;> simp_all
      have external := (quadrant_external_iff rule time (x, center)).mpr (Or.inr seam)
      refine ⟨(time, (x, center)), trivial, external, ?_⟩
      have sites : y = center - 1 ∨ y = center ∨ y = center + 1 := by
        unfold center
        change nearCut y at onY
        unfold nearCut at onY
        split <;> omega
      rcases sites with atUp | atCenter | atDown
      · have member := updateSupport_neighbor time (x, center) (0, -1) (by decide)
        simpa [add, atUp, Int.sub_eq_add_neg] using member
      · change (time, (x, y)) ∈ updateSupport (time, (x, center))
        simp [updateSupport, atCenter]
      · have member := updateSupport_neighbor time (x, center) (0, 1) (by decide)
        simpa [add, atDown] using member

/-- Four independently certified traces fit the zero-background frame if their ports stay empty. -/
theorem quadrant_fill_valid (rule : Rule) (quiet : rule false 0 = false) (patch : Quadrant → Trace)
    (pieces : ∀ i, (SpacetimeSystem rule).ValidOn (fun _ => True) (patch i))
    (collar : ∀ i site, quadrantOwner site = some i → quadrantCollar site.2 → patch i site = false) :
    (SpacetimeSystem rule).ValidOn (fun _ => True)
      (ConstraintSystem.fill quadrantOwner (fun _ => false) patch) := by
  apply (SpacetimeSystem rule).fill_sound (fun _ => True) quadrantOwner (fun _ => false) patch
  · rintro ⟨t, p⟩ _ _
    change false = step rule emptyConfig p
    rw [step_empty rule quiet]
    rfl
  · intro i
    refine ⟨?_, fun check used _ => pieces i check used⟩
    intro site visible
    have ⟨owns, near⟩ := (quadrant_port_iff rule i site).mp visible
    exact collar i site owns near

end CVLab
