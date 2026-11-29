import CVLab.Examples
import CVLab.QuadrantExamples

namespace CVLab

def overlayTrace (a b : Trace) : Trace := fun site => a site || b site

/-- Overlay of valid trajectories with at most one live contributor in each full update stencil. -/
theorem overlayTrace_valid (rule : Rule) (a b : Trace)
    (validA : (SpacetimeSystem rule).ValidOn (fun _ => True) a)
    (validB : (SpacetimeSystem rule).ValidOn (fun _ => True) b)
    (separated : ∀ k, (∀ s ∈ updateSupport k, a s = false) ∨ (∀ s ∈ updateSupport k, b s = false)) :
    (SpacetimeSystem rule).ValidOn (fun _ => True) (overlayTrace a b) := by
  intro check enabled
  rcases separated check with leftEmpty | rightEmpty
  · apply ((SpacetimeSystem rule).depends check _ b ?_).mpr (validB check enabled)
    intro site member
    simp [overlayTrace, leftEmpty site member]
  · apply ((SpacetimeSystem rule).depends check _ a ?_).mpr (validA check enabled)
    intro site member
    simp [overlayTrace, rightEmpty site member]

def crossingGlider : Trace := fun (t, p) =>
  evolve life t (shift (-4, -4) (finitePattern glider0)) p

private theorem crossingGlider_valid : (SpacetimeSystem life).ValidOn (fun _ => True) crossingGlider := by
  rintro ⟨t,p⟩ _
  rfl

private theorem glider_cycles (n : Nat) :
    evolve life (4 * n) (finitePattern glider0) = shift ((n : Int), (n : Int)) (finitePattern glider0) := by
  induction n with
  | zero =>
    funext ⟨x,y⟩
    simp [evolve, shift, sub]
  | succ n ih =>
    have four : evolve life 4 (finitePattern glider0) = shift (1,1) (finitePattern glider0) := glider_returns
    rw [Nat.mul_succ, evolve_add, ih, evolve_shift, four, ← shift_add]
    rfl

theorem crossingGlider_phase (t : Nat) : layer crossingGlider t =
    shift (add (-4, -4) (((t/4 : Nat) : Int), ((t/4 : Nat) : Int)))
      (evolve life (t % 4) (finitePattern glider0)) := by
  have time : t = 4 * (t / 4) + t % 4 := by omega
  change evolve life t (shift (-4, -4) (finitePattern glider0)) = _
  rw [evolve_shift]
  have split : evolve life t (finitePattern glider0) =
      shift (((t/4 : Nat) : Int), ((t/4 : Nat) : Int)) (evolve life (t % 4) (finitePattern glider0)) := calc
    _ = evolve life (4 * (t / 4) + t % 4) (finitePattern glider0) :=
      congrArg (fun n => evolve life n (finitePattern glider0)) time
    _ = _ := by rw [evolve_add, glider_cycles, evolve_shift]
  rw [split, ← shift_add]

private theorem diag_of_cells (cells : List Point)
    (bounded : cells.all (fun p => decide (-2 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 1)) = true)
    (p : Point) (alive : finitePattern cells p = true) : -2 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 1 :=
  of_decide_eq_true (List.all_eq_true.mp bounded p (List.contains_iff_mem.mp alive))

private theorem glider_phase_diag (n : Nat) (valid : n < 4) (p : Point)
    (alive : evolve life n (finitePattern glider0) p = true) : -2 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 1 := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact diag_of_cells glider0 (by decide) p alive
  · simp only [evolve, gliderStep0] at alive
    exact diag_of_cells glider1 (by decide) p alive
  · simp only [evolve, gliderStep0, gliderStep1] at alive
    exact diag_of_cells glider2 (by decide) p alive
  · simp only [evolve, gliderStep0, gliderStep1, gliderStep2] at alive
    exact diag_of_cells glider3 (by decide) p alive

theorem crossingGlider_diag (site : SpacetimeSite) (alive : crossingGlider site = true) :
    -2 ≤ site.2.1 - site.2.2 ∧ site.2.1 - site.2.2 ≤ 1 := by
  rcases site with ⟨t,p⟩
  change layer crossingGlider t p = true at alive
  rw [crossingGlider_phase] at alive
  have bounds := glider_phase_diag (t % 4) (by omega) _ alive
  simp only [add, sub] at bounds
  change -2 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 1
  omega

private def farOrigin (q : Quadrant) : Point :=
  (if q.1 then -20 else 20, if q.2 then -6 else 6)

private def farBlock (selected : Quadrant → Bool) (q : Quadrant) : Trace :=
  fun site => if selected q then shift (farOrigin q) unitBlock site.2 else false

private theorem farBlock_valid (selected : Quadrant → Bool) (q : Quadrant) :
    (SpacetimeSystem life).ValidOn (fun _ => True) (farBlock selected q) := by
  rintro ⟨t,p⟩ _
  change layer (farBlock selected q) (t + 1) p = step life (layer (farBlock selected q) t) p
  cases choice : selected q with
  | false =>
    have empty (u : Nat) : layer (farBlock selected q) u = emptyConfig := by funext x; simp [layer, farBlock, choice, emptyConfig]
    rw [empty, empty, step_empty life (by decide)]
  | true =>
    have shape (u : Nat) : layer (farBlock selected q) u = shift (farOrigin q) unitBlock := by
      funext x
      simp [layer, farBlock, choice]
    rw [shape, shape, step_shift, unitBlock_step_life]

private theorem blockInside (selected : Quadrant → Bool) (q : Quadrant) (site : SpacetimeSite)
    (alive : farBlock selected q site = true) : inRect (0, 0) 2 2 (sub site.2 (farOrigin q)) := by
  apply Decidable.byContradiction
  intro outside
  have empty : finitePattern [(0,0), (1,0), (0,1), (1,1)] (sub site.2 (farOrigin q)) = false :=
    finitePattern_dead_outside (origin := (0,0)) (w := 2) (h := 2) (by decide) outside
  simp [farBlock, shift, unitBlock, empty] at alive

private theorem farBlock_disjoint_collar (selected : Quadrant → Bool) (q : Quadrant) (site : SpacetimeSite)
    (collar : quadrantCollar site.2) : farBlock selected q site = false := by
  apply Bool.eq_false_iff.mpr
  intro lit
  have bounds := blockInside selected q site lit
  rcases q with ⟨west,north⟩
  simp only [quadrantCollar, nearCut] at collar
  cases west <;> cases north <;> simp [farOrigin, sub] at bounds <;> omega

private theorem farBlock_diag (selected : Quadrant → Bool) (q : Quadrant) (site : SpacetimeSite)
    (alive : farBlock selected q site = true) : site.2.1 - site.2.2 < -6 ∨ 5 < site.2.1 - site.2.2 := by
  have bounds := blockInside selected q site alive
  rcases q with ⟨west,north⟩
  cases west <;> cases north <;> simp [farOrigin, sub] at bounds <;> omega

private theorem glider_block_separation (selected : Quadrant → Bool) (q : Quadrant) (check : SpacetimeSite) :
    (∀ s ∈ updateSupport check, crossingGlider s = false) ∨ (∀ s ∈ updateSupport check, farBlock selected q s = false) := by
  classical
  by_cases nearGlider : ∃ s ∈ updateSupport check, crossingGlider s = true
  · right
    obtain ⟨g, gIn, alive⟩ := nearGlider
    intro b bIn
    apply Bool.eq_false_iff.mpr
    intro lit
    rcases check with ⟨t,p⟩
    have bounds := crossingGlider_diag g alive
    have remote := farBlock_diag selected q b lit
    have gDist := updateSupport_spatial gIn
    have bDist := updateSupport_spatial bIn
    omega
  · left
    intro site member
    exact Bool.eq_false_iff.mpr (fun alive => nearGlider ⟨site, member, alive⟩)

def gliderFramePatch (selected : Quadrant → Bool) (q : Quadrant) : Trace :=
  overlayTrace crossingGlider (farBlock selected q)

def gliderFrameTrace (selected : Quadrant → Bool) : Trace :=
  ConstraintSystem.fill quadrantOwner crossingGlider (gliderFramePatch selected)

theorem gliderFrame_valid (selected : Quadrant → Bool) :
    (SpacetimeSystem life).ValidOn (fun _ => True) (gliderFrameTrace selected) := by
  apply (SpacetimeSystem life).fill_sound (fun _ => True) quadrantOwner crossingGlider (gliderFramePatch selected)
  · exact fun check enabled _ => crossingGlider_valid check enabled
  · intro q
    refine ⟨?_, fun check enabled _ =>
      overlayTrace_valid life crossingGlider _ crossingGlider_valid (farBlock_valid selected q)
        (glider_block_separation selected q) check enabled⟩
    intro site port
    have empty := farBlock_disjoint_collar selected q site ((quadrant_port_iff life q site).mp port).2
    simp [gliderFramePatch, overlayTrace, empty]

theorem gliderFrame_evolves (selected : Quadrant → Bool) (t : Nat) :
    layer (gliderFrameTrace selected) t = evolve life t (layer (gliderFrameTrace selected) 0) :=
  (spacetime_valid_iff life _).mp (gliderFrame_valid selected) t

private def phaseEightWitness (q : Quadrant) : Point :=
  (if q.1 then -1 else 0, if q.2 then (if q.1 then -2 else -1) else 0)

private theorem phaseEightWitness_values (q : Quadrant) :
    quadrantOwner (8, phaseEightWitness q) = some q ∧ quadrantCollar (phaseEightWitness q) ∧
      shift (-2, -2) (finitePattern glider0) (phaseEightWitness q) = true := by
  rcases q with ⟨west,north⟩
  unfold quadrantCollar nearCut
  cases west <;> cases north <;> decide

private theorem gliderFrame_includes (selected : Quadrant → Bool) (site : SpacetimeSite)
    (lit : crossingGlider site = true) : gliderFrameTrace selected site = true := by
  simp only [gliderFrameTrace, ConstraintSystem.fill, quadrantOwner, gliderFramePatch, overlayTrace, lit, Bool.true_or]

attribute [local irreducible] crossingGlider

theorem glider_crosses_all_four_ports (selected : Quadrant → Bool) (q : Quadrant) :
    ∃ p, (SpacetimeSystem life).Port (fun _ => True) quadrantOwner q (8, p) ∧ gliderFrameTrace selected (8, p) = true := by
  let p := phaseEightWitness q
  obtain ⟨owns, near, livePhase⟩ := phaseEightWitness_values q
  have phaseEight : layer crossingGlider 8 = shift (-2, -2) (finitePattern glider0) := crossingGlider_phase 8
  have lit : crossingGlider (8,p) = true := by
    change layer crossingGlider 8 p = true
    rw [phaseEight]
    exact livePhase
  exact ⟨p, (quadrant_port_iff life _ _).mpr ⟨owns, near⟩, gliderFrame_includes selected (8,p) lit⟩

theorem gliderFrame_read_choice (selected : Quadrant → Bool) (q : Quadrant) (t : Nat) :
    gliderFrameTrace selected (t, farOrigin q) = selected q := by
  have owns : quadrantOwner (t, farOrigin q) = some q := by
    change some (quadrant (farOrigin q)) = some q
    rcases q with ⟨west,north⟩
    cases west <;> cases north <;> decide
  have empty : crossingGlider (t, farOrigin q) = false := by
    apply Bool.eq_false_iff.mpr
    intro alive
    have bounds := crossingGlider_diag _ alive
    rcases q with ⟨west,north⟩
    cases west <;> cases north <;> simp [farOrigin] at bounds
  have origin : sub (farOrigin q) (farOrigin q) = (0,0) := by apply Prod.ext <;> simp [sub]
  simp [gliderFrameTrace, ConstraintSystem.fill, owns, gliderFramePatch, overlayTrace, empty, farBlock,
    shift, origin, unitBlock, finitePattern]

theorem gliderFrame_distinct_choices {a b : Quadrant → Bool} (t : Nat)
    (same : layer (gliderFrameTrace a) t = layer (gliderFrameTrace b) t) : a = b := by
  funext q
  have atBlock := congrFun same (farOrigin q)
  change gliderFrameTrace a (t, farOrigin q) = gliderFrameTrace b (t, farOrigin q) at atBlock
  simpa only [gliderFrame_read_choice] using atBlock

end CVLab
