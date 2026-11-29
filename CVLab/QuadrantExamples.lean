import CVLab.QuadrantFrames

namespace CVLab

def unitBlock : Config := finitePattern [(0, 0), (1, 0), (0, 1), (1, 1)]

private def blockOrigin (q : Quadrant) : Point :=
  (if q.1 then -4 else 2, if q.2 then -4 else 2)

private def blockPatch (chosen : Quadrant → Bool) (q : Quadrant) : Trace :=
  fun site => if chosen q then shift (blockOrigin q) unitBlock site.2 else false

def quadrantBlocks (chosen : Quadrant → Bool) : Config :=
  layer (ConstraintSystem.fill quadrantOwner (fun _ => false) (blockPatch chosen)) 0

private theorem block_port_empty (q : Quadrant) (point : Point) (onPort : quadrantCollar point) :
    shift (blockOrigin q) unitBlock point = false := by
  change finitePattern [(0, 0), (1, 0), (0, 1), (1, 1)] (sub point (blockOrigin q)) = false
  apply finitePattern_dead_outside (origin := (0, 0)) (w := 2) (h := 2) (by decide)
  intro inside
  rcases q with ⟨west, north⟩
  change nearCut point.1 ∨ nearCut point.2 at onPort
  simp only [nearCut] at onPort
  cases west <;> cases north <;> simp [blockOrigin, sub] at inside <;> omega

private theorem blockPatch_valid (rule : Rule) (quiet : rule false 0 = false) (fixedBlock : step rule unitBlock = unitBlock)
    (chosen : Quadrant → Bool) (q : Quadrant) : (SpacetimeSystem rule).ValidOn (fun _ => True) (blockPatch chosen q) := by
  intro check _
  rcases check with ⟨t, p⟩
  change blockPatch chosen q (t + 1, p) = step rule (layer (blockPatch chosen q) t) p
  cases picked : chosen q with
  | false =>
    have zero : layer (blockPatch chosen q) t = emptyConfig := by funext site; simp [layer, blockPatch, picked, emptyConfig]
    rw [zero, step_empty rule quiet]
    simp [blockPatch, picked, emptyConfig]
  | true =>
    have active : layer (blockPatch chosen q) t = shift (blockOrigin q) unitBlock := by funext site; simp [layer, blockPatch, picked]
    rw [active, step_shift, fixedBlock]
    simp [blockPatch, picked]

private theorem quadrantBlocks_fixed (rule : Rule) (quiet : rule false 0 = false) (fixedBlock : step rule unitBlock = unitBlock)
    (chosen : Quadrant → Bool) : step rule (quadrantBlocks chosen) = quadrantBlocks chosen := by
  have valid := quadrant_fill_valid rule quiet (blockPatch chosen) (blockPatch_valid rule quiet fixedBlock chosen)
    (fun q site _ port => by simp [blockPatch, block_port_empty q site.2 port])
  funext point
  exact (valid (0, point) trivial).symm

theorem unitBlock_step_life : step life unitBlock = unitBlock :=
  certify_step life (by decide) (0, 0) 2 2 [(0, 0), (1, 0), (0, 1), (1, 1)] [(0, 0), (1, 0), (0, 1), (1, 1)]
    (by decide) (by decide) (by decide +kernel)

theorem unitBlock_step_highLife : step highLife unitBlock = unitBlock :=
  certify_step highLife (by decide) (0, 0) 2 2 [(0, 0), (1, 0), (0, 1), (1, 1)] [(0, 0), (1, 0), (0, 1), (1, 1)]
    (by decide) (by decide) (by decide +kernel)

theorem quadrantBlocks_two_rules (chosen : Quadrant → Bool) :
    step life (quadrantBlocks chosen) = quadrantBlocks chosen ∧
      step highLife (quadrantBlocks chosen) = quadrantBlocks chosen :=
  ⟨quadrantBlocks_fixed life (by decide) unitBlock_step_life chosen,
    quadrantBlocks_fixed highLife (by decide) unitBlock_step_highLife chosen⟩

theorem quadrantBlocks_read (chosen : Quadrant → Bool) (q : Quadrant) :
    quadrantBlocks chosen (blockOrigin q) = chosen q := by
  have owns : quadrantOwner (0, blockOrigin q) = some q := by
    rcases q with ⟨x, y⟩
    cases x <;> cases y <;> decide
  have origin : sub (blockOrigin q) (blockOrigin q) = (0, 0) := by apply Prod.ext <;> simp [sub]
  change ConstraintSystem.fill quadrantOwner (fun _ => false) (blockPatch chosen) (0, blockOrigin q) = chosen q
  simp [ConstraintSystem.fill, owns, blockPatch, shift, origin, unitBlock, finitePattern]

theorem quadrantBlocks_distinct {a b : Quadrant → Bool} (same : quadrantBlocks a = quadrantBlocks b) : a = b := by
  funext q
  simpa only [quadrantBlocks_read] using congrFun same (blockOrigin q)

end CVLab
