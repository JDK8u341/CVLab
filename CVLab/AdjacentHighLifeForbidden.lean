import CVLab.AdjacentForbidden
import CVLab.HighLifeBackwardCertificate

namespace CVLab

open BoundaryMachine

def highLifeAdjacentObstruction : AdjacentObstruction :=
  ⟨(99,81), (99,1), [(67,1), (90,1)], (46,1)⟩

def highLifeAdjacentViews : List (AdjacentTileSnapshot → Nat) :=
  [adjacentLeftView, adjacentRightView, adjacentEraseLeft 2]

private def highFibre : List AdjacentTileState :=
  (adjacentFibre highLifeAdjacentObstruction.first).filter fun state => decide (state ≠ (399,326))

private theorem high_no_trace : AdjacentPumpRejects highLife highLifeAdjacentObstruction highFibre [(398,6)] := by
  unfold AdjacentPumpRejects
  dsimp only
  decide +kernel

private theorem high_front : AdjacentPump highLife id (36,22) (398,326) [1,3,0,0,1,0,0,0,0,3] [1] [0,0] 1
    [highLifeAdjacentObstruction.first] highLifeAdjacentObstruction.pulse highLifeAdjacentObstruction.approach := by
  unfold AdjacentPump
  dsimp only
  decide +kernel

private def highSuffixRoute : List (Fin 4) := [1,2,0,0,3,3,0,0,2,0,1,0,0,2,2,3,2,1,1]

private theorem high_back : AdjacentPump highLife id (44,50) (399,6) highSuffixRoute [] [0,0,1] 1
    [] highLifeAdjacentObstruction.pulse (highLifeAdjacentObstruction.approach ++ [highLifeAdjacentObstruction.last]) := by
  unfold AdjacentPump
  dsimp only
  decide +kernel

private theorem high_left : AdjacentPump highLife adjacentLeftView (44,50) (399,6) highSuffixRoute [1] [0,0,1] 1
    [highLifeAdjacentObstruction.first] highLifeAdjacentObstruction.pulse
    (highLifeAdjacentObstruction.approach ++ [highLifeAdjacentObstruction.last]) := by
  unfold AdjacentPump
  dsimp only
  decide +kernel

private theorem high_right : AdjacentPump highLife adjacentRightView (11,22) (320,326) [0,2,0,2] [0] [0,0,0] 0
    [highLifeAdjacentObstruction.first] highLifeAdjacentObstruction.pulse
    (highLifeAdjacentObstruction.approach ++ [highLifeAdjacentObstruction.last]) := by
  unfold AdjacentPump
  dsimp only
  decide +kernel

private theorem high_erased : AdjacentPump highLife (adjacentEraseLeft 2) (36,22) (398,326) [1,3,0,0,1,0,0,0,0,3] [1] [0,0,1] 1
    [highLifeAdjacentObstruction.first] highLifeAdjacentObstruction.pulse
    (highLifeAdjacentObstruction.approach ++ [highLifeAdjacentObstruction.last]) := by
  unfold AdjacentPump
  dsimp only
  decide +kernel

theorem adjacentHighLife_forbidden_family (extra : Nat) :
    MinimallyForbidden (twoTileHistory highLife) (highLifeAdjacentObstruction.word extra) ∧
      ∀ view ∈ highLifeAdjacentViews,
        ProjectsTo (twoTileHistory highLife) view ((highLifeAdjacentObstruction.word extra).map view) := by
  refine ⟨adjacentPump_minimal highLife highLifeAdjacentObstruction extra ?_
    (adjacentPump_prefix highLife highLifeAdjacentObstruction _ _ _ _ _ _ high_front extra)
    (adjacentPump_suffix highLife highLifeAdjacentObstruction _ _ _ _ _ high_back extra), ?_⟩
  · apply adjacentPump_impossible highLife highLifeAdjacentObstruction _ _ _ high_no_trace extra
    intro state reached report
    apply List.mem_filter.mpr
    refine ⟨by rw [← report]; exact adjacentFibre_covers highLife state, decide_eq_true ?_⟩
    rintro rfl
    exact adjacentHighLife_unreachable reached
  · intro view selected
    simp only [highLifeAdjacentViews, List.mem_cons, List.not_mem_nil, or_false] at selected
    rcases selected with rfl | rfl | rfl
    · exact adjacentPump_projection highLife highLifeAdjacentObstruction _ _ _ _ _ _ _ high_left extra
    · exact adjacentPump_projection highLife highLifeAdjacentObstruction _ _ _ _ _ _ _ high_right extra
    · exact adjacentPump_projection highLife highLifeAdjacentObstruction _ _ _ _ _ _ _ high_erased extra

theorem adjacentHighLife_no_fixed_windows (k : Nat) :
    ¬ WindowComplete (twoTileHistory highLife) highLifeAdjacentViews k :=
  no_adjacent_window_bound highLife highLifeAdjacentObstruction highLifeAdjacentViews adjacentHighLife_forbidden_family k

/-- Allowing every raw initial state makes this particular family possible. -/
theorem adjacentHighLife_family_all_starts (extra : Nat) :
    let machine := twoAdjacentTiles highLife
    machine.TraceAllowed machine.emit (fun _ => True) (highLifeAdjacentObstruction.word extra) := by
  have witness := (twoAdjacentTiles highLife).traceAllowed_pump (twoAdjacentTiles highLife).emit (fun _ => True)
    (399,326) trivial [1] [0,0,1] 1 [highLifeAdjacentObstruction.first] highLifeAdjacentObstruction.pulse
    (highLifeAdjacentObstruction.approach ++ [highLifeAdjacentObstruction.last])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) extra
  simpa only [AdjacentObstruction.word, AdjacentObstruction.middle, List.append_assoc, List.cons_append, List.nil_append] using witness

end CVLab
