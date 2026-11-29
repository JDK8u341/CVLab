import CVLab.CountFeedback
import CVLab.ContextualBehavior

namespace CVLab

def mirrorX (axis : Int) (p : Point) : Point := (axis - p.1, p.2)

theorem mirrorX_twice (axis : Int) (p : Point) : mirrorX axis (mirrorX axis p) = p := by
  apply Prod.ext <;> simp only [mirrorX] <;> omega

theorem step_mirrorX (rule : Rule) (axis : Int) (config : Config) (p : Point) :
    step rule (config ∘ mirrorX axis) p = step rule config (mirrorX axis p) := by
  let flip : Point → Point := fun d => (-d.1, d.2)
  have perm : (moore.map flip).Perm moore := by decide
  have folded := (perm.filter (fun d => config (add (mirrorX axis p) d))).length_eq
  rw [List.filter_map, List.length_map] at folded
  have rel (d : Point) : mirrorX axis (add p d) = add (mirrorX axis p) (flip d) := by
    apply Prod.ext <;> simp only [mirrorX, add, flip] <;> omega
  simp [step, neighborCount, Function.comp_def, rel, ← folded]

def splitStripConfig (w w' h : Nat) (left : InteriorBits w h) (right : InteriorBits w' h) : Config := fun p =>
  if p.1 < (w : Int) then stripCell w h left p
  else stripCell w' h right (mirrorX ((w : Int) + w' - 1) p)

theorem splitStrip_step_left (rule : Rule) (w w' h : Nat) (left : InteriorBits w h) (right : InteriorBits w' h)
    (p : Point) (inside : inRect (0,0) w h p) :
    step rule (splitStripConfig w w' h left right) p =
      step rule (stripWithInput w h (ownEdgeColumn w' h right) left) p := by
  apply step_local rule
  intro q nearby
  have px : p.1 < (w : Int) := by simpa using inside.2.1
  have widest : q.1 ≤ (w : Int) := by omega
  by_cases leftSide : q.1 < (w : Int)
  · have unequal : q.1 ≠ (w : Int) := by omega
    simp [splitStripConfig, leftSide, stripWithInput, selectSites, unequal]
  · have seam : q.1 = (w : Int) := by omega
    have edge : mirrorX ((w : Int) + w' - 1) q = ((w' : Int) - 1, q.2) := by
      apply Prod.ext
      · simp only [mirrorX, seam]
        omega
      · rfl
    simp [splitStripConfig, leftSide, edge, stripWithInput, selectSites, seam, ownEdgeColumn_read]

theorem splitStrip_step_right (rule : Rule) (w w' h : Nat) (left : InteriorBits w h) (right : InteriorBits w' h)
    (p : Point) (inside : inRect (0,0) w' h p) :
    step rule (splitStripConfig w w' h left right) (mirrorX ((w : Int) + w' - 1) p) =
      step rule (stripWithInput w' h (ownEdgeColumn w h left) right) p := by
  rw [← step_mirrorX]
  apply step_local rule
  intro q nearby
  let axis : Int := (w : Int) + w' - 1
  have px : p.1 < (w' : Int) := by simpa using inside.2.1
  have widest : q.1 ≤ (w' : Int) := by omega
  change splitStripConfig w w' h left right (mirrorX axis q) =
    stripWithInput w' h (ownEdgeColumn w h left) right q
  by_cases stay : q.1 < (w' : Int)
  · have rightSide : ¬ (mirrorX axis q).1 < (w : Int) := by simp only [mirrorX, axis]; omega
    have unequal : q.1 ≠ (w' : Int) := by omega
    change (if (mirrorX axis q).1 < (w : Int) then stripCell w h left (mirrorX axis q)
      else stripCell w' h right (mirrorX axis (mirrorX axis q))) = _
    rw [if_neg rightSide, mirrorX_twice]
    simp [stripWithInput, selectSites, unequal]
  · have seam : q.1 = (w' : Int) := by omega
    have edge : mirrorX axis q = ((w : Int) - 1, q.2) := by
      apply Prod.ext
      · simp only [mirrorX, axis, seam]
        omega
      · rfl
    have before : (w : Int) - 1 < w := by omega
    simp [splitStripConfig, edge, before, stripWithInput, selectSites, seam, ownEdgeColumn_read]

def stripSideWidth (w w' : Nat) (right : Bool) : Nat := if right then w' else w

abbrev SplitStripState (w w' h : Nat) := ∀ right : Bool, InteriorBits (stripSideWidth w w' right) h

def twoStripFeedback (rule : Rule) (w w' h : Nat) : BoundaryMachine (SplitStripState w w' h) Unit (Bool → List Nat) :=
  feedbackMachine (fun side => stripByCounts rule (stripSideWidth w w' side) h)
    (fun (_ : Unit) outputs side => outputs (!side))

def pairSplitStrip {w w' h : Nat} (state : InteriorBits w h × InteriorBits w' h) : SplitStripState w w' h
  | false => state.1
  | true => state.2

theorem twoStrip_partner_run (rule : Rule) (w w' h : Nat) (state : InteriorBits w h × InteriorBits w' h)
    (commands : List Unit) :
    (twoStripFeedback rule w w' h).run (pairSplitStrip state) commands =
      pairSplitStrip (((BoundaryContext.ofPartner (stripByCounts rule w' h)).plug (stripByCounts rule w h)).run
        state commands) := by
  induction commands generalizing state with
  | nil => rfl
  | cons command rest ih =>
    let plugged := (BoundaryContext.ofPartner (stripByCounts rule w' h)).plug (stripByCounts rule w h)
    have advance : (twoStripFeedback rule w w' h).advance command (pairSplitStrip state) =
        pairSplitStrip (plugged.advance command state) := by
      funext side
      cases side <;> rfl
    rw [BoundaryMachine.run, advance]
    exact ih _

theorem twoStrip_fixed_neighbor_iff_replay (rule : Rule) (w w' h : Nat)
    (a b : InteriorBits w h) (neighbor : InteriorBits w' h) :
    (twoStripFeedback rule w w' h).Equivalent (pairSplitStrip (a, neighbor)) (pairSplitStrip (b, neighbor)) ↔
      (BoundaryContext.ofPartner (stripByCounts rule w' h)).PassesReplay
        (stripByCounts rule w h) (stripByCounts rule w h) a b neighbor := by
  let left := stripByCounts rule w h
  let context := BoundaryContext.ofPartner (stripByCounts rule w' h)
  apply Iff.trans ?_ (context.agrees_iff_replay left left a b neighbor)
  constructor
  · intro same commands
    have atLeft := congrFun (same commands) false
    change left.emit ((twoStripFeedback rule w w' h).run (pairSplitStrip (a, neighbor)) commands false) =
      left.emit ((twoStripFeedback rule w w' h).run (pairSplitStrip (b, neighbor)) commands false) at atLeft
    rw [twoStrip_partner_run, twoStrip_partner_run] at atLeft
    exact atLeft
  · intro agrees commands
    have together := context.environment_run_eq left left a b neighbor agrees commands
    change (twoStripFeedback rule w w' h).emit
        ((twoStripFeedback rule w w' h).run (pairSplitStrip (a, neighbor)) commands) =
      (twoStripFeedback rule w w' h).emit
        ((twoStripFeedback rule w w' h).run (pairSplitStrip (b, neighbor)) commands)
    rw [twoStrip_partner_run, twoStrip_partner_run]
    funext side
    cases side
    · exact agrees commands
    · exact congrArg (stripByCounts rule w' h).emit together

theorem twoStripFeedback_advances_left (rule : Rule) (w w' h : Nat) (state : SplitStripState w w' h)
    (p : Point) (inside : inRect (0,0) w h p) :
    stripCell w h ((twoStripFeedback rule w w' h).advance () state false) p =
      step rule (splitStripConfig w w' h (state false) (state true)) p := by
  change stripCell w h ((stripByCounts rule w h).advance (stripSignal w' h (state true)) (state false)) p = _
  rw [count_feedback_matches_explicit_column, stripAdvance_cell _ _ _ _ _ _ inside]
  exact (splitStrip_step_left rule w w' h (state false) (state true) p inside).symm

theorem twoStripFeedback_advances_right (rule : Rule) (w w' h : Nat) (state : SplitStripState w w' h)
    (p : Point) (inside : inRect (0,0) w' h p) :
    stripCell w' h ((twoStripFeedback rule w w' h).advance () state true) p =
      step rule (splitStripConfig w w' h (state false) (state true)) (mirrorX ((w : Int) + w' - 1) p) := by
  change stripCell w' h ((stripByCounts rule w' h).advance (stripSignal w h (state false)) (state true)) p = _
  rw [count_feedback_matches_explicit_column, stripAdvance_cell _ _ _ _ _ _ inside]
  exact (splitStrip_step_right rule w w' h (state false) (state true) p inside).symm

def readSplitStrip (w w' h : Nat) (state : SplitStripState w w' h) : Config :=
  splitStripConfig w w' h (state false) (state true)

def clippedStep (rule : Rule) (w h : Nat) (config : Config) : Config := fun p =>
  if inRect (0,0) w h p then step rule config p else false

theorem twoStripFeedback_matches_clipped_step (rule : Rule) (w w' h : Nat) (state : SplitStripState w w' h) :
    readSplitStrip w w' h ((twoStripFeedback rule w w' h).advance () state) =
      clippedStep rule (w + w') h (readSplitStrip w w' h state) := by
  funext p
  let axis : Int := (w : Int) + w' - 1
  by_cases leftSide : p.1 < (w : Int)
  · have inside : inRect (0,0) w h p ↔ inRect (0,0) (w + w') h p := by
      simp only [inRect, Int.zero_add, Int.natCast_add]
      omega
    change (if p.1 < (w : Int) then stripCell w h _ p else _) = _
    rw [if_pos leftSide]
    by_cases here : inRect (0,0) w h p
    · rw [twoStripFeedback_advances_left _ _ _ _ _ _ here]
      exact (if_pos (inside.mp here)).symm
    · exact (if_neg here).trans (if_neg (fun total => here (inside.mpr total))).symm
  · have inside : inRect (0,0) w' h (mirrorX axis p) ↔ inRect (0,0) (w + w') h p := by
      simp only [inRect, mirrorX, axis, Int.zero_add, Int.natCast_add]
      omega
    change (if p.1 < (w : Int) then _ else stripCell w' h _ (mirrorX axis p)) = _
    rw [if_neg leftSide]
    by_cases here : inRect (0,0) w' h (mirrorX axis p)
    · rw [twoStripFeedback_advances_right _ _ _ _ _ _ here]
      change step rule (readSplitStrip w w' h state) (mirrorX axis (mirrorX axis p)) = _
      rw [mirrorX_twice]
      exact (if_pos (inside.mp here)).symm
    · exact (if_neg here).trans (if_neg (fun total => here (inside.mpr total))).symm

theorem twoStripFeedback_run (rule : Rule) (w w' h : Nat) (state : SplitStripState w w' h)
    (time : Nat) :
    readSplitStrip w w' h ((twoStripFeedback rule w w' h).run state (List.replicate time ())) =
      iterate (clippedStep rule (w + w') h) time (readSplitStrip w w' h state) := by
  induction time generalizing state with
  | zero => rfl
  | succ time ih =>
    rw [List.replicate_succ, BoundaryMachine.run, ih, twoStripFeedback_matches_clipped_step]
    have commute (n : Nat) (config : Config) :
        iterate (clippedStep rule (w + w') h) n (clippedStep rule (w + w') h config) =
          clippedStep rule (w + w') h (iterate (clippedStep rule (w + w') h) n config) := by
      induction n with
      | zero => rfl
      | succ n step => simp only [iterate, step]
    exact commute time _

end CVLab
