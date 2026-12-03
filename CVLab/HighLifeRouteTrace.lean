import CVLab.HighLifeIndexedWitnessRoute

namespace CVLab.HighLifeRowBlocks.Clause

variable {n k : Nat}

def RouteFrame.summaryFrame : RouteFrame n k → SummaryFrame k k
  | .left a ready => .left a ready.view.summary
  | .right a ready => .right a ready.view.summary

theorem RouteFrame.prepare_summary (frame : RouteFrame n k) (child : Summary k) :
    (frame.prepare child).1 = frame.summaryFrame.run child := by
  cases frame <;> simp [prepare, summaryFrame, SummaryFrame.run, Assembly.join, restrict_summarize]

theorem RouteFrame.prepare_closed (frame : RouteFrame n k) (child : Summary k) :
    (frame.prepare child).1.Closed := by
  rw [prepare_summary]
  exact frame.summaryFrame.closed child

theorem RouteFrame.prepare_same (frame : RouteFrame n k) {before after : Summary k} (same : before.Same after) :
    (frame.prepare before).1.Same (frame.prepare after).1 := by
  rw [prepare_summary, prepare_summary]
  exact frame.summaryFrame.congr same

theorem RouteFrame.prepare_run (frame : RouteFrame n k) {before after : Summary k} (same : before.Same after)
    (v : Fin k → Bool) (legal : (frame.prepare before).1.Accepts v) :
    (frame.prepare before).2.run v = (frame.prepare after).2.run v := by
  cases frame with
  | left a sibling =>
    simp only [prepare, WitnessTransfer.run_fromBag]
    exact congrArg (fun f => f ∘ a.leftSlot)
      (a.choose_congr same (Summary.Same.refl sibling.view.summary) v (by simpa [prepare, Assembly.join, restrict_summarize] using legal))
  | right a sibling =>
    simp only [prepare, WitnessTransfer.run_fromBag]
    exact congrArg (fun f => f ∘ a.rightSlot)
      (a.choose_congr (Summary.Same.refl sibling.view.summary) same v (by simpa [prepare, Assembly.join, restrict_summarize] using legal))

theorem RouteFrame.prepare_accepts (frame : RouteFrame n k) (child : Summary k) (v : Fin k → Bool)
    (legal : (frame.prepare child).1.Accepts v) : child.Accepts ((frame.prepare child).2.run v) := by
  cases frame with
  | left a sibling =>
    have chosen := choose_extends (a.constraints child sibling.view.summary) a.keep v
      (by simpa [prepare, restrict_summarize] using legal)
    rw [prepare, WitnessTransfer.run_fromBag]
    exact ((a.constraints_exact ..).mp chosen.1).2.1
  | right a sibling =>
    have chosen := choose_extends (a.constraints sibling.view.summary child) a.keep v
      (by simpa [prepare, restrict_summarize] using legal)
    rw [prepare, WitnessTransfer.run_fromBag]
    exact ((a.constraints_exact ..).mp chosen.1).2.2

/-- Cached summaries and factors, linked from the edited leaf toward the root. -/
inductive RouteTrace (n k : Nat) where
  | root (summary : Summary k)
  | step (summary : Summary k) (frame : RouteFrame n k) (transfer : WitnessTransfer k k) (outer : RouteTrace n k)

def RouteTrace.start : RouteTrace n k → Summary k
  | .root summary | .step summary _ _ _ => summary

def RouteTrace.top : RouteTrace n k → Summary k
  | .root summary => summary
  | .step _ _ _ outer => outer.top

def RouteTrace.frames : RouteTrace n k → List (RouteFrame n k)
  | .root _ => []
  | .step _ frame _ outer => frame :: outer.frames

def RouteTrace.factors : RouteTrace n k → List (WitnessTransfer k k)
  | .root _ => []
  | .step _ _ transfer outer => transfer :: outer.factors

@[simp] theorem RouteTrace.factors_length (trace : RouteTrace n k) : trace.factors.length = trace.frames.length := by
  induction trace <;> simp [factors, frames, *]

def RouteTrace.Valid : RouteTrace n k → Prop
  | .root summary => summary.Closed
  | .step summary frame transfer outer =>
    summary.Closed ∧ outer.Valid ∧ outer.start.Same (frame.prepare summary).1 ∧
      ∀ v, outer.start.Accepts v → transfer.run v = (frame.prepare summary).2.run v

theorem RouteTrace.start_closed (trace : RouteTrace n k) (valid : trace.Valid) : trace.start.Closed := by
  cases trace with
  | root => exact valid
  | step => exact valid.1

def RouteTrace.prepare (summary : Summary k) : List (RouteFrame n k) → RouteTrace n k
  | [] => .root summary
  | frame :: outer =>
    let ready := frame.prepare summary
    .step summary frame ready.2 (prepare ready.1 outer)

@[simp] theorem RouteTrace.prepare_start (summary : Summary k) (frames : List (RouteFrame n k)) :
    (prepare summary frames).start = summary := by
  cases frames <;> rfl

@[simp] theorem RouteTrace.prepare_frames (summary : Summary k) (frames : List (RouteFrame n k)) :
    (prepare summary frames).frames = frames := by
  induction frames generalizing summary <;> simp [prepare, RouteTrace.frames, *]

theorem RouteTrace.prepare_valid (summary : Summary k) (closed : summary.Closed) (frames : List (RouteFrame n k)) :
    (prepare summary frames).Valid := by
  induction frames generalizing summary with
  | nil => exact closed
  | cons frame outer ih =>
    refine ⟨closed, ih _ (frame.prepare_closed _), ?_, fun _ _ => rfl⟩
    rw [prepare_start]
    exact Summary.Same.refl _

structure RouteTrace.Edit (n k : Nat) where
  trace : RouteTrace n k
  top : Summary k
  factors : List (WitnessTransfer k k)

/-- The new factors are returned in leaf-to-root order. An equal boundary retains the entire outer trace. -/
def RouteTrace.update (top next : Summary k) : RouteTrace n k → Edit n k
  | trace@(.root old) => if old.equivalent next then ⟨trace, top, []⟩ else ⟨.root next, next, []⟩
  | trace@(.step old frame _ outer) =>
    if old.equivalent next then ⟨trace, top, []⟩ else
      let prepared := frame.prepare next
      let updated := outer.update top prepared.1
      ⟨.step next frame prepared.2 updated.trace, updated.top, prepared.2 :: updated.factors⟩

theorem RouteTrace.update_exact (trace : RouteTrace n k) (valid : trace.Valid) (top next : Summary k)
    (topEq : top = trace.top) (closed : next.Closed) :
    let updated := trace.update top next
    updated.trace.Valid ∧ updated.trace.start.Same next ∧ updated.trace.frames = trace.frames ∧
      updated.top = updated.trace.top ∧ updated.factors.length ≤ trace.factors.length ∧
      updated.trace.factors = updated.factors ++ trace.factors.drop updated.factors.length := by
  induction trace generalizing next with
  | root old =>
    simp only [update]
    split
    · rename_i same
      refine ⟨valid, (Summary.equivalent_exact valid closed).mp same, rfl, topEq, ?_, rfl⟩
      exact Nat.zero_le _
    · exact ⟨closed, Summary.Same.refl _, rfl, rfl, Nat.zero_le _, rfl⟩
  | step old frame transfer outer ih =>
    simp only [update]
    split
    · rename_i same
      refine ⟨valid, (Summary.equivalent_exact valid.1 closed).mp same, rfl, topEq, ?_, rfl⟩
      exact Nat.zero_le _
    · obtain ⟨proof, same, shape, rootEq, count, factors⟩ := ih valid.2.1 _ topEq (frame.prepare_closed _)
      refine ⟨⟨closed, proof, same, fun _ _ => rfl⟩, Summary.Same.refl _, ?_, rootEq, ?_, ?_⟩
      · simp only [frames, shape]
      · exact Nat.succ_le_succ count
      · simpa only [RouteTrace.factors, List.length_cons, List.drop_succ_cons, List.cons_append] using
          congrArg (List.cons (frame.prepare next).2) factors

def RouteTrace.boundaryTrail : RouteTrace n k → BoundaryTrail k k
  | .root old => .root old
  | .step old frame _ outer => .step old frame.summaryFrame outer.boundaryTrail

theorem RouteTrace.update_visits (trace : RouteTrace n k) (valid : trace.Valid) (top next : Summary k) (closed : next.Closed) :
    trace.boundaryTrail.Visits next (trace.update top next).factors.length := by
  induction trace generalizing next with
  | root => rw [update, boundaryTrail]; split <;> exact .root
  | step old frame transfer outer ih =>
    rw [update, boundaryTrail]
    split
    · rename_i agrees
      exact .same ((Summary.equivalent_exact valid.1 closed).mp agrees)
    · rename_i differs
      exact .changed (fun same => differs ((Summary.equivalent_exact valid.1 closed).mpr same))
        (by simpa only [← frame.prepare_summary] using ih valid.2.1 (frame.prepare next).1 (frame.prepare_closed next))

/-- Conditional agreement suffices at every cut, even if old and fresh tables differ on illegal inputs. -/
theorem RouteTrace.replay_exact (trace : RouteTrace n k) (valid : trace.Valid) (leaf : Summary k)
    (agrees : trace.start.Same leaf) :
    let fresh := RouteFrame.compile leaf trace.frames.reverse
    trace.top.Same fresh.1 ∧
      (∀ v, trace.top.Accepts v → trace.start.Accepts (WitnessTransfer.replay v trace.factors.reverse)) ∧
      ∀ cut, cut ≤ trace.frames.length → ∀ v, trace.top.Accepts v →
        WitnessTransfer.replay v (trace.factors.reverse.take cut) = WitnessTransfer.replay v (fresh.2.take cut) := by
  induction trace generalizing leaf with
  | root old =>
    refine ⟨agrees, ?_, fun _ _ _ _ => rfl⟩
    intro v legal
    have snapshot : (Vector.ofFn v).get = v := funext (fun i => Vector.getElem_ofFn i.isLt)
    simpa [start, top, factors, WitnessTransfer.replay, snapshot] using legal
  | step old frame transfer outer ih =>
    let ready := frame.prepare leaf
    let reference := RouteFrame.compile ready.1 outer.frames.reverse
    have compiled : RouteFrame.compile leaf (frames (.step old frame transfer outer)).reverse =
        (reference.1, reference.2 ++ [ready.2]) := by
      rw [frames, List.reverse_cons, RouteFrame.compile_append]
      rfl
    obtain ⟨topSame, allowed, reads⟩ := ih valid.2.1 ready.1 (valid.2.2.1.trans (frame.prepare_same agrees))
    dsimp only
    rw [compiled]
    refine ⟨topSame, ?_, ?_⟩
    · intro v legal
      have good := allowed v legal
      have accepts := (valid.2.2.1 _).mp good
      simp only [start, factors, List.reverse_cons, WitnessTransfer.replay_append, WitnessTransfer.replay_singleton]
      rw [valid.2.2.2 _ good]
      exact frame.prepare_accepts old _ accepts
    · intro cut bound v legal
      have oldLength : outer.factors.reverse.length = outer.frames.length := by simp
      have newLength : reference.2.length = outer.frames.length := by simp [reference, RouteFrame.compile_length]
      simp only [factors, List.reverse_cons]
      by_cases inner : cut ≤ outer.frames.length
      · rw [List.take_append_of_le_length (by simpa only [oldLength] using inner),
          List.take_append_of_le_length (by simpa only [newLength] using inner)]
        exact reads cut inner v legal
      · have last : cut = outer.frames.length+1 := by simp only [frames, List.length_cons] at bound; omega
        rw [List.take_of_length_le (by simp [oldLength, last]), List.take_of_length_le (by simp [newLength, last]),
          WitnessTransfer.replay_append, WitnessTransfer.replay_append, WitnessTransfer.replay_singleton,
          WitnessTransfer.replay_singleton]
        have outerRead := reads outer.frames.length (Nat.le_refl _) v legal
        rw [List.take_of_length_le (by rw [oldLength]; omega), List.take_of_length_le (by rw [newLength]; omega)] at outerRead
        have good := allowed v legal
        rw [valid.2.2.2 _ good, ← outerRead]
        exact frame.prepare_run agrees _ ((valid.2.2.1 _).mp good)

end CVLab.HighLifeRowBlocks.Clause
