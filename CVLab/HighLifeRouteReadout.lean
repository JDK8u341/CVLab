import CVLab.HighLifeRoutePatch
import CVLab.HighLifeTransferBatch

namespace CVLab.HighLifeRowBlocks.Clause

variable {n k : Nat} {α : Type}

/-- The first place where a query stops following the indexed route. -/
inductive RouteExit (n : Nat) where
  | bag : Nat → RouteExit n
  | sibling : Address n → RouteExit n

def RouteFrame.exitAddress (frame : RouteFrame n k) : RouteExit n → Address n
  | .bag i => .bag i
  | .sibling tail => match frame with
    | .left .. => .right tail
    | .right .. => .left tail

private def boundaryView (s : Summary k) : WitnessView n k :=
  ⟨s, fun _ _ => none, fun _ q => q.addresses.map (fun _ => none)⟩

/-- Prepare the current bag once. The selected child contributes only its summary. -/
@[noinline] private def RouteFrame.exitView (frame : RouteFrame n k) (child : Summary k) : WitnessView n k :=
  match frame with
  | .left a sibling => WitnessView.join a (boundaryView child) sibling.view
  | .right a sibling => WitnessView.join a sibling.view (boundaryView child)

def RouteFrame.readExit (frame : RouteFrame n k) (child : Summary k) (v : Fin k → Bool) (exit : RouteExit n) : Option Bool :=
  (frame.exitView child).query v (frame.exitAddress exit)

def RouteFrame.readExits (frame : RouteFrame n k) (child : Summary k) (v : Fin k → Bool) (pending : List α)
    (exit : α → RouteExit n) : List (α × Option Bool) :=
  let view := frame.exitView child
  pending.map fun q => (q, view.query v (frame.exitAddress (exit q)))

theorem RouteFrame.readExits_exact (frame : RouteFrame n k) (child : Summary k) (v : Fin k → Bool) (pending : List α)
    (exit : α → RouteExit n) : frame.readExits child v pending exit = pending.map (fun q => (q, frame.readExit child v (exit q))) := rfl

private theorem RouteFrame.readExit_exact (frame : RouteFrame n k) {program : NamedNetwork n k}
    (child : Prepared program) (s : Summary k) (same : s.Same child.view.summary) (v : Fin k → Bool)
    (legal : (frame.prepare child.view.summary).1.Accepts v) (exit : RouteExit n) :
    frame.readExit s v exit = ((frame.attach .here).apply child).view.query v (frame.exitAddress exit) := by
  have kept := (frame.prepare_same same v).mpr legal
  cases frame with
  | left a sibling =>
    have fits : (WitnessView.join a (boundaryView s) sibling.view).summary.Accepts v := by
      simpa only [WitnessView.join_summary, boundaryView, RouteFrame.prepare, restrict_summarize, Assembly.join] using kept
    have stable := WitnessView.join_left_stable a (boundaryView s) child.view sibling.view same v fits
    cases exit with
    | bag i => exact stable.1 i
    | sibling tail => exact stable.2 tail
  | right a sibling =>
    have fits : (WitnessView.join a sibling.view (boundaryView s)).summary.Accepts v := by
      simpa only [WitnessView.join_summary, boundaryView, RouteFrame.prepare, restrict_summarize, Assembly.join] using kept
    have stable := WitnessView.join_right_stable a sibling.view (boundaryView s) child.view same v fits
    cases exit with
    | bag i => exact stable.1 i
    | sibling tail => exact stable.2 tail

private theorem RouteFrame.apply_cons (frame : RouteFrame n k) (tail : List (RouteFrame n k))
    {program : NamedNetwork n k} (leaf : Prepared program) :
    ((path (frame :: tail)).apply leaf).view = ((frame.attach .here).apply ((path tail).apply leaf)).view := by
  cases frame <;> rfl

private theorem RouteFrame.compile_accepts (frames : List (RouteFrame n k)) (leaf : Summary k)
    (v : Fin k → Bool) (legal : (compile leaf frames).1.Accepts v) :
    leaf.Accepts (WitnessTransfer.replay v (compile leaf frames).2) := by
  induction frames generalizing v with
  | nil =>
    have snapshot : (Vector.ofFn v).get = v := funext fun i => Vector.getElem_ofFn i.isLt
    simpa [compile, WitnessTransfer.replay, snapshot] using legal
  | cons frame tail ih =>
    have atChild := frame.prepare_accepts (compile leaf tail).1 v legal
    change leaf.Accepts (WitnessTransfer.replay v ([(frame.prepare (compile leaf tail).1).2] ++ (compile leaf tail).2))
    rw [WitnessTransfer.replay_append, WitnessTransfer.replay_singleton]
    exact ih _ atChild

private theorem RouteFrame.compile_take_accepts (frames : List (RouteFrame n k)) (leaf : Summary k)
    (cut : Nat) (inside : cut ≤ frames.length) (v : Fin k → Bool) (legal : (compile leaf frames).1.Accepts v) :
    (compile leaf (frames.drop cut)).1.Accepts (WitnessTransfer.replay v ((compile leaf frames).2.take cut)) := by
  let rest := compile leaf (frames.drop cut)
  have splitFrames := List.take_append_drop cut frames
  have compiled : compile leaf frames =
      ((compile rest.1 (frames.take cut)).1, (compile rest.1 (frames.take cut)).2 ++ rest.2) := by
    conv => lhs; rw [← splitFrames]
    exact compile_append _ _ leaf
  have size : (compile rest.1 (frames.take cut)).2.length = cut := by
    simp [compile_length, Nat.min_eq_left inside]
  rw [compiled] at legal ⊢
  change rest.1.Accepts (WitnessTransfer.replay v (((compile rest.1 (frames.take cut)).2 ++ rest.2).take cut))
  rw [List.take_append_of_le_length (Nat.le_of_eq size.symm), List.take_of_length_le (Nat.le_of_eq size)]
  exact compile_accepts _ rest.1 v legal

/-- Tail-recursive conversion of the certified trace to a directory in root order. -/
def RouteTrace.collect (acc : List (RouteFrame n k × Summary k)) : RouteTrace n k → List (RouteFrame n k × Summary k)
  | .root _ => acc
  | .step s frame _ outer => outer.collect ((frame,s) :: acc)

theorem RouteTrace.collect_append (trace : RouteTrace n k) (xs : List (RouteFrame n k × Summary k)) :
    trace.collect xs = trace.collect [] ++ xs := by
  induction trace generalizing xs with
  | root => rfl
  | step s frame _ outer ih =>
    rw [collect, collect, ih ((frame,s)::xs), ih [(frame,s)], List.append_assoc]
    rfl

theorem RouteTrace.collect_length (trace : RouteTrace n k) : (trace.collect []).length = trace.frames.length := by
  induction trace with
  | root => rfl
  | step s frame _ outer ih => simp [collect, outer.collect_append [(frame,s)], ih, frames]

private theorem RouteTrace.collect_exact (trace : RouteTrace n k) (valid : trace.Valid) (leaf : Summary k)
    (same : trace.start.Same leaf) (cut : Nat) (entry : RouteFrame n k × Summary k)
    (found : (trace.collect [])[cut]? = some entry) :
    ∃ tail, trace.frames.reverse.drop cut = entry.1 :: tail ∧ entry.2.Same (RouteFrame.compile leaf tail).1 := by
  induction trace generalizing leaf cut with
  | root => simp [collect] at found
  | step old frame transfer outer ih =>
    let top := outer.frames.reverse
    let ready := frame.prepare leaf
    have joinSame := valid.2.2.1.trans (frame.prepare_same same)
    have len : (outer.collect []).length = top.length := by simp [top, outer.collect_length]
    simp only [collect, outer.collect_append [(frame,old)]] at found
    simp only [frames, List.reverse_cons]
    by_cases early : cut < top.length
    · rw [List.getElem?_append_left (by simpa only [len] using early)] at found
      obtain ⟨tail, split, correct⟩ := ih valid.2.1 ready.1 joinSame cut found
      refine ⟨tail ++ [frame], ?_, ?_⟩
      · rw [List.drop_append_of_le_length (by exact Nat.le_of_lt early), split, List.cons_append]
      · rw [RouteFrame.compile_append]
        exact correct
    · rw [List.getElem?_append_right (by rw [len]; omega), List.getElem?_singleton] at found
      by_cases here : cut - (outer.collect []).length = 0
      · have atEnd : cut = top.length := by rw [len] at here; omega
        have entryEq : (frame,old) = entry := by simpa [here] using found
        subst entry
        refine ⟨[], ?_, same⟩
        rw [atEnd, List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _)]
        rfl
      · simp [here] at found

/-- A directory is tied to the particular persistent snapshot supplying the summaries. -/
structure IndexedRoute.Directory (cache : IndexedRoute n k) where
  rows : Array (RouteFrame n k × Summary k)
  layout : rows = (cache.trace.collect []).toArray

def IndexedRoute.directory (cache : IndexedRoute n k) : cache.Directory :=
  ⟨(cache.trace.collect []).toArray, rfl⟩

variable {cache : IndexedRoute n k}

theorem IndexedRoute.Directory.size (dir : cache.Directory) : dir.rows.size = cache.length := by
  simp only [dir.layout, List.size_toArray, RouteTrace.collect_length, cache.lengthEq]

def IndexedRoute.Directory.query (dir : cache.Directory) (cut : Nat) (v : Vector Bool k) (exit : RouteExit n) : Option Bool :=
  dir.rows[cut]?.bind fun entry => entry.1.readExit entry.2 v.get exit

theorem IndexedRoute.queryAt_exact (cache : IndexedRoute n k) {program : NamedNetwork n k}
    (leaf : Prepared program) (same : cache.trace.start.Same leaf.view.summary) (v : Vector Bool k)
    (legal : cache.root.Accepts v.get) (cut : Nat) (bound : cut ≤ cache.length) (exit : RouteExit n)
    (entry : RouteFrame n k × Summary k) (occurs : (cache.trace.collect [])[cut]? = some entry) :
    let frames := cache.trace.frames.reverse
    let whole := (RouteFrame.path frames).apply leaf
    entry.1.readExit entry.2 (cache.readCut cut bound v.get).get exit =
      whole.view.query v.get ((RouteFrame.path (frames.take cut)).address (entry.1.exitAddress exit)) := by
  obtain ⟨tail, split, correct⟩ := cache.trace.collect_exact cache.validTrace leaf.view.summary same cut entry occurs
  have inside : cut ≤ cache.trace.frames.reverse.length := by simpa only [List.length_reverse, cache.lengthEq] using bound
  have leafView : (RouteFrame.path tail |>.apply leaf).view.summary = (RouteFrame.compile leaf.view.summary tail).1 := by
    rw [RouteFrame.compile_summary, WitnessPath.prepareRoute_summary, WitnessPath.apply_summary]
  have legalAt := RouteFrame.compile_take_accepts cache.trace.frames.reverse leaf.view.summary cut inside v.get
    ((cache.root_exact leaf.view.summary same _).mp legal)
  rw [← cache.readCut_exact leaf.view.summary same cut bound v.get legal, split, RouteFrame.compile, ← leafView] at legalAt
  dsimp only
  have original := cache.readCut_query leaf same cut bound v.get legal (entry.1.exitAddress exit)
  rw [← original]
  have splitQuery (frames : List (RouteFrame n k)) (shape : frames = entry.1 :: tail) :
      entry.1.readExit entry.2 (cache.readCut cut bound v.get).get exit =
        ((RouteFrame.path frames).apply leaf).view.query (cache.readCut cut bound v.get).get (entry.1.exitAddress exit) := by
    subst frames
    rw [RouteFrame.apply_cons]
    exact entry.1.readExit_exact ((RouteFrame.path tail).apply leaf) entry.2
      (by simpa only [leafView] using correct) (cache.readCut cut bound v.get).get legalAt exit
  exact splitQuery _ split

theorem IndexedRoute.Directory.query_exact (dir : cache.Directory) {program : NamedNetwork n k}
    (leaf : Prepared program) (same : cache.trace.start.Same leaf.view.summary) (v : Vector Bool k)
    (legal : cache.root.Accepts v.get) (cut : Nat) (bound : cut ≤ cache.length) (exit : RouteExit n)
    (entry : RouteFrame n k × Summary k) (found : dir.rows[cut]? = some entry) :
    let frames := cache.trace.frames.reverse
    let whole := (RouteFrame.path frames).apply leaf
    dir.query cut (cache.readCut cut bound v.get) exit =
      whole.view.query v.get ((RouteFrame.path (frames.take cut)).address (entry.1.exitAddress exit)) := by
  have occurs : (cache.trace.collect [])[cut]? = some entry := by simpa only [dir.layout, List.getElem?_toArray] using found
  simpa only [query, found, Option.some_bind] using cache.queryAt_exact leaf same v legal cut bound exit entry occurs

/-- The payload identities and exits survive sharing a cut assignment. -/
def IndexedRoute.Directory.queryBatch (dir : cache.Directory) (pending : List (Nat × (α × RouteExit n)))
    (v : Vector Bool k) (inside : ∀ q ∈ pending, q.1 < cache.length) : List ((Nat × (α × RouteExit n)) × Option Bool) × Nat :=
  let result := cache.tree.readBatch pending v
    (fun q member => ⟨Nat.zero_le _, Nat.le_trans (Nat.le_of_lt (inside q member)) cache.covered⟩)
  (result.1.map fun (request, incoming) => (request, dir.query request.1 incoming request.2.2), result.2)

theorem IndexedRoute.Directory.queryBatch_exact (dir : cache.Directory) {program : NamedNetwork n k}
    (leaf : Prepared program) (same : cache.trace.start.Same leaf.view.summary) (v : Vector Bool k)
    (legal : cache.root.Accepts v.get) (pending : List (Nat × (α × RouteExit n)))
    (inside : ∀ q ∈ pending, q.1 < cache.length) :
    let frames := cache.trace.frames.reverse
    let whole := (RouteFrame.path frames).apply leaf
    (dir.queryBatch pending v inside).1.Perm (pending.attach.map fun ⟨q, member⟩ =>
      let entry := dir.rows[q.1]'(by rw [dir.size]; exact inside q member)
      let address := (RouteFrame.path (frames.take q.1)).address (entry.1.exitAddress q.2.2)
      (q, whole.view.query v.get address)) := by
  let format := fun (result : (Nat × (α × RouteExit n)) × Vector Bool k) =>
    (result.1, dir.query result.1.1 result.2 result.1.2.2)
  have batchFit : ∀ q ∈ pending, 0 ≤ q.1 ∧ q.1 ≤ cache.capacity :=
    fun q member => ⟨Nat.zero_le _, Nat.le_trans (Nat.le_of_lt (inside q member)) cache.covered⟩
  refine ((cache.tree.readBatch_exact cache.validTree pending v batchFit).map format).trans (.of_eq ?_)
  rw [List.map_map]
  apply List.map_congr_left
  intro ⟨q, member⟩ _
  have atRow : q.1 < dir.rows.size := by rw [dir.size]; exact inside q member
  have found := Array.getElem?_eq_getElem atRow
  exact congrArg (Prod.mk q) (dir.query_exact leaf same v legal q.1 (Nat.le_of_lt (inside q member)) q.2.2 _ found)

theorem IndexedRoute.Directory.queryBatch_count (dir : cache.Directory) (pending : List (Nat × (α × RouteExit n)))
    (v : Vector Bool k) (inside : ∀ q ∈ pending, q.1 < cache.length) :
    (dir.queryBatch pending v inside).2 ≤ cutApplicationBudget pending.length cache.height 1 := by
  have fits (q : Nat × (α × RouteExit n)) (member : q ∈ pending) : q.1 < cache.capacity :=
    Nat.lt_of_lt_of_le (inside q member) cache.covered
  have left : pending.filter (fun q => decide (q.1 < cache.capacity)) = pending := by
    apply List.filter_eq_self.mpr
    intro q member
    exact decide_eq_true (fits q member)
  have right : pending.filter (fun q => !decide (q.1 < cache.capacity)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q member
    simp [fits q member]
  simpa only [queryBatch, left, right, List.isEmpty_nil, if_true, Nat.add_zero] using cache.tree.readBatch_count pending v
    (fun q member => ⟨Nat.zero_le _, Nat.le_of_lt (fits q member)⟩)

end CVLab.HighLifeRowBlocks.Clause
