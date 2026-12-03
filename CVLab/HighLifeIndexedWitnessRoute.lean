import CVLab.HighLifeTransferIndex
import CVLab.NamedBalancedFold

namespace CVLab.HighLifeRowBlocks.Clause

/-- The selected route has a fixed interface width. Sibling widths may vary. -/
inductive RouteFrame (n k : Nat) where
  | left (a : Assembly k r k) {sibling : NamedNetwork n r} (ready : Prepared sibling)
  | right (a : Assembly l k k) {sibling : NamedNetwork n l} (ready : Prepared sibling)

def RouteFrame.attach (inner : WitnessPath n k k) : RouteFrame n k → WitnessPath n k k
  | .left a ready => .left a inner ready
  | .right a ready => .right a ready inner

def RouteFrame.prepare (child : Summary k) : RouteFrame n k → Summary k × WitnessTransfer k k
  | .left a ready =>
    let table := summarize (a.constraints child ready.view.summary) id
    (table.restrict a.keep,WitnessTransfer.fromBag table a.keep a.leftSlot)
  | .right a ready =>
    let table := summarize (a.constraints ready.view.summary child) id
    (table.restrict a.keep,WitnessTransfer.fromBag table a.keep a.rightSlot)

def RouteFrame.path : List (RouteFrame n k) → WitnessPath n k k
  | [] => .here
  | frame :: tail => frame.attach (path tail)

def RouteFrame.compile (leaf : Summary k) : List (RouteFrame n k) → Summary k × List (WitnessTransfer k k)
  | [] => (leaf,[])
  | frame :: tail =>
    let child := compile leaf tail
    let top := frame.prepare child.1
    (top.1,top.2 :: child.2)

theorem RouteFrame.compile_summary (frames : List (RouteFrame n k)) (leaf : Summary k) :
    (compile leaf frames).1 = ((path frames).prepareRoute leaf).summary := by
  induction frames with
  | nil => rfl
  | cons frame tail ih => cases frame <;> simp [compile,path,attach,prepare,WitnessPath.prepareRoute,ih]

theorem RouteFrame.compile_length (frames : List (RouteFrame n k)) (leaf : Summary k) :
    (compile leaf frames).2.length = frames.length := by
  induction frames with
  | nil => rfl
  | cons frame tail ih => simp [compile,ih]

theorem RouteFrame.path_append (front tail : List (RouteFrame n k)) :
    path (front ++ tail) = WitnessPath.compose (path tail) (path front) := by
  induction front with
  | nil => rfl
  | cons frame rest ih => cases frame <;> simp [path,attach,WitnessPath.compose,ih]

theorem RouteFrame.compile_append (front tail : List (RouteFrame n k)) (leaf : Summary k) :
    let suffix := compile leaf tail
    let prefixReady := compile suffix.1 front
    compile leaf (front ++ tail) = (prefixReady.1,prefixReady.2 ++ suffix.2) := by
  induction front with
  | nil => simp [compile]
  | cons frame rest ih => simp only [List.cons_append,compile,ih,List.cons_append]

def WitnessTransfer.replay (v : Fin k → Bool) (chain : List (WitnessTransfer k k)) : Fin k → Bool :=
  (chain.foldl (fun state step => Vector.ofFn (step.run state.get)) (Vector.ofFn v)).get

private theorem WitnessTransfer.replay_cons (v : Fin k → Bool) (step : WitnessTransfer k k) (tail : List (WitnessTransfer k k)) :
    replay v (step :: tail) = replay (step.run v) tail := by
  have snapshot (f : Fin k → Bool) : (Vector.ofFn f).get = f := funext (fun i => Vector.getElem_ofFn i.isLt)
  simp only [replay,List.foldl_cons,snapshot]

theorem WitnessTransfer.replay_append (v : Fin k → Bool) (first next : List (WitnessTransfer k k)) :
    replay v (first ++ next) = replay (replay v first) next := by
  have snapshot (bits : Vector Bool k) : Vector.ofFn bits.get = bits := by
    ext i h
    simp [Vector.get]
  simp only [replay, List.foldl_append, snapshot]

@[simp] theorem WitnessTransfer.replay_singleton (v : Fin k → Bool) (step : WitnessTransfer k k) :
    replay v [step] = step.run v := by
  rw [replay_cons, replay, List.foldl_nil]
  funext i
  exact Vector.getElem_ofFn i.isLt

theorem RouteFrame.compile_run (frames : List (RouteFrame n k)) (leaf : Summary k) (v : Fin k → Bool) :
    WitnessTransfer.replay v (compile leaf frames).2 = ((path frames).prepareRoute leaf).descend.run v := by
  induction frames generalizing v with
  | nil =>
    simp only [compile,path,WitnessPath.prepareRoute,WitnessTransfer.run_identity,WitnessTransfer.replay,List.foldl_nil]
    funext i
    exact Vector.getElem_ofFn i.isLt
  | cons frame tail ih =>
    cases frame <;> simp only [compile,path,attach,prepare,WitnessTransfer.replay_cons,compile_summary,WitnessPath.prepareRoute,
      WitnessTransfer.run_compose,ih]

def WitnessTransfer.edgeOf (factors : Array (WitnessTransfer k k)) (j : Nat) : WitnessTransfer k k :=
  match factors[j]? with
  | some transfer => transfer
  | none => WitnessTransfer.identity k

/-- Group the actual factors into a shared index, padding the last interval with identity when needed. -/
def RouteFrame.makeIndex (frames : List (RouteFrame n k)) (leaf : Summary k) (height : Nat) :
    Summary k × ((stop : Nat) × TransferIndex (fun _ => k) 0 stop height) :=
  let compiled := compile leaf frames
  (compiled.1,TransferIndex.build (WitnessTransfer.edgeOf compiled.2.toArray) 0 height)

abbrev RouteFrame.index (frames : List (RouteFrame n k)) (leaf : Summary k) :=
  makeIndex frames leaf (NamedBalancedFold.levels frames.length)

theorem RouteFrame.index_covers (frames : List (RouteFrame n k)) (leaf : Summary k) :
    frames.length ≤ (index frames leaf).2.1 := by
  rw [(index frames leaf).2.2.span,Nat.zero_add]
  exact NamedBalancedFold.levels_bound _

theorem RouteFrame.index_capacity (frames : List (RouteFrame n k)) (leaf : Summary k) (positive : 0 < frames.length) :
    (index frames leaf).2.1 < 2*frames.length := by
  rw [(index frames leaf).2.2.span,Nat.zero_add]
  change 2^NamedBalancedFold.levels frames.length < _
  unfold NamedBalancedFold.levels
  split
  · simp; omega
  · have someEdges : frames.length-1 ≠ 0 := by omega
    have bound := Nat.log2_self_le someEdges
    rw [Nat.pow_succ]
    omega

theorem WitnessTransfer.replay_take_run (factors : List (WitnessTransfer k k)) (a count : Nat) (v : Fin k → Bool)
    (inside : a+count ≤ factors.length) :
    TransferRun (width := fun _ => k) (WitnessTransfer.edgeOf factors.toArray) a v (a+count)
      (WitnessTransfer.replay v ((factors.drop a).take count)) := by
  induction count generalizing a v with
  | zero =>
    have get : (Vector.ofFn v).get = v := funext (fun i => Vector.getElem_ofFn i.isLt)
    simpa [WitnessTransfer.replay,get] using (TransferRun.here (edge := WitnessTransfer.edgeOf factors.toArray) (start := a) (input := v))
  | succ count rest =>
    have first : a < factors.length := by omega
    let step := factors[a]'first
    have atIndex : WitnessTransfer.edgeOf factors.toArray a = step := by
      simp [WitnessTransfer.edgeOf,Array.getElem?_eq_getElem (by simpa using first),step]
    have tail : (factors.drop a).take (count+1) = step :: (factors.drop (a+1)).take count := by
      rw [List.drop_eq_getElem_cons first,List.take_succ_cons]
    have move : a+(count+1) = (a+1)+count := by omega
    rw [tail,WitnessTransfer.replay_cons,move]
    apply TransferRun.append (middle := a+1) (middleValue := step.run v)
    · rw [← atIndex]
      exact TransferRun.step TransferRun.here
    · exact rest (a+1) (step.run v) (by omega)

theorem RouteFrame.index_exact (frames : List (RouteFrame n k)) (leaf : Summary k) (height cut : Nat)
    (lo : 0 ≤ cut) (hi : cut ≤ (makeIndex frames leaf height).2.1) (real : cut ≤ frames.length)
    (v : Fin k → Bool) :
    ((makeIndex frames leaf height).2.2.readCut cut lo hi v).get =
      WitnessTransfer.replay v ((compile leaf frames).2.take cut) := by
  let factors := (compile leaf frames).2
  let edge := WitnessTransfer.edgeOf factors.toArray
  let packed := makeIndex frames leaf height |>.2
  have valid : packed.2.Valid := TransferIndex.build_valid edge 0 height
  have runExact := packed.2.replay_order edge (fun j a b => TransferIndex.build_edge edge 0 height j a b (edge j)) cut lo hi v
  have reference := WitnessTransfer.replay_take_run factors 0 cut v (by simpa [factors,compile_length] using real)
  have agree := TransferRun.unique runExact (by simpa using reference)
  rw [TransferIndex.readCut_exact,TransferIndex.prefix_exact _ valid,agree]

theorem RouteFrame.compile_cut_query (frames : List (RouteFrame n k)) {program : NamedNetwork n k}
    (leaf : Prepared program) (cut : Nat) (inside : cut ≤ frames.length) (v : Fin k → Bool) (tail : Address n) :
    let target := (path (frames.drop cut)).apply leaf
    target.view.query (WitnessTransfer.replay v ((compile leaf.view.summary frames).2.take cut)) tail =
      ((path frames).apply leaf).view.query v ((path (frames.take cut)).address tail) := by
  dsimp only
  let front := frames.take cut
  let rest := frames.drop cut
  let target := (path rest).apply leaf
  have splitFrames : front ++ rest = frames := List.take_append_drop cut frames
  have length : (compile (compile leaf.view.summary rest).1 front).2.length = cut := by
    simp [compile_length,front,Nat.min_eq_left inside]
  have transfer : ((compile leaf.view.summary frames).2.take cut) = (compile (compile leaf.view.summary rest).1 front).2 := by
    rw [← splitFrames,compile_append,← length,List.take_left]
  have suffixSummary : (compile leaf.view.summary rest).1 = target.view.summary := by
    rw [compile_summary,WitnessPath.prepareRoute_summary,← WitnessPath.apply_summary]
  have viewEq : ((path frames).apply leaf).view = ((path front).apply target).view := by
    rw [← splitFrames,path_append,WitnessPath.apply_compose]
  rw [transfer,suffixSummary,compile_run,viewEq]
  rw [WitnessPath.prepareRoute_read,WitnessRoute.query]
  have snapshot (f : Fin k → Bool) : (Vector.ofFn f).get = f := funext (fun i => Vector.getElem_ofFn i.isLt)
  rw [snapshot]

theorem RouteFrame.index_cut_query (frames : List (RouteFrame n k)) {program : NamedNetwork n k}
    (leaf : Prepared program) (height cut : Nat) (hi : cut ≤ (makeIndex frames leaf.view.summary height).2.1)
    (inside : cut ≤ frames.length) (v : Fin k → Bool) (tail : Address n) :
    let indexed := makeIndex frames leaf.view.summary height |>.2.2
    let target := (path (frames.drop cut)).apply leaf
    target.view.query (indexed.readCut cut (Nat.zero_le _) hi v).get tail =
      ((path frames).apply leaf).view.query v ((path (frames.take cut)).address tail) := by
  dsimp only
  rw [index_exact frames leaf.view.summary height cut _ hi inside v]
  exact compile_cut_query frames leaf cut inside v tail

end CVLab.HighLifeRowBlocks.Clause
