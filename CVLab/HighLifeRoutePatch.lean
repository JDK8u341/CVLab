import CVLab.HighLifeRouteTrace
import CVLab.HighLifeTransferRange

namespace CVLab.HighLifeRowBlocks.Clause

variable {n k : Nat}

def RouteTrace.edge (trace : RouteTrace n k) := WitnessTransfer.edgeOf trace.factors.reverse.toArray

private theorem RouteTrace.patch_edge (trail : RouteTrace n k) {edit : RouteTrace.Edit n k} (length : Nat)
    (size : trail.factors.length = length) (budget : edit.factors.length ≤ length)
    (factors : edit.trace.factors = edit.factors ++ trail.factors.drop edit.factors.length) (i : Nat) :
    edit.trace.edge i =
      if length-edit.factors.length ≤ i ∧ i < length then
        WitnessTransfer.edgeOf edit.factors.reverse.toArray (i-(length-edit.factors.length))
      else trail.edge i := by
  let start := length-edit.factors.length
  have startBound : start ≤ length := Nat.sub_le _ _
  have firstLength : (trail.factors.reverse.take start).length = start := by
    simpa only [List.length_take, List.length_reverse, size] using Nat.min_eq_left startBound
  have changed : edit.trace.factors.reverse = trail.factors.reverse.take start ++ edit.factors.reverse := by
    rw [factors, List.reverse_append, List.reverse_drop, size]
  unfold edge WitnessTransfer.edgeOf
  simp only [List.getElem?_toArray, changed]
  change _ = if start ≤ i ∧ i < length then _ else _
  by_cases below : i < start
  · rw [if_neg (by omega), List.getElem?_append_left (by simpa only [firstLength] using below),
      List.getElem?_take_of_lt below]
  · rw [List.getElem?_append_right (by rw [firstLength]; omega), firstLength]
    by_cases inside : i < length
    · rw [if_pos ⟨Nat.le_of_not_gt below, inside⟩]
    · have oldOut : trail.factors.reverse.length ≤ i := by rw [List.length_reverse, size]; omega
      have newOut : edit.factors.reverse.length ≤ i-start := by rw [List.length_reverse]; dsimp [start]; omega
      rw [if_neg (by omega), List.getElem?_eq_none oldOut, List.getElem?_eq_none newOut]

/-- A persistent leaf-to-root trace with an ordered index for root-to-leaf reads. -/
structure IndexedRoute (n k : Nat) where
  trace : RouteTrace n k
  root : Summary k
  length : Nat
  height : Nat
  capacity : Nat
  tree : TransferIndex (fun _ => k) 0 capacity height
  validTrace : trace.Valid
  rootEq : root = trace.top
  lengthEq : length = trace.frames.length
  covered : length ≤ capacity
  validTree : tree.Valid
  edges : ∀ i, i < capacity → ∀ fallback, tree.edgeAt i fallback = trace.edge i

def IndexedRoute.prepare (frames : List (RouteFrame n k)) (leaf : Summary k) (closed : leaf.Closed) : IndexedRoute n k :=
  let trail := RouteTrace.prepare leaf frames.reverse
  let height := NamedBalancedFold.levels frames.length
  let factors := trail.factors.reverse.toArray
  let indexed := TransferIndex.build (WitnessTransfer.edgeOf factors) 0 height
  { trace := trail
    root := trail.top
    length := frames.length
    height := height
    capacity := indexed.1
    tree := indexed.2
    validTrace := RouteTrace.prepare_valid leaf closed _
    rootEq := rfl
    lengthEq := by simp [trail]
    covered := by
      rw [indexed.2.span, Nat.zero_add]
      exact NamedBalancedFold.levels_bound _
    validTree := TransferIndex.build_valid trail.edge 0 height
    edges := fun i inside fallback => TransferIndex.build_edge trail.edge 0 height i (Nat.zero_le _) inside fallback }

@[simp] theorem IndexedRoute.prepare_frames (frames : List (RouteFrame n k)) (leaf : Summary k) (closed : leaf.Closed) :
    (prepare frames leaf closed).trace.frames.reverse = frames := by simp [prepare]

@[simp] theorem IndexedRoute.prepare_start (frames : List (RouteFrame n k)) (leaf : Summary k) (closed : leaf.Closed) :
    (prepare frames leaf closed).trace.start = leaf := by simp [prepare]

structure IndexedRoute.Edit (n k : Nat) where
  cache : IndexedRoute n k
  closures : Nat
  joins : Nat

/-- Stop at the first equivalent interface, and replace precisely the suffix crossed by the update. -/
def IndexedRoute.replace (cache : IndexedRoute n k) (next : Summary k) (closed : next.Closed) : Edit n k :=
  let updated := cache.trace.update cache.root next
  let delta := updated.factors.reverse.toArray
  let size := delta.size
  let start := cache.length-size
  let replacement := fun i => WitnessTransfer.edgeOf delta (i-start)
  let patched := cache.tree.replaceRange start cache.length replacement
  have properties := cache.trace.update_exact cache.validTrace cache.root next cache.rootEq closed
  have count : updated.factors.length ≤ cache.length := by
    simpa only [RouteTrace.factors_length, cache.lengthEq] using properties.2.2.2.2.1
  { cache :=
      { cache with
        trace := updated.trace
        root := updated.top
        tree := patched.1
        validTrace := properties.1
        rootEq := properties.2.2.2.1
        lengthEq := cache.lengthEq.trans (congrArg List.length properties.2.2.1).symm
        validTree := cache.tree.replaceRange_valid cache.validTree _ _ _
        edges := by
          intro i inside fallback
          rw [TransferIndex.replaceRange_edge _ _ _ _ _ _ (Nat.zero_le _) inside, cache.edges i inside]
          symm
          simpa only [replacement, delta, start, size, List.size_toArray, List.length_reverse] using
            cache.trace.patch_edge cache.length (by simp [cache.lengthEq]) count properties.2.2.2.2.2 i }
    closures := size
    joins := patched.2 }

@[simp] theorem IndexedRoute.replace_length (cache : IndexedRoute n k) (next : Summary k) (closed : next.Closed) :
    (cache.replace next closed).cache.length = cache.length := rfl

theorem IndexedRoute.replace_exact (cache : IndexedRoute n k) (next : Summary k) (closed : next.Closed) :
    let updated := cache.replace next closed
    updated.cache.trace.start.Same next ∧ updated.cache.trace.frames = cache.trace.frames ∧
      cache.trace.boundaryTrail.Visits next updated.closures ∧ updated.closures ≤ cache.length ∧
      updated.joins ≤ updated.closures-1+2*cache.height ∧ (updated.closures = 0 → updated.joins = 0) := by
  have result := cache.trace.update_exact cache.validTrace cache.root next cache.rootEq closed
  have visits := cache.trace.update_visits cache.validTrace cache.root next closed
  have count : (cache.trace.update cache.root next).factors.length ≤ cache.length := by
    simpa only [RouteTrace.factors_length, cache.lengthEq] using result.2.2.2.2.1
  dsimp [replace]
  simp only [List.size_toArray, List.length_reverse]
  refine ⟨result.2.1, result.2.2.1, visits, count, ?_, ?_⟩
  · have work := cache.tree.replaceRange_count (cache.length-(cache.trace.update cache.root next).factors.length)
      cache.length (fun i => WitnessTransfer.edgeOf (cache.trace.update cache.root next).factors.reverse.toArray
        (i-(cache.length-(cache.trace.update cache.root next).factors.length)))
    simpa only [Nat.min_eq_right cache.covered, Nat.max_eq_right (Nat.zero_le _), Nat.sub_sub_self count] using work
  · intro empty
    exact congrArg Prod.snd (cache.tree.replaceRange_empty _ _ _ (Or.inr (Or.inr (by omega))))

def IndexedRoute.readCut (cache : IndexedRoute n k) (cut : Nat) (inside : cut ≤ cache.length)
    (v : Fin k → Bool) : Vector Bool k := cache.tree.readCut cut (Nat.zero_le _) (Nat.le_trans inside cache.covered) v

theorem IndexedRoute.readCut_replay (cache : IndexedRoute n k) (cut : Nat) (inside : cut ≤ cache.length) (v : Fin k → Bool) :
    (cache.readCut cut inside v).get = WitnessTransfer.replay v (cache.trace.factors.reverse.take cut) := by
  have stored := cache.tree.readCut_serial cache.validTree cache.trace.edge
    (fun i _ hi => cache.edges i hi _) cut (Nat.zero_le _) (Nat.le_trans inside cache.covered) v
  have reference := WitnessTransfer.replay_take_run cache.trace.factors.reverse 0 cut v (by simpa [cache.lengthEq] using inside)
  exact TransferRun.unique stored (by simpa [RouteTrace.edge] using reference)

theorem IndexedRoute.root_exact (cache : IndexedRoute n k) (leaf : Summary k) (same : cache.trace.start.Same leaf) :
    cache.root.Same (RouteFrame.compile leaf cache.trace.frames.reverse).1 := by
  rw [cache.rootEq]
  exact (cache.trace.replay_exact cache.validTrace leaf same).1

theorem IndexedRoute.readCut_exact (cache : IndexedRoute n k) (leaf : Summary k) (same : cache.trace.start.Same leaf)
    (cut : Nat) (inside : cut ≤ cache.length) (v : Fin k → Bool) (legal : cache.root.Accepts v) :
    (cache.readCut cut inside v).get = WitnessTransfer.replay v
      ((RouteFrame.compile leaf cache.trace.frames.reverse).2.take cut) := by
  rw [readCut_replay]
  exact (cache.trace.replay_exact cache.validTrace leaf same).2.2 cut (cache.lengthEq ▸ inside) v (cache.rootEq ▸ legal)

theorem IndexedRoute.readCut_query (cache : IndexedRoute n k) {program : NamedNetwork n k}
    (leaf : Prepared program) (same : cache.trace.start.Same leaf.view.summary)
    (cut : Nat) (inside : cut ≤ cache.length) (v : Fin k → Bool) (legal : cache.root.Accepts v) (address : Address n) :
    let frames := cache.trace.frames.reverse
    let atCut := (RouteFrame.path (frames.drop cut)).apply leaf
    atCut.view.query (cache.readCut cut inside v).get address =
      ((RouteFrame.path frames).apply leaf).view.query v ((RouteFrame.path (frames.take cut)).address address) := by
  dsimp only
  rw [readCut_exact cache leaf.view.summary same cut inside v legal]
  exact RouteFrame.compile_cut_query _ leaf cut (by simpa [cache.lengthEq] using inside) v address

theorem IndexedRoute.replace_prefix (cache : IndexedRoute n k) (next : Summary k) (closed : next.Closed)
    (cut : Nat) (inside : cut ≤ cache.length) (v : Fin k → Bool)
    (prior : cut ≤ cache.length-(cache.replace next closed).closures) :
    (cache.readCut cut inside v).get = ((cache.replace next closed).cache.readCut cut inside v).get := by
  exact cache.tree.replaceRange_prefix cache.validTree cache.trace.edge (fun i _ hi => cache.edges i hi _)
    _ _ _ cut (Nat.zero_le _) (Nat.le_trans inside cache.covered) prior v

theorem IndexedRoute.replace_query (cache : IndexedRoute n k) {program : NamedNetwork n k}
    (leaf : Prepared program) (cut : Nat) (inside : cut ≤ cache.length) (v : Fin k → Bool)
    (legal : (cache.replace leaf.view.summary leaf.summary_closed).cache.root.Accepts v) (address : Address n) :
    let updated := (cache.replace leaf.view.summary leaf.summary_closed).cache
    let frames := cache.trace.frames.reverse
    let atCut := (RouteFrame.path (frames.drop cut)).apply leaf
    atCut.view.query (updated.readCut cut inside v).get address =
      ((RouteFrame.path frames).apply leaf).view.query v ((RouteFrame.path (frames.take cut)).address address) := by
  let updated := (cache.replace leaf.view.summary leaf.summary_closed).cache
  have correct := cache.replace_exact leaf.view.summary leaf.summary_closed
  have readAt (frames : List (RouteFrame n k)) (sameFrames : frames = updated.trace.frames.reverse) :
      ((RouteFrame.path (frames.drop cut)).apply leaf).view.query (updated.readCut cut inside v).get address =
        ((RouteFrame.path frames).apply leaf).view.query v ((RouteFrame.path (frames.take cut)).address address) := by
    subst frames
    exact updated.readCut_query leaf correct.1 cut inside v legal address
  exact readAt _ (congrArg List.reverse correct.2.1.symm)

end CVLab.HighLifeRowBlocks.Clause
