import CVLab.HighLifeWitnessMemo
import CVLab.HighLifeRoutePatch

namespace CVLab.HighLifeRowBlocks.Clause

variable {n k : Nat}

private theorem RouteTrace.top_closed (trace : RouteTrace n k) (valid : trace.Valid) : trace.top.Closed := by
  induction trace with
  | root => exact valid
  | step old frame transfer outer ih => exact ih valid.2.1

theorem IndexedRoute.root_closed (cache : IndexedRoute n k) : cache.root.Closed := by
  rw [cache.rootEq]
  exact cache.trace.top_closed cache.validTrace

/-- A memo for a fixed set of boundary bits at a specific cut of a persistent route. -/
structure IndexedRoute.CutMemo (cache : IndexedRoute n k) (cut : Nat) (inside : cut ≤ cache.length)
    (outputs : List (Fin k)) where
  memo : WitnessMemo k
  length : memo.plan.rows.length = outputs.length
  meaning : ∀ v, cache.root.Accepts v →
    memo.plan.read (memo.plan.input v) = outputs.map (cache.readCut cut inside v).get

def IndexedRoute.prepareCutMemo (cache : IndexedRoute n k) (cut : Nat) (inside : cut ≤ cache.length)
    (outputs : List (Fin k)) : cache.CutMemo cut inside outputs :=
  let lo := Nat.zero_le cut
  let hi := Nat.le_trans inside cache.covered
  let transfer := (cache.tree.toCut cut lo hi).1
  ⟨WitnessMemo.prepare (transfer.project cache.root outputs),
    by simp [WitnessMemo.prepare, WitnessTransfer.project],
    fun v legal => by
      rw [WitnessMemo.prepare, transfer.project_exact cache.root cache.root_closed outputs v legal]
      exact congrArg (fun f => outputs.map f) (cache.tree.readCut_exact cut lo hi v).symm⟩

theorem IndexedRoute.prepareCutMemo_minimal (cache : IndexedRoute n k) (cut : Nat) (inside : cut ≤ cache.length)
    (outputs : List (Fin k)) (other : List (Fin k))
    (enough : ∀ a b, cache.root.Accepts a → cache.root.Accepts b → (∀ i ∈ other, a i = b i) →
      outputs.map (cache.readCut cut inside a).get = outputs.map (cache.readCut cut inside b).get) :
    (cache.prepareCutMemo cut inside outputs).memo.key.length ≤ other.length := by
  let hi := Nat.le_trans inside cache.covered
  let transfer := (cache.tree.toCut cut (Nat.zero_le _) hi).1
  exact (transfer.minimalKey_exact cache.root cache.root_closed outputs).2 other (fun a b goodA goodB agreement => by
    rw [← cache.tree.readCut_exact cut (Nat.zero_le _) hi a, ← cache.tree.readCut_exact cut (Nat.zero_le _) hi b]
    exact enough a b goodA goodB agreement)

variable {cache : IndexedRoute n k} {cut : Nat} {inside : cut ≤ cache.length} {outputs : List (Fin k)}

structure IndexedRoute.CutMemo.Read (cache : IndexedRoute n k) (cut : Nat) (inside : cut ≤ cache.length)
    (outputs : List (Fin k)) where
  step : WitnessMemo.Read k
  length : step.cache.plan.rows.length = outputs.length
  meaning : ∀ v, cache.root.Accepts v →
    step.cache.plan.read (step.cache.plan.input v) = outputs.map (cache.readCut cut inside v).get

def IndexedRoute.CutMemo.Read.resume (run : IndexedRoute.CutMemo.Read cache cut inside outputs) : cache.CutMemo cut inside outputs :=
  ⟨run.step.cache, run.length, run.meaning⟩

def IndexedRoute.CutMemo.read (state : cache.CutMemo cut inside outputs) (v : Fin k → Bool) (_legal : cache.root.Accepts v) :
    IndexedRoute.CutMemo.Read cache cut inside outputs :=
  let step := state.memo.read v
  ⟨step, by rw [WitnessMemo.read_plan, state.length], fun u good => by
    have exactPlan : step.cache.plan = state.memo.plan := state.memo.read_plan v
    rw [exactPlan, state.meaning u good]⟩

theorem IndexedRoute.CutMemo.read_exact (state : cache.CutMemo cut inside outputs) (v : Fin k → Bool) (legal : cache.root.Accepts v) :
    (state.read v legal).step.values = outputs.map (cache.readCut cut inside v).get := by
  change (state.memo.read v).values = _
  rw [state.memo.read_exact v, state.meaning v legal]

theorem IndexedRoute.CutMemo.read_cost (state : cache.CutMemo cut inside outputs) (v : Fin k → Bool) (legal : cache.root.Accepts v) :
    let step := (state.read v legal).step
    (step.hit = true → step.cache = state.memo ∧ step.rows = 0 ∧ step.nodes = 0) ∧
      (step.hit = false → step.rows = outputs.length ∧ step.nodes = state.memo.key.length+1) := by
  simpa only [read, state.length] using state.memo.read_cost v

/-- Admission precedes projection and lookup. A rejected request cannot change the memo. -/
@[nospecialize] def IndexedRoute.CutMemo.readChecked (state : cache.CutMemo cut inside outputs) (v : Fin k → Bool) :
    Option (IndexedRoute.CutMemo.Read cache cut inside outputs) :=
  if ok : cache.root.check v = true then some (state.read v ((cache.root.check_exact v).mp ok)) else none

theorem IndexedRoute.CutMemo.readChecked_exact (state : cache.CutMemo cut inside outputs) (v : Fin k → Bool) :
    (state.readChecked v).isSome = cache.root.check v := by
  unfold readChecked
  split
  · rename_i yes; simp [yes]
  · rename_i no; simp [Bool.eq_false_iff.mpr no]

/-- A successful indexed read agrees with fresh ordered factors of the same route. -/
theorem IndexedRoute.CutMemo.read_fresh (state : cache.CutMemo cut inside outputs) (leaf : Summary k)
    (same : cache.trace.start.Same leaf) (v : Fin k → Bool) (legal : cache.root.Accepts v) :
    (state.read v legal).step.values = outputs.map (WitnessTransfer.replay v
      ((RouteFrame.compile leaf cache.trace.frames.reverse).2.take cut)) := by
  rw [state.read_exact v legal, cache.readCut_exact leaf same cut inside v legal]

/-- Reuse the original readout when the prefix agrees and every new legal input was already legal. -/
def IndexedRoute.CutMemo.move (state : cache.CutMemo cut inside outputs) (new : Summary k) (closed : new.Closed)
    (edit : IndexedRoute.Edit n k) (agrees : edit = cache.replace new closed) (fits : cut ≤ edit.cache.length)
    (admitted : ∀ v, edit.cache.root.Accepts v → cache.root.Accepts v) (prior : cut ≤ cache.length-edit.closures) :
    edit.cache.CutMemo cut fits outputs :=
  ⟨state.memo, state.length, fun v good => by
    rw [state.meaning v (admitted v good)]
    subst edit
    rw [cache.replace_prefix new closed cut inside v prior]⟩

/-- Check the two sufficient conditions on an already computed edit before sharing the old trie. -/
def IndexedRoute.CutMemo.tryMove (state : cache.CutMemo cut inside outputs) (new : Summary k) (closed : new.Closed)
    (edit : IndexedRoute.Edit n k) (agrees : edit = cache.replace new closed) (fits : cut ≤ edit.cache.length) :
    Option (edit.cache.CutMemo cut fits outputs) :=
  if prior : cut ≤ cache.length-edit.closures then
    if stable : edit.cache.root.implies cache.root = true then
      some (state.move new closed edit agrees fits
        ((Summary.implies_exact edit.cache.root_closed cache.root_closed).mp stable) prior)
    else none
  else none

theorem IndexedRoute.CutMemo.tryMove_exact (state : cache.CutMemo cut inside outputs) (new : Summary k) (closed : new.Closed)
    (edit : IndexedRoute.Edit n k) (agrees : edit = cache.replace new closed) (fits : cut ≤ edit.cache.length) :
    (state.tryMove new closed edit agrees fits).isSome = true ↔
      cut ≤ cache.length-edit.closures ∧ (∀ v, edit.cache.root.Accepts v → cache.root.Accepts v) := by
  unfold tryMove
  split
  · rename_i prior
    split
    · rename_i stable
      exact ⟨fun _ => ⟨prior, (Summary.implies_exact edit.cache.root_closed cache.root_closed).mp stable⟩, fun _ => rfl⟩
    · rename_i differs
      exact ⟨fun no => Bool.noConfusion no, fun ok => (differs ((Summary.implies_exact edit.cache.root_closed cache.root_closed).mpr ok.2)).elim⟩
  · rename_i outside
    exact ⟨fun no => Bool.noConfusion no, fun ok => (outside ok.1).elim⟩

theorem IndexedRoute.CutMemo.tryMove_keeps (state : cache.CutMemo cut inside outputs) (new : Summary k) (closed : new.Closed)
    (edit : IndexedRoute.Edit n k) (agrees : edit = cache.replace new closed) (fits : cut ≤ edit.cache.length)
    (saved : edit.cache.CutMemo cut fits outputs) (found : state.tryMove new closed edit agrees fits = some saved) :
    saved.memo = state.memo := by
  unfold tryMove at found
  split at found
  · split at found
    · have equal := Option.some.inj found
      subst saved
      rfl
    · contradiction
  · contradiction

end CVLab.HighLifeRowBlocks.Clause
