import CVLab.HighLifeIndexedWitnessMemo
import CVLab.HighLifeWitnessFiberMemo

namespace CVLab.HighLifeRowBlocks.Clause

variable {n k : Nat}

/-- An old answer trie, a lazy certificate trie, and an exact memo in the new snapshot. -/
structure IndexedRoute.FiberMemo (cache : IndexedRoute n k) (cut : Nat) (fits : cut ≤ cache.length)
    (outputs : List (Fin k)) where
  plan : ProjectedWitness k
  guard : WitnessFiberGuard plan cache.root
  fallback : cache.CutMemo cut fits outputs
  samePlan : fallback.memo.plan = plan

/-- The new prefix is compiled once, including when a factor in the prefix changed. -/
def IndexedRoute.prepareFiberMemo (cache : IndexedRoute n k) (cut : Nat) (fits : cut ≤ cache.length)
    (outputs : List (Fin k)) {prior : IndexedRoute n k} {before : cut ≤ prior.length}
    (old : prior.CutMemo cut before outputs) : cache.FiberMemo cut fits outputs :=
  let fallback := cache.prepareCutMemo cut fits outputs
  ⟨fallback.memo.plan, WitnessFiberGuard.prepare fallback.memo.plan cache.root old.memo, fallback, rfl⟩

variable {cache : IndexedRoute n k} {cut : Nat} {fits : cut ≤ cache.length} {outputs : List (Fin k)}

structure IndexedRoute.FiberMemo.Read (cache : IndexedRoute n k) (cut : Nat) (fits : cut ≤ cache.length)
    (outputs : List (Fin k)) (v : Fin k → Bool) where
  state : cache.FiberMemo cut fits outputs
  values : List Bool
  reused : Bool
  checks : Nat
  guardNodes : Nat
  fallbackRows : Nat
  fallbackNodes : Nat
  sound : values = outputs.map (cache.readCut cut fits v).get

@[nospecialize] def IndexedRoute.FiberMemo.read (state : cache.FiberMemo cut fits outputs) (v : Fin k → Bool)
    (legal : cache.root.Accepts v) : Read cache cut fits outputs v :=
  let checked := state.guard.inspect cache.root_closed v legal
  let learned := {state with guard := checked.guard}
  match found : checked.answer with
  | some answer => ⟨learned, answer, true, checked.checks, checked.nodes, 0, 0, by
      rw [checked.sound answer found, ← state.samePlan, state.fallback.meaning v legal]⟩
  | none =>
    let value := state.fallback.read v legal
    have keepPlan : value.resume.memo.plan = state.plan := (state.fallback.memo.read_plan v).trans state.samePlan
    ⟨{learned with fallback := value.resume, samePlan := keepPlan}, value.step.values, false, checked.checks, checked.nodes,
      value.step.rows, value.step.nodes, state.fallback.read_exact v legal⟩

theorem IndexedRoute.FiberMemo.read_exact (state : cache.FiberMemo cut fits outputs) (v : Fin k → Bool)
    (legal : cache.root.Accepts v) : (state.read v legal).values = outputs.map (cache.readCut cut fits v).get :=
  (state.read v legal).sound

theorem IndexedRoute.FiberMemo.read_reuse (state : cache.FiberMemo cut fits outputs) (v : Fin k → Bool)
    (legal : cache.root.Accepts v) (answer : List Bool) (found : state.guard.old.lookup (state.guard.key.map v) = some answer) :
    (state.read v legal).reused = true ↔
      ∀ w, cache.root.Accepts w → state.guard.key.map w = state.guard.key.map v →
        outputs.map (cache.readCut cut fits w).get = answer := by
  have exposed := state.guard.inspect_answer cache.root_closed v legal
  rw [found, Option.some_bind] at exposed
  have criterion := state.plan.checkFiber_exact cache.root cache.root_closed state.guard.key v legal answer
  have safe : state.plan.checkFiber cache.root state.guard.key v answer = true ↔
      ∀ w, cache.root.Accepts w → state.guard.key.map w = state.guard.key.map v →
        outputs.map (cache.readCut cut fits w).get = answer := by
    rw [criterion]
    constructor <;> intro h w good same
    · have agrees := h w good same
      rw [← state.samePlan, state.fallback.meaning w good] at agrees
      exact agrees
    · rw [← state.samePlan, state.fallback.meaning w good]
      exact h w good same
  rw [← safe]
  unfold read
  dsimp only
  split
  · rename_i prior saved
    rw [exposed] at saved
    by_cases yes : state.plan.checkFiber cache.root state.guard.key v answer = true
    · simp [yes]
    · simp [yes] at saved
  · rename_i absent
    rw [exposed] at absent
    by_cases yes : state.plan.checkFiber cache.root state.guard.key v answer = true
    · simp [yes] at absent
    · simp [yes]

theorem IndexedRoute.FiberMemo.read_cost (state : cache.FiberMemo cut fits outputs) (v : Fin k → Bool)
    (legal : cache.root.Accepts v) :
    let step := state.read v legal
    step.checks ≤ 1 ∧ step.guardNodes = step.checks*(state.guard.key.length+1) ∧
      (step.reused = true → step.fallbackRows = 0 ∧ step.fallbackNodes = 0) := by
  have budget := state.guard.inspect_cost cache.root_closed v legal
  have one : (state.guard.inspect cache.root_closed v legal).checks ≤ 1 := by rw [budget.1]; split <;> decide
  unfold read
  dsimp only
  split
  · exact ⟨one,budget.2,fun _ => ⟨rfl,rfl⟩⟩
  · exact ⟨one,budget.2,fun wrong => Bool.noConfusion wrong⟩

theorem IndexedRoute.FiberMemo.read_revisit (state : cache.FiberMemo cut fits outputs) (v w : Fin k → Bool)
    (legalV : cache.root.Accepts v) (legalW : cache.root.Accepts w) (same : state.guard.key.map w = state.guard.key.map v) :
    ((state.read v legalV).state.read w legalW).checks = 0 := by
  have step := state.guard.inspect_revisit cache.root_closed v w legalV legalW same
  have checks (memo : cache.FiberMemo cut fits outputs) :
      (memo.read w legalW).checks = (memo.guard.inspect cache.root_closed w legalW).checks := by
    unfold read
    dsimp only
    split <;> rfl
  rw [checks]
  unfold read
  dsimp only
  split <;> exact step

/-- Root admission happens before either cache is queried or extended. -/
@[nospecialize] def IndexedRoute.FiberMemo.readChecked (state : cache.FiberMemo cut fits outputs) (v : Fin k → Bool) :
    Option (Read cache cut fits outputs v) :=
  if accepted : cache.root.check v = true then some (state.read v ((cache.root.check_exact v).mp accepted)) else none

theorem IndexedRoute.FiberMemo.readChecked_exact (state : cache.FiberMemo cut fits outputs) (v : Fin k → Bool) :
    (state.readChecked v).isSome = cache.root.check v := by
  unfold readChecked
  split
  · rename_i legal; simp [legal]
  · rename_i illegal; simp [Bool.eq_false_iff.mpr illegal]

end CVLab.HighLifeRowBlocks.Clause
