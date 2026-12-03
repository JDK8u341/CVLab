import CVLab.HighLifeIndexedWitnessMemo
import CVLab.HighLifeWitnessRowMemo

namespace CVLab.HighLifeRowBlocks.Clause

variable {n k : Nat} {plan : ProjectedWitness k} {s : Summary k}

/-- Save the complete or partial row certificate only when an old answer is encountered. -/
structure WitnessRowGuard (plan : ProjectedWitness k) (s : Summary k) where
  key : List (Fin k)
  old : WitnessTrie (List Bool)
  kept : WitnessTrie CarriedWitnessRows
  valid : ∀ v, s.Accepts v → ∀ oldAnswer verdict, old.lookup (key.map v) = some oldAnswer →
    kept.lookup (key.map v) = some verdict → verdict = plan.classifyRows s key v oldAnswer

def WitnessRowGuard.prepare (plan : ProjectedWitness k) (s : Summary k) (old : WitnessMemo k) : WitnessRowGuard plan s :=
  ⟨old.key, old.trie, .empty, by simp [WitnessTrie.lookup]⟩

structure WitnessRowGuard.Step (plan : ProjectedWitness k) (s : Summary k) (v : Fin k → Bool) where
  guard : WitnessRowGuard plan s
  verdict : Option CarriedWitnessRows
  checks : Nat
  nodes : Nat
  sound : ∀ proofRows, verdict = some proofRows → proofRows.Sound (plan.read (plan.input v))

private theorem WitnessRowGuard.insert_valid (guard : WitnessRowGuard plan s) (closed : s.Closed) (v : Fin k → Bool)
    (legal : s.Accepts v) (oldAnswer : List Bool) (found : guard.old.lookup (guard.key.map v) = some oldAnswer) :
    ∀ w, s.Accepts w → ∀ answer verdict, guard.old.lookup (guard.key.map w) = some answer →
      (guard.kept.insert (plan.classifyRows s guard.key v oldAnswer) (guard.key.map v)).1.lookup (guard.key.map w) = some verdict →
        verdict = plan.classifyRows s guard.key w answer := by
  intro w good answer verdict prior certified
  rw [WitnessTrie.lookup_insert] at certified
  split at certified
  · rename_i same
    rw [same, found] at prior
    have answerEq := Option.some.inj prior
    subst answer
    exact (Option.some.inj certified).symm.trans (plan.classifyRows_congr s closed guard.key v w legal good same oldAnswer)
  · exact guard.valid w good answer verdict prior certified

@[nospecialize] def WitnessRowGuard.inspect (guard : WitnessRowGuard plan s) (closed : s.Closed) (v : Fin k → Bool)
    (legal : s.Accepts v) : Step plan s v :=
  let key := guard.key.map v
  match candidate : guard.old.lookup key with
  | none => ⟨guard, none, 0, 0, by simp⟩
  | some old =>
    have correct := plan.classifyRows_sound s closed guard.key v legal old
    match existing : guard.kept.lookup key with
    | some verdict => ⟨guard, some verdict, 0, 0, fun other same => by
        have known := (Option.some.inj same).symm.trans (guard.valid v legal old verdict candidate existing)
        rw [known]
        exact correct⟩
    | none =>
      let verdict := plan.classifyRows s guard.key v old
      let insert := guard.kept.insert verdict key
      ⟨{guard with kept := insert.1, valid := guard.insert_valid closed v legal old candidate},
        some verdict, 1, insert.2, fun other same => (Option.some.inj same) ▸ correct⟩

theorem WitnessRowGuard.inspect_exact (guard : WitnessRowGuard plan s) (closed : s.Closed) (v : Fin k → Bool)
    (legal : s.Accepts v) :
    (guard.inspect closed v legal).verdict = (guard.old.lookup (guard.key.map v)).map (plan.classifyRows s guard.key v) := by
  unfold inspect
  dsimp only
  split
  · rename_i absent; simp [absent]
  · rename_i old found
    split
    · rename_i verdict checked
      simp only [found, Option.map_some, guard.valid v legal old verdict found checked]
      rfl
    · simp [found]

theorem WitnessRowGuard.inspect_cost (guard : WitnessRowGuard plan s) (closed : s.Closed) (v : Fin k → Bool)
    (legal : s.Accepts v) :
    let step := guard.inspect closed v legal
    let key := guard.key.map v
    step.checks = (if (guard.old.lookup key).isSome && (guard.kept.lookup key).isNone then 1 else 0) ∧
      step.nodes = step.checks*(guard.key.length+1) := by
  unfold inspect
  dsimp only
  split
  · rename_i absent; simp [absent]
  · rename_i answer found
    split <;> rename_i tested <;> simp [found, tested, WitnessTrie.insert_count]

theorem WitnessRowGuard.inspect_keeps (guard : WitnessRowGuard plan s) (closed : s.Closed) (v : Fin k → Bool)
    (legal : s.Accepts v) (query : List Bool) (verdict : CarriedWitnessRows)
    (known : guard.kept.lookup query = some verdict) :
    (guard.inspect closed v legal).guard.kept.lookup query = some verdict := by
  unfold inspect
  dsimp only
  split
  · exact known
  · split
    · exact known
    · rename_i untested
      have different : query ≠ guard.key.map v := by
        intro same
        rw [same, untested] at known
        contradiction
      simpa only [WitnessTrie.lookup_insert, if_neg different] using known

theorem WitnessRowGuard.inspect_revisit (guard : WitnessRowGuard plan s) (closed : s.Closed)
    (v w : Fin k → Bool) (legalV : s.Accepts v) (legalW : s.Accepts w) (same : guard.key.map w = guard.key.map v) :
    ((guard.inspect closed v legalV).guard.inspect closed w legalW).checks = 0 := by
  rw [((guard.inspect closed v legalV).guard.inspect_cost closed w legalW).1]
  unfold inspect
  dsimp only
  split
  · rename_i absent
    simp [same, absent]
  · rename_i answer found
    split
    · rename_i certified known
      simp [same, known]
    · simp [same, WitnessTrie.lookup_insert]

structure IndexedRoute.RowFiberMemo (cache : IndexedRoute n k) (cut : Nat) (fits : cut ≤ cache.length)
    (outputs : List (Fin k)) where
  plan : ProjectedWitness k
  rowCount : Nat
  exactCount : rowCount = outputs.length
  guard : WitnessRowGuard plan cache.root
  fresh : cache.CutMemo cut fits outputs
  samePlan : fresh.memo.plan = plan

def IndexedRoute.prepareRowFiberMemo (cache : IndexedRoute n k) (cut : Nat) (fits : cut ≤ cache.length)
    (outputs : List (Fin k)) {prior : IndexedRoute n k} {before : cut ≤ prior.length}
    (old : prior.CutMemo cut before outputs) : cache.RowFiberMemo cut fits outputs :=
  let fresh := cache.prepareCutMemo cut fits outputs
  ⟨fresh.memo.plan, outputs.length, rfl, WitnessRowGuard.prepare fresh.memo.plan cache.root old.memo, fresh, rfl⟩

variable {cache : IndexedRoute n k} {cut : Nat} {fits : cut ≤ cache.length} {outputs : List (Fin k)}

structure IndexedRoute.RowFiberMemo.Read (cache : IndexedRoute n k) (cut : Nat) (fits : cut ≤ cache.length)
    (outputs : List (Fin k)) (v : Fin k → Bool) where
  state : cache.RowFiberMemo cut fits outputs
  values : List Bool
  checked : Nat
  guardNodes : Nat
  reusedRows : Nat
  freshRows : Nat
  freshNodes : Nat
  hit : Bool
  sound : values = outputs.map (cache.readCut cut fits v).get

private def IndexedRoute.RowFiberMemo.finish (state : cache.RowFiberMemo cut fits outputs) (v : Fin k → Bool)
    (legal : cache.root.Accepts v) (mask : WitnessRowMask) (sound : mask.Fits (state.plan.read (state.plan.input v)))
    (checks nodes : Nat) : Read cache cut fits outputs v :=
  have correct : mask.Fits (state.fresh.memo.plan.read (state.fresh.memo.plan.input v)) := by rw [state.samePlan]; exact sound
  let read := state.fresh.memo.readMasked v mask correct
  have stable : read.cache.plan = state.fresh.memo.plan := state.fresh.memo.readMasked_plan v mask correct
  let fresh : cache.CutMemo cut fits outputs := ⟨read.cache, by rw [stable, state.fresh.length],
    fun input good => by rw [stable]; exact state.fresh.meaning input good⟩
  ⟨{state with fresh := fresh, samePlan := stable.trans state.samePlan}, read.values, checks, nodes,
    if read.hit then 0 else state.rowCount-read.rows, read.rows, read.nodes, read.hit, by
      rw [state.fresh.memo.readMasked_exact v mask correct, state.fresh.meaning v legal]⟩

@[nospecialize] def IndexedRoute.RowFiberMemo.read (state : cache.RowFiberMemo cut fits outputs) (v : Fin k → Bool)
    (legal : cache.root.Accepts v) : Read cache cut fits outputs v :=
  let checked := state.guard.inspect cache.root_closed v legal
  let learned := {state with guard := checked.guard}
  match found : checked.verdict with
  | none => learned.finish v legal [] (WitnessRowMask.empty_fits _) checked.checks checked.nodes
  | some (.mixed mask) => learned.finish v legal mask (checked.sound (.mixed mask) found) checked.checks checked.nodes
  | some (.full values) =>
    have exactRows : values = state.plan.read (state.plan.input v) := checked.sound (.full values) found
    ⟨learned, values, checked.checks, checked.nodes, state.rowCount, 0, 0, false, by
      rw [exactRows, ← state.samePlan, state.fresh.meaning v legal]⟩

theorem IndexedRoute.RowFiberMemo.read_exact (state : cache.RowFiberMemo cut fits outputs) (v : Fin k → Bool)
    (legal : cache.root.Accepts v) : (state.read v legal).values = outputs.map (cache.readCut cut fits v).get :=
  (state.read v legal).sound

/-- A position is carried exactly when its previous value holds for every new input with that old key. -/
theorem IndexedRoute.RowFiberMemo.carry_exact (state : cache.RowFiberMemo cut fits outputs) (v : Fin k → Bool)
    (legal : cache.root.Accepts v) (old : List Bool) (found : state.guard.old.lookup (state.guard.key.map v) = some old)
    (i : Nat) (bit : Bool) :
    ((state.guard.inspect cache.root_closed v legal).verdict.bind fun verdict => verdict.mask[i]?) = some (some bit) ↔
      old[i]? = some bit ∧ ∀ w, cache.root.Accepts w → state.guard.key.map w = state.guard.key.map v →
        (outputs.map (cache.readCut cut fits w).get)[i]? = some bit := by
  rw [state.guard.inspect_exact cache.root_closed v legal, found]
  change (state.plan.classifyRows cache.root state.guard.key v old).mask[i]? = some (some bit) ↔ _
  rw [state.plan.classifyRows_mask, state.plan.keepRows_exact cache.root cache.root_closed state.guard.key v legal old i bit]
  apply and_congr_right
  intro _
  constructor <;> intro exactInFiber w good same
  · have result := exactInFiber w good same
    rw [← state.samePlan, state.fresh.meaning w good] at result
    exact result
  · rw [← state.samePlan, state.fresh.meaning w good]
    exact exactInFiber w good same

private theorem IndexedRoute.RowFiberMemo.finish_budget (state : cache.RowFiberMemo cut fits outputs) (v : Fin k → Bool)
    (legal : cache.root.Accepts v) (mask : WitnessRowMask) (sound : mask.Fits (state.plan.read (state.plan.input v)))
    (checks nodes : Nat) :
    let step := state.finish v legal mask sound checks nodes
    (step.hit = true → step.reusedRows = 0 ∧ step.freshRows = 0 ∧ step.freshNodes = 0) ∧
      (step.hit = false → step.freshRows = mask.missing outputs.length ∧ step.reusedRows + step.freshRows = outputs.length) := by
  have fitsPlan : mask.Fits (state.fresh.memo.plan.read (state.fresh.memo.plan.input v)) := by rw [state.samePlan]; exact sound
  have budget := state.fresh.memo.readMasked_cost v mask fitsPlan
  let evaluated := state.fresh.memo.readMasked v mask fitsPlan
  constructor
  · intro hit
    have good : evaluated.hit = true := hit
    obtain ⟨_,rows,nodes⟩ := budget.1 good
    change (if evaluated.hit then 0 else state.rowCount-evaluated.rows) = 0 ∧ evaluated.rows = 0 ∧ evaluated.nodes = 0
    simp only [good, if_true]
    exact ⟨True.intro, rows, nodes⟩
  · intro miss
    have no : evaluated.hit = false := miss
    have count := (budget.2 no).1
    rw [state.fresh.length] at count
    change evaluated.rows = mask.missing outputs.length at count
    have bound := mask.missing_le outputs.length
    change evaluated.rows = mask.missing outputs.length ∧
      (if evaluated.hit then 0 else state.rowCount-evaluated.rows) + evaluated.rows = outputs.length
    rw [no, state.exactCount]
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨count, by omega⟩

/-- On a new-key miss, the number of row evaluations is exactly the number lacking a certificate. -/
theorem IndexedRoute.RowFiberMemo.read_budget (state : cache.RowFiberMemo cut fits outputs) (v : Fin k → Bool)
    (legal : cache.root.Accepts v) :
    let verdict := (state.guard.inspect cache.root_closed v legal).verdict
    let step := state.read v legal
    (step.hit = true → step.reusedRows = 0 ∧ step.freshRows = 0 ∧ step.freshNodes = 0) ∧
      (step.hit = false → step.freshRows =
        (match verdict with | none => WitnessRowMask.missing outputs.length []
                            | some (.mixed mask) => mask.missing outputs.length
                            | some (.full _) => 0) ∧ step.reusedRows + step.freshRows = outputs.length) := by
  unfold read
  dsimp only
  split
  · rename_i absent
    simp only [absent]
    exact finish_budget _ _ _ _ _ _ _
  · rename_i mask found
    simp only [found]
    exact finish_budget _ _ _ _ _ _ _
  · rename_i answer found
    simp [found, state.exactCount]

theorem IndexedRoute.RowFiberMemo.read_revisit (state : cache.RowFiberMemo cut fits outputs) (v w : Fin k → Bool)
    (legalV : cache.root.Accepts v) (legalW : cache.root.Accepts w) (same : state.guard.key.map w = state.guard.key.map v) :
    ((state.read v legalV).state.read w legalW).checked = 0 := by
  have step := state.guard.inspect_revisit cache.root_closed v w legalV legalW same
  have checked (memo : cache.RowFiberMemo cut fits outputs) :
      (memo.read w legalW).checked = (memo.guard.inspect cache.root_closed w legalW).checks := by
    unfold read
    dsimp only
    split <;> rfl
  rw [checked]
  unfold read
  dsimp only
  split <;> exact step

@[nospecialize] def IndexedRoute.RowFiberMemo.readChecked (state : cache.RowFiberMemo cut fits outputs) (v : Fin k → Bool) :
    Option (Read cache cut fits outputs v) :=
  if accepted : cache.root.check v = true then some (state.read v ((cache.root.check_exact v).mp accepted)) else none

theorem IndexedRoute.RowFiberMemo.readChecked_exact (state : cache.RowFiberMemo cut fits outputs) (v : Fin k → Bool) :
    (state.readChecked v).isSome = cache.root.check v := by
  unfold readChecked
  split
  · rename_i legal; simp [legal]
  · rename_i illegal; simp [Bool.eq_false_iff.mpr illegal]

end CVLab.HighLifeRowBlocks.Clause
