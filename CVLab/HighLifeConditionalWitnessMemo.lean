import CVLab.HighLifeIndexedWitnessMemo
import CVLab.HighLifeWitnessRowMemo
import CVLab.HighLifeSparseWitnessSpecialize

namespace CVLab.HighLifeRowBlocks.Clause

variable {k n : Nat}

private def constantRow {p : Nat} (row : Bool × List (Fin p)) : Option Bool :=
  if row.2.isEmpty then some row.1 else none

private theorem WitnessTrie.empty_lookup (key : List Bool) : (WitnessTrie.empty : WitnessTrie α).lookup key = none := by
  cases key with
  | nil => rfl
  | cons bit _ => cases bit <;> rfl

/-- Rows with empty support can be filled directly, even if a prior snapshot had a different bit. -/
def ProjectedWitness.constantMask (plan : ProjectedWitness k) : WitnessRowMask :=
  plan.rows.map constantRow

theorem ProjectedWitness.constantMask_fits (plan : ProjectedWitness k) (bits : Vector Bool plan.key.length) :
    plan.constantMask.Fits (plan.read bits) := by
  intro i bit marked
  simp only [constantMask, ProjectedWitness.read, List.getElem?_map] at marked ⊢
  cases found : plan.rows[i]? with
  | none => simp [found] at marked
  | some row =>
    obtain ⟨fixed,slots⟩ := row
    simp only [found, Option.map_some, Option.some.injEq, constantRow, Prod.fst, Prod.snd] at marked ⊢
    cases slots <;> simp [constantRow] at marked ⊢
    exact marked

/-- The compiler marks exactly the positions whose value is constant throughout the inhabited fiber. -/
theorem ProjectedWitness.specialize_constant (plan : ProjectedWitness k) (s : Summary k) (closed : s.Closed)
    (outer : List (Fin k)) (v : Fin k → Bool) (legal : s.Accepts v) (pos : Nat) (bit : Bool) :
    (plan.specialize s outer v).constantMask[pos]? = some (some bit) ↔
      ∀ w, s.Accepts w → outer.map w = outer.map v → (plan.read (plan.input w))[pos]? = some bit := by
  let compiled := plan.specialize s outer v
  constructor
  · intro marked w good same
    have := compiled.constantMask_fits (compiled.input w) pos bit marked
    rwa [plan.specialize_exact s closed outer v w legal good same] at this
  · intro uniform
    obtain ⟨low,high,_⟩ := s.keyBounds_exact closed outer v legal
    have atLow := uniform _ low.1 low.2
    have atHigh := uniform _ high.1 high.2
    rw [← plan.specialize_exact s closed outer v _ legal low.1 low.2] at atLow
    rw [← plan.specialize_exact s closed outer v _ legal high.1 high.2] at atHigh
    change compiled.constantMask[pos]? = some (some bit)
    simp only [ProjectedWitness.read, List.getElem?_map] at atLow atHigh
    simp only [constantMask, List.getElem?_map]
    cases located : compiled.rows[pos]? with
    | none => simp [compiled, located] at atLow
    | some row =>
      obtain ⟨base, slots⟩ := row
      change compiled.rows[pos]? = some (base,slots) at located
      have atLo : (base || slots.any (compiled.input (s.keyBounds outer v).1).get) = bit := by
        have atLow : (compiled.rows[pos]?).map (fun r => r.1 || r.2.any (compiled.input (s.keyBounds outer v).1).get) = some bit := atLow
        simpa [located] using atLow
      have atHi : (base || slots.any (compiled.input (s.keyBounds outer v).2).get) = bit := by
        have atHigh : (compiled.rows[pos]?).map (fun r => r.1 || r.2.any (compiled.input (s.keyBounds outer v).2).get) = some bit := atHigh
        simpa [located] using atHigh
      cases slots with
      | nil => simpa [constantRow] using atLo
      | cons first tail =>
        have varying (slot : Fin compiled.key.length) (used : slot ∈ first :: tail) :
            base = false ∧ (compiled.input (s.keyBounds outer v).1).get slot = false ∧
              (compiled.input (s.keyBounds outer v).2).get slot = true := by
          obtain ⟨fixed,noPos,noNeg⟩ := (s.fiberSummary outer v).compileSources_support
            (s.fiberSummary_closed closed outer v legal) plan.sourceRows pos (base,first :: tail) located slot used
          have pins := s.fiber_pins outer v (compiled.key.get slot)
          rw [compiled.input_get, compiled.input_get]
          exact ⟨fixed,pins.1.symm.trans noPos, by simpa using pins.2.symm.trans noNeg⟩
        obtain ⟨noBase,_,on⟩ := varying first (List.mem_cons_self ..)
        have off := List.any_eq_false.mpr (fun slot used => Bool.eq_false_iff.mp (varying slot used).2.1)
        have one : (first :: tail).any (compiled.input (s.keyBounds outer v).2).get = true :=
          List.any_eq_true.mpr ⟨first,List.mem_cons_self ..,on⟩
        rw [noBase, off] at atLo
        rw [noBase, one] at atHi
        exact Bool.noConfusion (atHi.trans atLo.symm)

/-- Each visited outer key owns a sparse conditional plan and its persistent answer trie. -/
structure ConditionalWitnessMemo (s : Summary k) (plan : ProjectedWitness k) (outer : List (Fin k)) where
  entries : WitnessTrie (WitnessMemo k × WitnessRowMask)
  valid : ∀ v entry, entries.lookup (outer.map v) = some entry →
    entry.1.plan = plan.specialize s outer v ∧ entry.2 = entry.1.plan.constantMask

variable {s : Summary k} {plan : ProjectedWitness k} {outer : List (Fin k)}

def ConditionalWitnessMemo.prepare (s : Summary k) (plan : ProjectedWitness k) (outer : List (Fin k)) :
    ConditionalWitnessMemo s plan outer :=
  ⟨.empty, by simp [WitnessTrie.lookup]⟩

private theorem ProjectedWitness.specialize_congr (plan : ProjectedWitness k) (s : Summary k)
    (outer : List (Fin k)) {v w : Fin k → Bool} (same : outer.map v = outer.map w) :
    plan.specialize s outer v = plan.specialize s outer w := by
  simp only [specialize, s.fiberSummary_congr outer same]

private theorem ConditionalWitnessMemo.store_valid (state : ConditionalWitnessMemo s plan outer)
    (v : Fin k → Bool) (entry : WitnessMemo k × WitnessRowMask)
    (fixed : entry.1.plan = plan.specialize s outer v ∧ entry.2 = entry.1.plan.constantMask) :
    ∀ w new, (state.entries.insert entry (outer.map v)).1.lookup (outer.map w) = some new →
      new.1.plan = plan.specialize s outer w ∧ new.2 = new.1.plan.constantMask := by
  intro w new known
  rw [WitnessTrie.lookup_insert] at known
  split at known
  · rename_i same
    rw [← Option.some.inj known, plan.specialize_congr s outer same]
    exact fixed
  · exact state.valid w new known

structure ConditionalWitnessMemo.Step (s : Summary k) (plan : ProjectedWitness k) (outer : List (Fin k)) where
  state : ConditionalWitnessMemo s plan outer
  inner : WitnessMemo.Read k
  compilations : Nat
  outerNodes : Nat

private def ConditionalWitnessMemo.evaluate (state : ConditionalWitnessMemo s plan outer) (v : Fin k → Bool)
    (key : List Bool) (sameKey : key = outer.map v) (entry : WitnessMemo k × WitnessRowMask)
    (known : entry.1.plan = plan.specialize s outer v ∧ entry.2 = entry.1.plan.constantMask)
    (compiled : Nat) : Step s plan outer :=
  have fits : entry.2.Fits (entry.1.plan.read (entry.1.plan.input v)) := by
    rw [known.2]
    exact entry.1.plan.constantMask_fits _
  let inner := entry.1.readMasked v entry.2 fits
  if inner.hit then ⟨state, inner, compiled, 0⟩ else
    let next := (inner.cache, entry.2)
    let stored := state.entries.insert next key
    have stable : inner.cache.plan = entry.1.plan := entry.1.readMasked_plan v entry.2 fits
    have valid := state.store_valid v next (by simpa only [next, stable] using known)
    have storedValid : ∀ w entry, stored.1.lookup (outer.map w) = some entry →
        entry.1.plan = plan.specialize s outer w ∧ entry.2 = entry.1.plan.constantMask := by
      subst key
      exact valid
    ⟨⟨stored.1, storedValid⟩, inner, compiled, stored.2⟩

/-- Compile only the first time an outer key is requested. Both lookup levels use only their projection. -/
@[nospecialize] def ConditionalWitnessMemo.read (state : ConditionalWitnessMemo s plan outer) (v : Fin k → Bool)
    (_legal : s.Accepts v) : Step s plan outer :=
  let key := outer.map v
  match found : state.entries.lookup key with
  | some entry => state.evaluate v key rfl entry (state.valid v entry found) 0
  | none =>
    let fresh := plan.specialize s outer v
    state.evaluate v key rfl (WitnessMemo.prepare fresh, fresh.constantMask) ⟨rfl,rfl⟩ 1

private theorem ConditionalWitnessMemo.evaluate_inner (state : ConditionalWitnessMemo s plan outer) (v : Fin k → Bool)
    (entry : WitnessMemo k × WitnessRowMask) (known : entry.1.plan = plan.specialize s outer v ∧
      entry.2 = entry.1.plan.constantMask) (compiled : Nat) :
    let fits := known.2 ▸ entry.1.plan.constantMask_fits (entry.1.plan.input v)
    (state.evaluate v (outer.map v) rfl entry known compiled).inner = entry.1.readMasked v entry.2 fits := by
  unfold evaluate
  dsimp only
  split <;> rfl

theorem ConditionalWitnessMemo.read_plan (state : ConditionalWitnessMemo s plan outer) (v : Fin k → Bool)
    (legal : s.Accepts v) : (state.read v legal).inner.cache.plan = plan.specialize s outer v := by
  unfold read
  dsimp only
  split
  · rename_i entry found
    rw [evaluate_inner, WitnessMemo.readMasked_plan, (state.valid v entry found).1]
  · rw [evaluate_inner, WitnessMemo.readMasked_plan]
    rfl

theorem ConditionalWitnessMemo.read_exact (state : ConditionalWitnessMemo s plan outer) (closed : s.Closed)
    (v : Fin k → Bool) (legal : s.Accepts v) :
    (state.read v legal).inner.values = plan.read (plan.input v) := by
  have same := plan.specialize_exact s closed outer v v legal legal rfl
  unfold read
  dsimp only
  split
  · rename_i entry found
    rw [evaluate_inner, WitnessMemo.readMasked_exact]
    exact (congrArg (fun p : ProjectedWitness k => p.read (p.input v)) (state.valid v entry found).1).trans same
  · rw [evaluate_inner, WitnessMemo.readMasked_exact]
    exact same

private theorem ConditionalWitnessMemo.evaluate_cost (state : ConditionalWitnessMemo s plan outer) (v : Fin k → Bool)
    (entry : WitnessMemo k × WitnessRowMask) (known : entry.1.plan = plan.specialize s outer v ∧
      entry.2 = entry.1.plan.constantMask) (compiled : Nat) :
    let run := state.evaluate v (outer.map v) rfl entry known compiled
    run.compilations = compiled ∧
      (run.inner.hit = true → run.state = state ∧ run.outerNodes = 0 ∧ run.inner.rows = 0 ∧ run.inner.nodes = 0) ∧
      (run.inner.hit = false → run.outerNodes = outer.length + 1 ∧
        run.inner.rows = entry.2.missing entry.1.plan.rows.length ∧ run.inner.nodes = entry.1.key.length+1) := by
  have fits : entry.2.Fits (entry.1.plan.read (entry.1.plan.input v)) := known.2 ▸ entry.1.plan.constantMask_fits _
  have costs := entry.1.readMasked_cost v entry.2 fits
  unfold evaluate
  dsimp only
  split
  · rename_i hit
    exact ⟨rfl, fun _ => ⟨rfl,rfl,(costs.1 hit).2⟩, fun miss => Bool.noConfusion (hit.symm.trans miss)⟩
  · rename_i miss
    refine ⟨rfl, fun hit => (miss hit).elim, fun no => ⟨?_, costs.2 no⟩⟩
    rw [WitnessTrie.insert_count, List.length_map]

theorem ConditionalWitnessMemo.read_cost (state : ConditionalWitnessMemo s plan outer) (v : Fin k → Bool)
    (legal : s.Accepts v) :
    let run := state.read v legal
    let result := plan.specialize s outer v
    run.compilations = (if (state.entries.lookup (outer.map v)).isNone then 1 else 0) ∧
      (run.inner.hit = true → run.state = state ∧ run.outerNodes = 0 ∧ run.inner.rows = 0 ∧ run.inner.nodes = 0) ∧
      (run.inner.hit = false → run.outerNodes = outer.length+1 ∧
        run.inner.rows = result.constantMask.missing result.rows.length ∧ run.inner.nodes = result.key.length+1) := by
  unfold read
  dsimp only
  split
  · rename_i entry found
    have known := state.valid v entry found
    obtain ⟨compiles,hits,misses⟩ := state.evaluate_cost v entry known 0
    refine ⟨by simpa [found] using compiles, hits, fun miss => ?_⟩
    obtain ⟨nodes,rows,innerNodes⟩ := misses miss
    refine ⟨nodes, ?_, ?_⟩
    · rw [known.2, known.1] at rows
      exact rows
    · rw [WitnessMemo.key, known.1] at innerNodes
      exact innerNodes
  · rename_i absent
    simpa only [absent, Option.isNone_none, if_true, WitnessMemo.prepare] using
      state.evaluate_cost v (WitnessMemo.prepare (plan.specialize s outer v), (plan.specialize s outer v).constantMask) ⟨rfl,rfl⟩ 1

private theorem ConditionalWitnessMemo.evaluate_lookup (state : ConditionalWitnessMemo s plan outer) (v : Fin k → Bool)
    (entry : WitnessMemo k × WitnessRowMask) (known : entry.1.plan = plan.specialize s outer v ∧
      entry.2 = entry.1.plan.constantMask) (compiled : Nat) (query : List Bool)
    (present : state.entries.lookup (outer.map v) = some entry ∨ entry.1.trie = .empty) :
    let run := state.evaluate v (outer.map v) rfl entry known compiled
    run.state.entries.lookup query =
      if query = outer.map v then some (run.inner.cache, run.inner.cache.plan.constantMask) else state.entries.lookup query := by
  have fits : entry.2.Fits (entry.1.plan.read (entry.1.plan.input v)) := known.2 ▸ entry.1.plan.constantMask_fits _
  have stable := entry.1.readMasked_plan v entry.2 fits
  unfold evaluate
  dsimp only
  split
  · rename_i hit
    rcases present with found | empty
    · rw [(entry.1.readMasked_cost v entry.2 fits).1 hit |>.1, ← known.2]
      split <;> rename_i same
      · exact same.symm ▸ found
      · rfl
    · rw [entry.1.readMasked_hit, empty, WitnessTrie.empty_lookup] at hit
      contradiction
  · rw [WitnessTrie.lookup_insert, stable]
    split
    · exact congrArg (fun mask => some ((entry.1.readMasked v entry.2 fits).cache, mask)) known.2
    · rfl

/-- A read updates just the visited outer key, including when a saved answer was returned. -/
theorem ConditionalWitnessMemo.read_lookup (state : ConditionalWitnessMemo s plan outer) (v : Fin k → Bool)
    (legal : s.Accepts v) (query : List Bool) :
    let run := state.read v legal
    run.state.entries.lookup query =
      if query = outer.map v then some (run.inner.cache, run.inner.cache.plan.constantMask) else state.entries.lookup query := by
  unfold read
  dsimp only
  split
  · rename_i entry found
    exact state.evaluate_lookup v entry (state.valid v entry found) 0 query (.inl found)
  · exact state.evaluate_lookup v _ ⟨rfl,rfl⟩ 1 query (.inr rfl)

theorem ConditionalWitnessMemo.read_hit (state : ConditionalWitnessMemo s plan outer) (v : Fin k → Bool)
    (legal : s.Accepts v) :
    (state.read v legal).inner.hit = match state.entries.lookup (outer.map v) with
      | some entry => (entry.1.trie.lookup (entry.1.key.map v)).isSome
      | none => false := by
  unfold read
  dsimp only
  split
  · rename_i entry found
    rw [evaluate_inner, WitnessMemo.readMasked_hit, found]
  · rename_i absent
    rw [evaluate_inner, WitnessMemo.readMasked_hit, absent]
    simp only [Prod.fst, WitnessMemo.prepare, WitnessTrie.empty_lookup, Option.isSome_none]

/-- The inner insertion preserves every answer except the one explicitly being saved. -/
theorem ConditionalWitnessMemo.read_inner_lookup (state : ConditionalWitnessMemo s plan outer) (v : Fin k → Bool)
    (legal : s.Accepts v) (query : List Bool) :
    let run := state.read v legal
    run.inner.cache.trie.lookup query =
      if query = run.inner.cache.key.map v then some run.inner.values else
        match state.entries.lookup (outer.map v) with
        | some entry => entry.1.trie.lookup query
        | none => none := by
  unfold read
  dsimp only
  split
  · rename_i entry found
    simp only [evaluate_inner, WitnessMemo.readMasked_lookup, WitnessMemo.readMasked_exact,
      WitnessMemo.key, WitnessMemo.readMasked_plan, found]
  · rename_i absent
    simp only [evaluate_inner, WitnessMemo.readMasked_lookup, WitnessMemo.readMasked_exact,
      WitnessMemo.key, WitnessMemo.readMasked_plan, absent, Prod.fst, WitnessMemo.prepare, WitnessTrie.empty_lookup]

theorem ConditionalWitnessMemo.revisit (state : ConditionalWitnessMemo s plan outer)
    (v w : Fin k → Bool) (legalV : s.Accepts v) (legalW : s.Accepts w)
    (sameOuter : outer.map w = outer.map v)
    (sameInner : (plan.specialize s outer v).key.map w = (plan.specialize s outer v).key.map v) :
    ((state.read v legalV).state.read w legalW).inner.hit = true := by
  rw [read_hit, state.read_lookup, if_pos sameOuter]
  change ((state.read v legalV).inner.cache.trie.lookup ((state.read v legalV).inner.cache.key.map w)).isSome = true
  rw [state.read_inner_lookup, if_pos]
  · rfl
  · simpa only [WitnessMemo.key, state.read_plan v legalV] using sameInner

variable {route : IndexedRoute n k} {cut : Nat} {inside : cut ≤ route.length} {outputs : List (Fin k)}

/-- The conditional cache shares the already compiled cut plan and can use a prior plan's key. -/
def IndexedRoute.CutMemo.prepareConditional (fresh : route.CutMemo cut inside outputs) (old : WitnessMemo k) :
    ConditionalWitnessMemo route.root fresh.memo.plan old.key :=
  ConditionalWitnessMemo.prepare route.root fresh.memo.plan old.key

theorem IndexedRoute.CutMemo.conditional_exact (fresh : route.CutMemo cut inside outputs)
    (state : ConditionalWitnessMemo route.root fresh.memo.plan outer) (v : Fin k → Bool) (legal : route.root.Accepts v) :
    (state.read v legal).inner.values = outputs.map (route.readCut cut inside v).get := by
  rw [state.read_exact route.root_closed v legal, fresh.meaning v legal]

theorem IndexedRoute.CutMemo.conditional_minimal (fresh : route.CutMemo cut inside outputs)
    (state : ConditionalWitnessMemo route.root fresh.memo.plan outer) (v : Fin k → Bool) (legal : route.root.Accepts v)
    (other : List (Fin k)) (enough : ∀ a b, route.root.Accepts a → route.root.Accepts b →
      outer.map a = outer.map v → outer.map b = outer.map v → (∀ i ∈ other, a i = b i) →
      outputs.map (route.readCut cut inside a).get = outputs.map (route.readCut cut inside b).get) :
    (state.read v legal).inner.cache.key.length ≤ other.length := by
  rw [WitnessMemo.key, state.read_plan]
  apply (fresh.memo.plan.specialize_minimal route.root route.root_closed outer v legal).2 other
  intro a b goodA goodB sameA sameB agrees
  rw [fresh.meaning a goodA, fresh.meaning b goodB]
  exact enough a b goodA goodB sameA sameB agrees

/-- Public checked entry. The root test precedes both lookups. -/
@[nospecialize] def ConditionalWitnessMemo.readChecked (state : ConditionalWitnessMemo s plan outer) (v : Fin k → Bool) :
    Option (ConditionalWitnessMemo.Step s plan outer) :=
  if good : s.check v = true then some (state.read v ((s.check_exact v).mp good)) else none

theorem ConditionalWitnessMemo.readChecked_exact (state : ConditionalWitnessMemo s plan outer) (v : Fin k → Bool) :
    (state.readChecked v).isSome = s.check v := by
  unfold readChecked
  split
  · rename_i yes; simp [yes]
  · rename_i no; simp [Bool.eq_false_iff.mpr no]

end CVLab.HighLifeRowBlocks.Clause
