import CVLab.HighLifeWitnessMemo
import CVLab.HighLifeWitnessRowMask

namespace CVLab.HighLifeRowBlocks.Clause

variable {k : Nat}

/-- Read the new-key cache, completing just the unproved rows on a miss. -/
@[nospecialize] def WitnessMemo.readMasked (cache : WitnessMemo k) (v : Fin k → Bool) (mask : WitnessRowMask)
    (sound : mask.Fits (cache.plan.read (cache.plan.input v))) : WitnessMemo.Read k :=
  let key := cache.key.map v
  match cache.trie.lookup key with
  | some answer => ⟨cache, answer, 0, 0, true⟩
  | none =>
    let bits : Vector Bool cache.key.length := ⟨key.toArray, by simp [key]⟩
    let filled := cache.plan.readMasked bits mask
    let inserted := cache.trie.insert filled.1 key
    have complete := (cache.plan.readMasked_exact (cache.plan.input v) mask sound).1
    have valid : ∀ u : Fin k → Bool, ∀ answer,
        inserted.1.lookup (cache.plan.key.map u) = some answer → answer = cache.plan.read (cache.plan.input u) := by
      change ∀ u : Fin k → Bool, ∀ answer,
        (cache.trie.insert (cache.plan.readMasked (cache.plan.input v) mask).1 key).1.lookup (cache.plan.key.map u) = some answer → _
      rw [complete]
      exact cache.extend_sound v
    ⟨{cache with trie := inserted.1, sound := valid}, filled.1, filled.2, inserted.2, false⟩

theorem WitnessMemo.readMasked_exact (cache : WitnessMemo k) (v : Fin k → Bool) (mask : WitnessRowMask)
    (sound : mask.Fits (cache.plan.read (cache.plan.input v))) :
    (cache.readMasked v mask sound).values = cache.plan.read (cache.plan.input v) := by
  unfold readMasked
  dsimp only
  split
  · rename_i value found
    exact cache.sound v value found
  · exact (cache.plan.readMasked_exact _ _ sound).1

theorem WitnessMemo.readMasked_plan (cache : WitnessMemo k) (v : Fin k → Bool) (mask : WitnessRowMask)
    (sound : mask.Fits (cache.plan.read (cache.plan.input v))) :
    (cache.readMasked v mask sound).cache.plan = cache.plan := by unfold readMasked; dsimp only; split <;> rfl

theorem WitnessMemo.readMasked_hit (cache : WitnessMemo k) (v : Fin k → Bool) (mask : WitnessRowMask)
    (sound : mask.Fits (cache.plan.read (cache.plan.input v))) :
    (cache.readMasked v mask sound).hit = (cache.trie.lookup (cache.key.map v)).isSome := by
  unfold readMasked
  dsimp only
  split <;> rename_i found <;> simp [found]

theorem WitnessMemo.readMasked_cost (cache : WitnessMemo k) (v : Fin k → Bool) (mask : WitnessRowMask)
    (sound : mask.Fits (cache.plan.read (cache.plan.input v))) :
    let step := cache.readMasked v mask sound
    (step.hit = true → step.cache = cache ∧ step.rows = 0 ∧ step.nodes = 0) ∧
    (step.hit = false → step.rows = mask.missing cache.plan.rows.length ∧ step.nodes = cache.key.length+1) := by
  unfold readMasked
  dsimp only
  have count := (cache.plan.readMasked_exact (cache.plan.input v) mask sound).2
  split
  · simp
  · refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨count, ?_⟩⟩
    simp only [WitnessTrie.insert_count, List.length_map]

theorem WitnessMemo.readMasked_lookup (cache : WitnessMemo k) (v : Fin k → Bool) (mask : WitnessRowMask)
    (sound : mask.Fits (cache.plan.read (cache.plan.input v))) (query : List Bool) :
    (cache.readMasked v mask sound).cache.trie.lookup query =
      if query = cache.key.map v then some (cache.plan.read (cache.plan.input v)) else cache.trie.lookup query := by
  unfold readMasked
  dsimp only
  split
  · rename_i answer found
    by_cases same : query = cache.key.map v
    · subst query
      simp [found, cache.sound v answer found]
    · rw [if_neg same]
  · change (cache.trie.insert (cache.plan.readMasked (cache.plan.input v) mask).1 (cache.key.map v)).1.lookup query = _
    rw [(cache.plan.readMasked_exact _ _ sound).1, WitnessTrie.lookup_insert]

/-- A cached mask carries its certified bits, and a complete entry can return the original list. -/
inductive CarriedWitnessRows where
  | full (values : List Bool)
  | mixed (mask : WitnessRowMask)

def CarriedWitnessRows.Sound : CarriedWitnessRows → List Bool → Prop
  | .full values, expected => values = expected
  | .mixed mask, expected => mask.Fits expected

def CarriedWitnessRows.mask : CarriedWitnessRows → WitnessRowMask
  | .full values => values.map some
  | .mixed mask => mask

def ProjectedWitness.classifyRows (plan : ProjectedWitness k) (s : Summary k)
    (oldKey : List (Fin k)) (v : Fin k → Bool) (old : List Bool) : CarriedWitnessRows :=
  let mask := plan.keepRows s oldKey v old
  if mask == old.map some && old.length == plan.rows.length then .full old else .mixed mask

theorem ProjectedWitness.classifyRows_sound (plan : ProjectedWitness k) (s : Summary k) (closed : s.Closed)
    (oldKey : List (Fin k)) (v : Fin k → Bool) (legal : s.Accepts v) (old : List Bool) :
    (plan.classifyRows s oldKey v old).Sound (plan.read (plan.input v)) := by
  have safe := plan.keepRows_fits s closed oldKey v legal old
  unfold classifyRows
  dsimp only
  split
  · rename_i tested
    obtain ⟨same, length⟩ := by simpa only [Bool.and_eq_true_iff, beq_iff_eq] using tested
    rw [same] at safe
    exact WitnessRowMask.full_fits safe (by simpa [ProjectedWitness.read] using length)
  · exact safe

theorem ProjectedWitness.classifyRows_congr (plan : ProjectedWitness k) (s : Summary k) (closed : s.Closed)
    (oldKey : List (Fin k)) (v w : Fin k → Bool) (legalV : s.Accepts v) (legalW : s.Accepts w)
    (same : oldKey.map w = oldKey.map v) (old : List Bool) :
    plan.classifyRows s oldKey v old = plan.classifyRows s oldKey w old := by
  simp only [classifyRows, plan.keepRows_congr s closed oldKey v w legalV legalW same old]

theorem ProjectedWitness.classifyRows_mask (plan : ProjectedWitness k) (s : Summary k) (oldKey : List (Fin k))
    (v : Fin k → Bool) (old : List Bool) : (plan.classifyRows s oldKey v old).mask = plan.keepRows s oldKey v old := by
  unfold classifyRows
  dsimp only
  split
  · rename_i approved
    exact ((Bool.and_eq_true_iff.mp approved).1 |> beq_iff_eq.mp).symm
  · rfl

end CVLab.HighLifeRowBlocks.Clause
