import CVLab.HighLifeMinimalWitnessKey

namespace CVLab.HighLifeRowBlocks.Clause

/-- Only visited keys occupy leaves. Insertion copies the path to that key. -/
inductive WitnessTrie (α : Type) where
  | empty
  | node (value : Option α) (off on : WitnessTrie α)

def WitnessTrie.lookup : List Bool → WitnessTrie α → Option α
  | _, .empty => none
  | [], .node value _ _ => value
  | false :: tail, .node _ off _ => lookup tail off
  | true :: tail, .node _ _ on => lookup tail on

def WitnessTrie.insert (value : α) : List Bool → WitnessTrie α → WitnessTrie α × Nat
  | [], .empty => (.node (some value) .empty .empty, 1)
  | [], .node _ off on => (.node (some value) off on, 1)
  | false :: tail, .empty =>
    let later := insert value tail .empty
    (.node none later.1 .empty, later.2+1)
  | true :: tail, .empty =>
    let later := insert value tail .empty
    (.node none .empty later.1, later.2+1)
  | false :: tail, .node here off on =>
    let later := insert value tail off
    (.node here later.1 on, later.2+1)
  | true :: tail, .node here off on =>
    let later := insert value tail on
    (.node here off later.1, later.2+1)

theorem WitnessTrie.lookup_insert (trie : WitnessTrie α) (key query : List Bool) (value : α) :
    (trie.insert value key).1.lookup query = if query = key then some value else trie.lookup query := by
  induction key generalizing trie query with
  | nil => cases trie <;> cases query with
    | nil => simp [insert,lookup]
    | cons bit tail => cases bit <;> simp [insert,lookup]
  | cons bit tail ih =>
    cases trie <;> cases bit <;> cases query with
    | nil => simp [insert,lookup]
    | cons q rest => cases q <;> simp [insert,lookup,ih]

theorem WitnessTrie.insert_count (trie : WitnessTrie α) (key : List Bool) (value : α) :
    (trie.insert value key).2 = key.length+1 := by
  induction key generalizing trie with
  | nil => cases trie <;> rfl
  | cons bit tail ih => cases trie <;> cases bit <;> simp [insert,ih]

variable {k : Nat}

/-- A sparse readout and the answers recorded so far, keyed by its input projection. -/
structure WitnessMemo (k : Nat) where
  plan : ProjectedWitness k
  trie : WitnessTrie (List Bool)
  sound : ∀ v : Fin k → Bool, ∀ answer, trie.lookup (plan.key.map v) = some answer → answer = plan.read (plan.input v)

abbrev WitnessMemo.key (cache : WitnessMemo k) := cache.plan.key

def WitnessMemo.prepare (plan : ProjectedWitness k) : WitnessMemo k :=
  ⟨plan, .empty, by simp [WitnessTrie.lookup]⟩

structure WitnessMemo.Read (k : Nat) where
  cache : WitnessMemo k
  values : List Bool
  rows : Nat
  nodes : Nat
  hit : Bool

private theorem WitnessMemo.extend_sound (cache : WitnessMemo k) (v : Fin k → Bool) :
    ∀ u : Fin k → Bool, ∀ answer,
      (cache.trie.insert (cache.plan.read (cache.plan.input v)) (cache.key.map v)).1.lookup (cache.key.map u) = some answer →
      answer = cache.plan.read (cache.plan.input u) := by
  intro u answer found
  rw [WitnessTrie.lookup_insert] at found
  split at found
  · rename_i same
    have inputs : cache.plan.input v = cache.plan.input u := by simp [ProjectedWitness.input, same]
    rw [← inputs]
    exact (Option.some.inj found).symm
  · exact cache.sound u answer found

/-- A hit reuses the recorded output list. A miss evaluates the precompiled sparse rows once. -/
def WitnessMemo.read (cache : WitnessMemo k) (v : Fin k → Bool) : Read k :=
  let key := cache.key.map v
  match cache.trie.lookup key with
  | some answer => ⟨cache, answer, 0, 0, true⟩
  | none =>
    let input : Vector Bool cache.key.length := ⟨key.toArray, by simp [key]⟩
    let answer := cache.plan.read input
    let next := cache.trie.insert answer key
    ⟨{ cache with trie := next.1, sound := cache.extend_sound v }, answer, cache.plan.rows.length, next.2, false⟩

theorem WitnessMemo.read_exact (cache : WitnessMemo k) (v : Fin k → Bool) :
    (cache.read v).values = cache.plan.read (cache.plan.input v) := by
  unfold read
  dsimp only
  split
  · rename_i answer found
    exact cache.sound v answer found
  · rfl

theorem WitnessMemo.read_plan (cache : WitnessMemo k) (v : Fin k → Bool) :
    (cache.read v).cache.plan = cache.plan := by unfold read; dsimp only; split <;> rfl

theorem WitnessMemo.read_cost (cache : WitnessMemo k) (v : Fin k → Bool) :
    let result := cache.read v
    (result.hit = true → result.cache = cache ∧ result.rows = 0 ∧ result.nodes = 0) ∧
      (result.hit = false → result.rows = cache.plan.rows.length ∧ result.nodes = cache.key.length+1) := by
  unfold read
  dsimp only
  split <;> simp [WitnessTrie.insert_count]

theorem WitnessMemo.read_lookup (cache : WitnessMemo k) (v : Fin k → Bool) (key : List Bool) :
    (cache.read v).cache.trie.lookup key =
      if key = cache.key.map v then some (cache.plan.read (cache.plan.input v)) else cache.trie.lookup key := by
  unfold read
  dsimp only
  split
  · rename_i answer found
    by_cases same : key = cache.key.map v
    · subst key
      simp [found, cache.sound v answer found]
    · rw [if_neg same]
  · simp only [WitnessTrie.lookup_insert, ProjectedWitness.input]

theorem WitnessMemo.read_hit (cache : WitnessMemo k) (v : Fin k → Bool) :
    (cache.read v).hit = (cache.trie.lookup (cache.key.map v)).isSome := by
  unfold read
  dsimp only
  split <;> rename_i found <;> simp [found]

theorem WitnessMemo.revisit (cache : WitnessMemo k) (a b : Fin k → Bool)
    (same : ∀ i ∈ cache.key, a i = b i) : ((cache.read a).cache.read b).hit = true := by
  have projected : cache.key.map b = cache.key.map a := (List.map_congr_left same).symm
  rw [read_hit]
  change ((cache.read a).cache.trie.lookup ((cache.read a).cache.plan.key.map b)).isSome = true
  rw [read_plan, read_lookup, if_pos projected]
  rfl

end CVLab.HighLifeRowBlocks.Clause
