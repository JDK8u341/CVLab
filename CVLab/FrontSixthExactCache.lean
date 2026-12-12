import CVLab.FrontSixthExactTree
import CVLab.SeparatorWitnessCache

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram

open SeparatorTree (Demand CacheWork)

variable {n : Nat}

/-- A persistent snapshot for this diagram and this ordered interface. -/
structure Cache (d : Diagram n) (pins : List (Fin n)) where
  memo : Demand d.tree (d.port pins)

def prepareCache (d : Diagram n) (pins : List (Fin n)) : d.Cache pins :=
  ⟨d.tree.demand (d.port pins) (d.inside pins)⟩

/-- Only the used, pinned identities matter to the search. The caller
    may also pin identities absent from the diagram. -/
theorem same_context (d : Diagram n) (pins : List (Fin n)) (a b : Fin n → Bool) :
    (∀ i ∈ pins, addr i ∈ d.tree.scope → a i = b i) ↔
      ∀ p ∈ d.port pins, push a p = push b p := by
  constructor
  · intro same p mem
    obtain ⟨inside,i,pinned,rfl⟩ := (d.mem_port pins p).mp mem
    rw [push_addr,push_addr,same i pinned inside]
  · intro same i pin used
    have eq := same _ ((d.mem_port pins _).mpr ⟨used,i,pin,rfl⟩)
    rwa [push_addr,push_addr] at eq

/-- Update caller-specified identities in a previously returned witness. -/
def repin (pins : List (Fin n)) (b x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ pins then b i else x i

private theorem repin_patch (pins : List (Fin n)) (a b : Fin n → Bool) (seed : Config) :
    repin pins b (patch pins a seed) = patch pins b seed := by
  funext i
  by_cases h : i ∈ pins <;> simp [repin,patch,h]

namespace Cache

variable {d : Diagram n} {pins : List (Fin n)}

/-- Only the root is counted here. Descendants memoize their own interfaces. -/
def rootEntries (cache : d.Cache pins) : Nat := cache.memo.localEntries

theorem rootEntries_le (cache : d.Cache pins) : cache.rootEntries ≤ 2^(d.port pins).length :=
  cache.memo.localEntries_le

/-- A miss in this lookup is pending work. A cached rejection is
    `some none`. A cached witness is patched with the current pins. -/
def cached (cache : d.Cache pins) (b : Fin n → Bool) : Option (Option (Fin n → Bool)) :=
  (cache.memo.cached (push b)).map (Option.map (patch pins b))

/-- Solve a previously unseen key, retaining child snapshots even on
    failure. Here `none` in the answer means proven infeasibility. -/
def query (cache : d.Cache pins) (b : Fin n → Bool) :
    Option (Fin n → Bool) × d.Cache pins × CacheWork :=
  let result := cache.memo.query (push b)
  (result.1.map (patch pins b),⟨result.2.1⟩,result.2.2)

theorem query_sound (cache : d.Cache pins) (b : Fin n → Bool) {x : Fin n → Bool}
    (hit : (cache.query b).1 = some x) : d.Solves pins b x := by
  obtain ⟨seed,found,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨good,fixed⟩ := cache.memo.query_sound (push b) found
  exact d.patch_sound pins b seed good fixed

theorem query_exact (cache : d.Cache pins) (b : Fin n → Bool) :
    (cache.query b).1.isSome ↔ ∃ x, d.Solves pins b x := by
  simp only [query,Option.isSome_map',Demand.query_exact,d.realizes_iff]

theorem query_none_iff (cache : d.Cache pins) (b : Fin n → Bool) :
    (cache.query b).1 = none ↔ ¬∃ x, d.Solves pins b x := by
  rw [← cache.query_exact]
  cases (cache.query b).1 <;> simp

theorem query_hit (cache : d.Cache pins) (b : Fin n → Bool) {answer : Option (Fin n → Bool)}
    (known : cache.cached b = some answer) :
    (cache.query b).1 = answer ∧ (cache.query b).2.2 = {hits := 1} := by
  obtain ⟨raw,hit,rfl⟩ := Option.map_eq_some'.mp known
  obtain ⟨eq,work⟩ := cache.memo.query_hit (push b) hit
  exact ⟨congrArg (Option.map (patch pins b)) eq,work⟩

theorem cached_sound (cache : d.Cache pins) (b : Fin n → Bool) {x : Fin n → Bool}
    (known : cache.cached b = some (some x)) : d.Solves pins b x :=
  cache.query_sound b (cache.query_hit b known).1

theorem cached_failure (cache : d.Cache pins) (b : Fin n → Bool)
    (known : cache.cached b = some none) : ¬∃ x, d.Solves pins b x :=
  (cache.query_none_iff b).mp (cache.query_hit b known).1

/-- Looking up a different boundary assignment cannot evict either a
    known success or a known failure from the next snapshot. -/
theorem query_keeps (cache : d.Cache pins) (next b : Fin n → Bool)
    {answer : Option (Fin n → Bool)} (known : cache.cached b = some answer) :
    (cache.query next).2.1.cached b = some answer := by
  obtain ⟨raw,hit,rfl⟩ := Option.map_eq_some'.mp known
  exact congrArg (Option.map (Option.map (patch pins b)))
    (cache.memo.query_keeps (push next) (push b) hit)

private theorem update (pins : List (Fin n)) (a b : Fin n → Bool) (raw : Option Config) :
    raw.map (patch pins b) = (raw.map (patch pins a)).map (repin pins b) := by
  cases raw <;> simp [repin_patch]

theorem cached_context (cache : d.Cache pins) {a b : Fin n → Bool}
    (same : ∀ i ∈ pins, addr i ∈ d.tree.scope → a i = b i) :
    cache.cached b = (cache.cached a).map (Option.map (repin pins b)) := by
  rw [cached,cached,← cache.memo.cached_congr ((d.same_context pins a b).mp same)]
  cases cache.memo.cached (push a) with
  | none => rfl
  | some raw => exact congrArg some (update pins a b raw)

/-- Reuse requires agreement only on the active part of the context.
    Unused pinned identities may change. Both outcomes cost one hit,
    zero misses and zero attempted assignments on this second query. -/
theorem query_rehit (cache : d.Cache pins) {a b : Fin n → Bool}
    (same : ∀ i ∈ pins, addr i ∈ d.tree.scope → a i = b i) :
    let first := cache.query a
    let again := first.2.1.query b
    again.1 = first.1.map (repin pins b) ∧ again.2.2 = {hits := 1} := by
  obtain ⟨eq,work⟩ := cache.memo.query_rehit ((d.same_context pins a b).mp same)
  exact ⟨(congrArg (Option.map (patch pins b)) eq).trans (update pins a b _),work⟩

theorem query_repeat (cache : d.Cache pins) (b : Fin n → Bool) :
    let first := cache.query b
    let again := first.2.1.query b
    again.1 = first.1 ∧ again.2.2 = {hits := 1} := by
  obtain ⟨eq,work⟩ := cache.memo.query_rehit (a := push b) (b := push b) (fun _ _ => rfl)
  exact ⟨congrArg (Option.map (patch pins b)) eq,work⟩

end Cache

theorem prepareCache_entries (d : Diagram n) (pins : List (Fin n)) :
    (d.prepareCache pins).rootEntries = 0 :=
  d.tree.demand_localEntries (d.port pins) (d.inside pins)

private theorem fresh (tree : SeparatorTree CVLab.Point) (port : List CVLab.Point)
    (inside : ∀ p ∈ port, p ∈ tree.scope) (pin : Config) :
    (tree.demand port inside).cached pin = none ∧
      0 < ((tree.demand port inside).query pin).2.2.misses := by
  cases tree <;> exact ⟨rfl,Nat.zero_lt_succ _⟩

theorem prepareCache_empty (d : Diagram n) (pins : List (Fin n)) (b : Fin n → Bool) :
    (d.prepareCache pins).cached b = none :=
  congrArg (Option.map (Option.map (patch pins b))) (fresh _ _ (d.inside pins) (push b)).1

theorem prepareCache_miss (d : Diagram n) (pins : List (Fin n)) (b : Fin n → Bool) :
    0 < ((d.prepareCache pins).query b).2.2.misses :=
  (fresh _ _ (d.inside pins) (push b)).2

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram
