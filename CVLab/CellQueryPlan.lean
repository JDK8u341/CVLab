import CVLab.AdaptiveCellQueries

namespace CVLab.CellQueryPlan

/-- A finite query program. The continuation constructs only the branch
    selected by the observed Boolean. Physical plans use plane points by default. -/
inductive Plan (α : Type) (Query : Type := Point) where
  | done (a : α)
  | ask (query : Query) (more : Bool → Plan α Query)

def run (f : Query → Bool) : Plan α Query → α
  | .done a => a
  | .ask q more => run f (more (f q))

/-- A proof measure. The interpreter and the compiled policy never compute it. -/
def depth : Plan α Query → Nat
  | .done _ => 0
  | .ask _ more => max (depth (more false)) (depth (more true)) + 1

abbrev Plan.depth (p : Plan α Query) := CellQueryPlan.depth p

def bind (p : Plan α Query) (k : α → Plan β Query) : Plan β Query := match p with
  | .done a => k a
  | .ask q more => .ask q fun b => bind (more b) k

theorem run_bind (f : Query → Bool) (p : Plan α Query) (k : α → Plan β Query) :
    run f (bind p k) = run f (k (run f p)) := by
  induction p with
  | done => rfl
  | ask q more ih => exact ih (f q)

theorem depth_bind_le (p : Plan α Query) (k : α → Plan β Query) (m : Nat) (hk : ∀ a, depth (k a) ≤ m) :
    depth (bind p k) ≤ depth p + m := by
  induction p with
  | done a => simpa [bind,depth] using hk a
  | ask q more ih =>
    have hf := ih false
    have ht := ih true
    simp only [depth,bind]
    omega

/-- Replace each query address. The selected continuation still receives the
    same single Boolean answer. -/
def rename (address : Q → R) : Plan α Q → Plan α R
  | .done a => .done a
  | .ask q next => .ask (address q) fun b => rename address (next b)

theorem run_rename (f : R → Bool) (address : Q → R) (p : Plan α Q) :
    run f (rename address p) = run (fun q => f (address q)) p := by
  induction p with
  | done => rfl
  | ask q next ih => exact ih (f (address q))

theorem depth_rename (address : Q → R) (p : Plan α Q) : depth (rename address p) = depth p := by
  induction p with
  | done => rfl
  | ask q next ih => simp only [rename,depth,ih]

/-- The policy state is the remaining program; no branch transcripts are
    precomputed. -/
def policy (p : Plan α) : AdaptiveCellQueries.Policy (Plan α) α where
  start := p
  next
    | .done a => .inl a
    | .ask q more => .inr (q,more)

theorem policy_trace (p : Plan α) (f : Config) (budget : Nat) (enough : depth p ≤ budget) :
    (AdaptiveCellQueries.trace (policy p) f (policy p).start budget).2 = some (run f p) := by
  suffices ∀ (s : Plan α) (k : Nat), depth s ≤ k →
      (AdaptiveCellQueries.trace (policy p) f s k).2 = some (run f s) from this p budget enough
  intro s
  induction s with
  | done a => intro k _; cases k <;> rfl
  | ask q more ih =>
    intro k h
    simp only [depth] at h
    cases k with
    | zero => omega
    | succ k =>
      apply ih (f q)
      cases f q <;> omega

end CVLab.CellQueryPlan
