import CVLab.HighLifeWitnessFibers
import CVLab.HighLifeWitnessMemo

namespace CVLab.HighLifeRowBlocks.Clause

variable {k : Nat} {plan : ProjectedWitness k} {s : Summary k}

/-- Keep the old key and answer trie by reference. Learn verdicts only for visited old keys. -/
structure WitnessFiberGuard (plan : ProjectedWitness k) (s : Summary k) where
  key : List (Fin k)
  old : WitnessTrie (List Bool)
  verdicts : WitnessTrie Bool
  valid : ∀ v, s.Accepts v → ∀ answer flag, old.lookup (key.map v) = some answer →
    verdicts.lookup (key.map v) = some flag → flag = plan.checkFiber s key v answer

def WitnessFiberGuard.prepare (plan : ProjectedWitness k) (s : Summary k)
    (old : WitnessMemo k) : WitnessFiberGuard plan s :=
  ⟨old.key, old.trie, .empty, by simp [WitnessTrie.lookup]⟩

structure WitnessFiberGuard.Step (plan : ProjectedWitness k) (s : Summary k)
    (v : Fin k → Bool) where
  guard : WitnessFiberGuard plan s
  answer : Option (List Bool)
  checks : Nat
  nodes : Nat
  sound : ∀ values, answer = some values → values = plan.read (plan.input v)

private theorem WitnessFiberGuard.learn_valid (guard : WitnessFiberGuard plan s) (closed : s.Closed)
    (v : Fin k → Bool) (legal : s.Accepts v) (answer : List Bool) (candidate : guard.old.lookup (guard.key.map v) = some answer) :
    ∀ w, s.Accepts w → ∀ current flag, guard.old.lookup (guard.key.map w) = some current →
      (guard.verdicts.insert (plan.checkFiber s guard.key v answer) (guard.key.map v)).1.lookup
        (guard.key.map w) = some flag → flag = plan.checkFiber s guard.key w current := by
  intro w good current flag found saved
  rw [WitnessTrie.lookup_insert] at saved
  split at saved
  · rename_i same
    rw [same, candidate] at found
    have agree := Option.some.inj found
    subst current
    exact (Option.some.inj saved).symm.trans (plan.checkFiber_congr s closed guard.key v w legal good same answer)
  · exact guard.valid w good current flag found saved

private def WitnessFiberGuard.finish (guard : WitnessFiberGuard plan s) (closed : s.Closed)
    (v : Fin k → Bool) (legal : s.Accepts v) (answer : List Bool) (flag : Bool)
    (exactFlag : flag = plan.checkFiber s guard.key v answer) (checks nodes : Nat) : Step plan s v :=
  ⟨guard, if flag then some answer else none, checks, nodes, by
    intro result found
    split at found
    · rename_i safe
      have equals := (plan.checkFiber_exact s closed guard.key v legal answer).mp (exactFlag.symm.trans safe) v legal rfl
      exact (Option.some.inj found).symm.trans equals.symm
    · contradiction⟩

/-- A previous answer is returned after its fiber verdict is known to be true. -/
def WitnessFiberGuard.inspect (guard : WitnessFiberGuard plan s) (closed : s.Closed)
    (v : Fin k → Bool) (legal : s.Accepts v) : Step plan s v :=
  let key := guard.key.map v
  match candidate : guard.old.lookup key with
  | none => ⟨guard, none, 0, 0, by simp⟩
  | some answer =>
    match tested : guard.verdicts.lookup key with
    | some flag => guard.finish closed v legal answer flag (guard.valid v legal answer flag candidate tested) 0 0
    | none =>
      let flag := plan.checkFiber s guard.key v answer
      let insert := guard.verdicts.insert flag key
      let newer : WitnessFiberGuard plan s := {guard with
        verdicts := insert.1
        valid := guard.learn_valid closed v legal answer candidate }
      newer.finish closed v legal answer flag rfl 1 insert.2

theorem WitnessFiberGuard.inspect_answer (guard : WitnessFiberGuard plan s) (closed : s.Closed)
    (v : Fin k → Bool) (legal : s.Accepts v) :
    (guard.inspect closed v legal).answer =
      (guard.old.lookup (guard.key.map v)).bind fun answer => if plan.checkFiber s guard.key v answer then
        some answer else none := by
  unfold inspect
  dsimp only
  split
  · rename_i absent; rw [absent]; rfl
  · rename_i answer candidate
    split
    · rename_i flag tested
      simp only [finish, candidate, Option.some_bind, guard.valid v legal answer flag candidate tested]
    · simp only [finish, candidate, Option.some_bind]

theorem WitnessFiberGuard.inspect_cost (guard : WitnessFiberGuard plan s) (closed : s.Closed)
    (v : Fin k → Bool) (legal : s.Accepts v) :
    let step := guard.inspect closed v legal
    let key := guard.key.map v
    step.checks = (if (guard.old.lookup key).isSome && (guard.verdicts.lookup key).isNone then 1 else 0) ∧
      step.nodes = step.checks*(guard.key.length+1) := by
  unfold inspect
  dsimp only
  split
  · rename_i absent; simp [absent]
  · rename_i answer candidate
    split <;> rename_i tested <;> simp [candidate, tested, finish, WitnessTrie.insert_count]

theorem WitnessFiberGuard.inspect_old (guard : WitnessFiberGuard plan s) (closed : s.Closed)
    (v : Fin k → Bool) (legal : s.Accepts v) :
    (guard.inspect closed v legal).guard.key = guard.key ∧ (guard.inspect closed v legal).guard.old = guard.old := by
  unfold inspect
  dsimp only
  split
  · exact ⟨rfl,rfl⟩
  · split <;> exact ⟨rfl,rfl⟩

theorem WitnessFiberGuard.inspect_marks (guard : WitnessFiberGuard plan s) (closed : s.Closed)
    (v : Fin k → Bool) (legal : s.Accepts v) (answer : List Bool) (found : guard.old.lookup (guard.key.map v) = some answer) :
    ((guard.inspect closed v legal).guard.verdicts.lookup (guard.key.map v)).isSome = true := by
  unfold inspect
  dsimp only
  split
  · rename_i absent
    rw [absent] at found
    contradiction
  · split
    · rename_i flag seen
      simp [finish, seen]
    · simp [finish, WitnessTrie.lookup_insert]

theorem WitnessFiberGuard.inspect_keeps (guard : WitnessFiberGuard plan s) (closed : s.Closed)
    (v : Fin k → Bool) (legal : s.Accepts v) (query : List Bool) (flag : Bool)
    (known : guard.verdicts.lookup query = some flag) :
    (guard.inspect closed v legal).guard.verdicts.lookup query = some flag := by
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
      simpa only [finish, WitnessTrie.lookup_insert, if_neg different] using known

theorem WitnessFiberGuard.inspect_revisit (guard : WitnessFiberGuard plan s) (closed : s.Closed)
    (v w : Fin k → Bool) (legalV : s.Accepts v) (legalW : s.Accepts w) (same : guard.key.map w = guard.key.map v) :
    ((guard.inspect closed v legalV).guard.inspect closed w legalW).checks = 0 := by
  let after := (guard.inspect closed v legalV).guard
  have keys : after.key = guard.key := (guard.inspect_old closed v legalV).1
  have old : after.old = guard.old := (guard.inspect_old closed v legalV).2
  rw [(after.inspect_cost closed w legalW).1, keys, old, same]
  cases chosen : guard.old.lookup (guard.key.map v) with
  | none => rfl
  | some answer =>
    have seen := guard.inspect_marks closed v legalV answer chosen
    change (after.verdicts.lookup (guard.key.map v)).isSome = true at seen
    obtain ⟨flag, found⟩ := Option.isSome_iff_exists.mp seen
    rw [found]
    rfl

end CVLab.HighLifeRowBlocks.Clause
