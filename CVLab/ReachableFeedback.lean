import CVLab.ContextualBehavior
import CVLab.FiniteBehavior

namespace CVLab.BoundaryMachine

variable {State Input Output Other : Type}

def ReachFrom (machine : BoundaryMachine State Input Output) (seeds : List State) (state : State) : Prop :=
  ∃ seed ∈ seeds, ∃ commands, machine.run seed commands = state

theorem reachFrom_next {machine : BoundaryMachine State Input Output} {seeds : List State} {state : State}
    (found : machine.ReachFrom seeds state) (command : Input) :
    machine.ReachFrom seeds (machine.advance command state) := by
  obtain ⟨seed, member, commands, rfl⟩ := found
  exact ⟨seed, member, commands ++ [command], machine.run_append _ _ _⟩

theorem reachFrom_invariant (machine : BoundaryMachine State Input Output) (seeds : List State)
    (invariant : State → Prop) (roots : ∀ s ∈ seeds, invariant s)
    (next : ∀ s, invariant s → ∀ command, invariant (machine.advance command s))
    {s : State} (found : machine.ReachFrom seeds s) : invariant s := by
  obtain ⟨seed, member, commands, rfl⟩ := found
  have allRuns : ∀ commands p, invariant p → invariant (machine.run p commands) := by
    intro commands
    induction commands with
    | nil => exact fun _ present => present
    | cons u tail ih => exact fun p present => ih _ (next p present u)
  exact allRuns commands seed (roots seed member)

theorem Encoding.equivalent_iff {machine : BoundaryMachine State Input Output}
    {other : BoundaryMachine Other Input Output} (map : machine.Encoding other) (a b : State) :
    other.Equivalent (map.encode a) (map.encode b) ↔ machine.Equivalent a b := by
  have observe (s : State) (commands : List Input) :
      other.emit (other.run (map.encode s) commands) = machine.emit (machine.run s commands) := by
    rw [map.run_preserved, map.emit_preserved]
  constructor <;> intro same commands
  · rw [← observe a commands, ← observe b commands]
    exact same commands
  · rw [observe a commands, observe b commands]
    exact same commands

theorem Encoding.reachFrom_image {machine : BoundaryMachine State Input Output}
    {other : BoundaryMachine Other Input Output} (map : machine.Encoding other)
    (seeds : List State) (s : Other) : other.ReachFrom (seeds.map map.encode) s ↔
      ∃ source, machine.ReachFrom seeds source ∧ map.encode source = s := by
  constructor
  · rintro ⟨encoded, present, commands, rfl⟩
    obtain ⟨seed, member, rfl⟩ := List.mem_map.mp present
    exact ⟨_, ⟨seed, member, commands, rfl⟩, (map.run_preserved seed commands).symm⟩
  · rintro ⟨_, ⟨seed, member, commands, rfl⟩, rfl⟩
    exact ⟨map.encode seed, List.mem_map_of_mem member, commands, map.run_preserved seed commands⟩

/-- Surjective exact recoding preserves the minimum, including on the reachable subgraph. -/
def Encoding.pullbackBehavior {n m k classes : Nat}
    {source : BoundaryMachine (Fin n) (Fin k) Output} {target : BoundaryMachine (Fin m) (Fin k) Output}
    (map : source.Encoding target) (sectionMap : Fin m → Fin n) (rightInverse : ∀ s, map.encode (sectionMap s) = s)
    (quotient : target.FiniteBehavior classes) : source.FiniteBehavior classes where
  code := quotient.code ∘ map.encode
  choose := sectionMap ∘ quotient.choose
  covers s := by simp only [Function.comp_apply, rightInverse, quotient.covers]
  exactClass a b := (quotient.exactClass (map.encode a) (map.encode b)).trans (map.equivalent_iff a b)

/-- If two rules agree on transitions reached under one rule, the same seed traces work for both. -/
theorem run_eq_on_reachable (left right : BoundaryMachine State Input Output) (seeds : List State)
    (agree : ∀ s, left.ReachFrom seeds s → ∀ input, left.advance input s = right.advance input s)
    (commands : List Input) (s : State) (found : left.ReachFrom seeds s) : left.run s commands = right.run s commands := by
  induction commands generalizing s with
  | nil => rfl
  | cons u rest ih =>
    simp only [run, ← agree s found u]
    exact ih _ (reachFrom_next found u)

@[nospecialize] private def freshStates [DecidableEq State] (seen : List State) : List State → List State
  | [] => []
  | s :: rest => if s ∈ seen then freshStates seen rest else s :: freshStates (s :: seen) rest

private theorem mem_freshStates [DecidableEq State] {s : State} (seen candidates : List State) :
    s ∈ freshStates seen candidates ↔ s ∈ candidates ∧ s ∉ seen := by
  induction candidates generalizing seen with
  | nil => simp [freshStates]
  | cons x rest ih =>
    by_cases known : x ∈ seen
    · rw [freshStates, if_pos known, ih]
      by_cases eq : s = x <;> simp [eq, known]
    · rw [freshStates, if_neg known]
      simp only [List.mem_cons, ih]
      by_cases eq : s = x <;> simp [eq, known]

private theorem freshStates_distinct [DecidableEq State] (seen candidates : List State) :
    (freshStates seen candidates).Nodup := by
  induction candidates generalizing seen with
  | nil => simp [freshStates]
  | cons s rest ih =>
    by_cases known : s ∈ seen
    · simp [freshStates, known, ih]
    · have absent : s ∉ freshStates (s :: seen) rest := fun member =>
        ((mem_freshStates _ _).mp member).2 (by simp)
      simp [freshStates, known, absent, ih]

def distinctStates [DecidableEq State] (candidates : List State) : List State := freshStates [] candidates

theorem mem_distinctStates [DecidableEq State] (candidates : List State) (s : State) :
    s ∈ distinctStates candidates ↔ s ∈ candidates := by simp [distinctStates, mem_freshStates]

section Search

variable {n k : Nat} (machine : BoundaryMachine (Fin n) (Fin k) Output)

private def freshSuccessors (done : List (Fin n)) (head : Fin n) (rest : List (Fin n)) : List (Fin n) :=
  freshStates (done ++ head :: rest) ((List.finRange k).map fun u => machine.advance u head)

private def scanReachable : Nat → List (Fin n) → List (Fin n) → List (Fin n)
  | 0, done, _ => done
  | _ + 1, done, [] => done
  | fuel + 1, done, head :: rest =>
    scanReachable fuel (head :: done) (rest ++ machine.freshSuccessors done head rest)

private structure WorklistInvariant (seeds done queued : List (Fin n)) : Prop where
  unique : (done ++ queued).Nodup
  includes : ∀ s ∈ seeds, s ∈ done ++ queued
  reached : ∀ s ∈ done ++ queued, machine.ReachFrom seeds s
  explored : ∀ s ∈ done, ∀ u, machine.advance u s ∈ done ++ queued

private theorem next_worklist {seeds done rest : List (Fin n)} {head : Fin n}
    (invariant : machine.WorklistInvariant seeds done (head :: rest)) :
    machine.WorklistInvariant seeds (head :: done) (rest ++ machine.freshSuccessors done head rest) := by
  let old := done ++ head :: rest
  let candidates := (List.finRange k).map fun u => machine.advance u head
  let added := machine.freshSuccessors done head rest
  have fresh (s : Fin n) : s ∈ added ↔ s ∈ candidates ∧ s ∉ old := mem_freshStates _ _
  have moved : old.Perm ((head :: done) ++ rest) := List.perm_middle
  have members (s : Fin n) : s ∈ (head :: done) ++ (rest ++ added) ↔ s ∈ old ∨ s ∈ candidates := by
    rw [← List.append_assoc, List.mem_append, ← moved.mem_iff, fresh]
    by_cases known : s ∈ old <;> simp [known]
  refine ⟨?_, fun s present => (members s).mpr (Or.inl (invariant.includes s present)), ?_, ?_⟩
  · change List.Pairwise (· ≠ ·) ((head :: done) ++ (rest ++ added))
    rw [← List.append_assoc, List.pairwise_append]
    refine ⟨moved.nodup_iff.mp invariant.unique, freshStates_distinct _ _, ?_⟩
    intro s oldMember t newMember eq
    exact ((fresh t).mp newMember).2 (moved.mem_iff.mpr (eq ▸ oldMember))
  · intro s present
    rcases (members s).mp present with known | new
    · exact invariant.reached s known
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp new
      exact reachFrom_next (invariant.reached head (by simp)) u
  · intro s present u
    apply (members _).mpr
    rcases List.mem_cons.mp present with same | earlier
    · subst s
      exact Or.inr (List.mem_map_of_mem (mem_finRange u))
    · exact Or.inl (invariant.explored s earlier u)

private theorem scan_valid (fuel : Nat) (seeds done queued : List (Fin n)) (enough : n ≤ done.length + fuel)
    (invariant : machine.WorklistInvariant seeds done queued) :
    machine.WorklistInvariant seeds (machine.scanReachable fuel done queued) [] := by
  induction fuel generalizing done queued with
  | zero =>
    have count := nodup_length_of_subset (done ++ queued) (List.finRange n) invariant.unique
      (fun state _ => mem_finRange state)
    simp only [List.length_append, List.length_finRange] at count
    have empty : queued = [] := List.length_eq_zero_iff.mp (by omega)
    subst queued
    exact invariant
  | succ fuel ih =>
    cases queued with
    | nil => exact invariant
    | cons head rest =>
      exact ih _ _ (by simp only [List.length_cons]; omega) (machine.next_worklist invariant)

/-- A FIFO search evaluates only the outgoing transitions of states it discovers. -/
def reachableStates (seeds : List (Fin n)) : List (Fin n) :=
  (machine.scanReachable n [] (freshStates [] seeds)).reverse

private theorem reachable_invariant (seeds : List (Fin n)) :
    machine.WorklistInvariant seeds (machine.scanReachable n [] (freshStates [] seeds)) [] := by
  apply machine.scan_valid n seeds [] _ (by simp)
  exact ⟨freshStates_distinct _ _, fun s belongs => by simpa [mem_freshStates] using belongs,
    fun s belongs => ⟨s, by simpa [mem_freshStates] using belongs, [], rfl⟩, by simp⟩

theorem reachableStates_distinct (seeds : List (Fin n)) : (machine.reachableStates seeds).Nodup := by
  apply (List.reverse_perm _).nodup_iff.mpr
  simpa using (machine.reachable_invariant seeds).unique

theorem mem_reachableStates (seeds : List (Fin n)) (s : Fin n) :
    s ∈ machine.reachableStates seeds ↔ machine.ReachFrom seeds s := by
  let invariant := machine.reachable_invariant seeds
  simp only [reachableStates, List.mem_reverse]
  constructor
  · intro found
    exact invariant.reached s (by simpa using found)
  · intro reached
    have final := machine.reachFrom_invariant seeds (· ∈ machine.scanReachable n [] (freshStates [] seeds))
      (fun s present => by simpa using invariant.includes s present)
      (fun s present u => by simpa using invariant.explored s present u) reached
    exact final

end Search

theorem reachable_list_closed {n k : Nat} (machine : BoundaryMachine (Fin n) (Fin k) Output)
    (seeds states : List (Fin n)) (checked : machine.reachableStates seeds = states) :
    ∀ s ∈ states, ∀ u, machine.advance u s ∈ states := by
  rw [← checked]
  exact fun s found u => (machine.mem_reachableStates seeds _).mpr
    (reachFrom_next ((machine.mem_reachableStates seeds s).mp found) u)

@[nospecialize] def restrictClosed [DecidableEq State] (machine : BoundaryMachine State Input Output) (states : List State)
    (closed : ∀ s ∈ states, ∀ u, machine.advance u s ∈ states) : BoundaryMachine (Fin states.length) Input Output where
  emit s := machine.emit states[s]
  advance u s := ⟨states.idxOf (machine.advance u states[s]),
    List.idxOf_lt_length (closed _ (List.getElem_mem s.isLt) u)⟩

def restrictClosedEmbedding [DecidableEq State] (machine : BoundaryMachine State Input Output) (states : List State)
    (closed : ∀ s ∈ states, ∀ u, machine.advance u s ∈ states) :
    (machine.restrictClosed states closed).Encoding machine where
  encode s := states[s]
  emit_preserved _ := rfl
  advance_preserved u s := by
    let next := machine.advance u states[s]
    have bound := List.idxOf_lt_length (closed _ (List.getElem_mem s.isLt) u)
    change next = states[states.idxOf next]'bound
    exact (beq_iff_eq.mp (@List.findIdx_getElem State (fun v => v == next) states bound)).symm

/-- The searched-and-indexed machine has exactly the states reachable from the prescribed seeds. -/
theorem restrictReachable_image {n k : Nat} (machine : BoundaryMachine (Fin n) (Fin k) Output)
    (seeds states : List (Fin n)) (checked : machine.reachableStates seeds = states) (s : Fin n) :
    (∃ i, (machine.restrictClosedEmbedding states (machine.reachable_list_closed seeds states checked)).encode i = s) ↔
      machine.ReachFrom seeds s := by
  rw [← machine.mem_reachableStates seeds, checked, List.mem_iff_getElem]
  exact ⟨fun ⟨i, same⟩ => ⟨i.val, i.isLt, same⟩, fun ⟨i, bound, same⟩ => ⟨⟨i, bound⟩, same⟩⟩

section SeedTraces

variable {n k classes m : Nat} (machine : BoundaryMachine (Fin n) (Fin k) Output)
variable (seeds states : List (Fin n)) (checked : machine.reachableStates seeds = states)

def seedIndex (seed : Fin n) (member : seed ∈ seeds) : Fin states.length :=
  ⟨states.idxOf seed, List.idxOf_lt_length (by
    rw [← checked]
    exact (machine.mem_reachableStates seeds seed).mpr ⟨seed, member, [], rfl⟩)⟩

theorem reachableBehavior_seed_trace
    (quotient : (machine.restrictClosed states (machine.reachable_list_closed seeds states checked)).FiniteBehavior classes)
    (seed : Fin n) (member : seed ∈ seeds) (commands : List (Fin k)) :
    quotient.machine.emit (quotient.machine.run (quotient.code (machine.seedIndex seeds states checked seed member)) commands) =
      machine.emit (machine.run seed commands) := by
  let embedding := machine.restrictClosedEmbedding states (machine.reachable_list_closed seeds states checked)
  let index := machine.seedIndex seeds states checked seed member
  have correct : embedding.encode index = seed := by
    change states[states.idxOf seed]'index.isLt = seed
    exact beq_iff_eq.mp (@List.findIdx_getElem (Fin n) (fun s => s == seed) states index.isLt)
  change quotient.machine.emit (quotient.machine.run (quotient.encoding.encode index) commands) = _
  rw [quotient.encoding.run_preserved, quotient.encoding.emit_preserved, ← embedding.emit_preserved,
    ← embedding.run_preserved, correct]

/-- The lower bound applies to any deterministic seed-trace implementation, even if it remembers the input history. -/
theorem reachable_trace_lower_bound
    (quotient : (machine.restrictClosed states (machine.reachable_list_closed seeds states checked)).FiniteBehavior classes)
    (target : BoundaryMachine (Fin m) (Fin k) Output) (start : Fin n → Fin m)
    (faithful : ∀ seed ∈ seeds, ∀ commands,
      target.emit (target.run (start seed) commands) = machine.emit (machine.run seed commands)) : classes ≤ m := by
  let embedding := machine.restrictClosedEmbedding states (machine.reachable_list_closed seeds states checked)
  let restricted := machine.restrictClosed states (machine.reachable_list_closed seeds states checked)
  have traceForClass (i : Fin classes) : ∃ state : Fin m, ∀ commands,
      target.emit (target.run state commands) = restricted.emit (restricted.run (quotient.choose i) commands) := by
    have entered := (machine.restrictReachable_image seeds states checked (embedding.encode (quotient.choose i))).mp
      ⟨quotient.choose i, rfl⟩
    obtain ⟨seed, member, before, reached⟩ := entered
    refine ⟨target.run (start seed) before, fun commands => ?_⟩
    rw [← target.run_append, faithful seed member, machine.run_append, reached]
    change machine.emit (machine.run (embedding.encode (quotient.choose i)) commands) = _
    rw [embedding.run_preserved, embedding.emit_preserved]
  let representation : Fin classes → Fin m := fun i => Classical.choose (traceForClass i)
  have injective (a b : Fin classes) (same : representation a = representation b) : a = b := by
    have related : restricted.Equivalent (quotient.choose a) (quotient.choose b) := fun commands => by
      rw [← Classical.choose_spec (traceForClass a) commands, ← Classical.choose_spec (traceForClass b) commands]
      exact congrArg (fun state => target.emit (target.run state commands)) same
    exact (quotient.covers a).symm.trans (((quotient.exactClass _ _).mpr related).trans (quotient.covers b))
  have distinct : ((List.finRange classes).map representation).Nodup :=
    List.pairwise_map.mpr ((finRange_distinct classes).imp (fun different same => different (injective _ _ same)))
  have bound := nodup_length_of_subset _ (List.finRange m) distinct (fun j _ => mem_finRange j)
  simpa only [List.length_map, List.length_finRange] using bound

end SeedTraces

end CVLab.BoundaryMachine
