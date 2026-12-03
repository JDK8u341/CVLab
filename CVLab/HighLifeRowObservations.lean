import CVLab.HighLifeRowSeams
import CVLab.ReachableFeedback

namespace CVLab.HighLifeRowBlocks

/-- The observation theory for a row word uses only unary values and
    directed Boolean implications. -/
inductive Clause (Name : Type) where
  | reject : Clause Name
  | pin : Name → Bool → Clause Name
  | arrow : Name → Name → Clause Name
  deriving DecidableEq

namespace Clause

@[nospecialize] def eval (value : Name → Bool) : Clause Name → Bool
  | .reject => false
  | .pin name bit => value name == bit
  | .arrow src dst => !value src || value dst

@[nospecialize] def rename (name : α → β) : Clause α → Clause β
  | .reject => .reject
  | .pin key bit => .pin (name key) bit
  | .arrow src dst => .arrow (name src) (name dst)

theorem eval_rename (name : α → β) (value : β → Bool) (c : Clause α) :
    (c.rename name).eval value = c.eval (value ∘ name) := by cases c <;> rfl

end Clause

/-- Use false for the left role and true for the current role. At odd phase,
    the first row is one implication, with its direction reversed at phase three. -/
private def localClauses (t r : Fin 4) (wanted : Bool) : List (Clause Bool) :=
  if r.val = 0 then
    if phaseOdd t then
      let source := decide (2 ≤ t.val)
      if wanted then [.arrow source (!source)] else [.pin source true,.pin (!source) false]
    else if wanted then [.reject] else []
  else if r.val = 2 then
    if phaseOdd t == wanted then [] else [.reject]
  else
    [.pin true (Bool.xor wanted (Bool.xor (decide (2 ≤ t.val)) (decide (r.val = 3))))]

private theorem localClauses_exact : ∀ (t r : Fin 4) (a b wanted : Bool),
    ((localClauses t r wanted).all (Clause.eval fun key => if key then b else a)) =
      ((phaseCode t a b).testBit r.val == wanted) := by decide +kernel

structure Observation where
  clock : Int
  point : Point
  bit : Bool

def Observation.rowIndex (obs : Observation) : Fin 4 :=
  ⟨(obs.point.2%4).toNat,by
    have lo := Int.emod_nonneg obs.point.2 (by decide : (4 : Int) ≠ 0)
    have hi := Int.emod_lt_of_pos obs.point.2 (by decide : (0 : Int) < 4)
    omega⟩

def Observation.binds (obs : Observation) (name : Int → Name) (role : Bool) : Name :=
  let i := obs.point.2/4
  name (if role then i else i-1)

@[nospecialize] def Observation.compile (name : Int → Name) (obs : Observation) : List (Clause Name) :=
  (localClauses (phase obs.clock) obs.rowIndex obs.bit).map (Clause.rename (obs.binds name))

def Observation.accepts (obs : Observation) (name : Int → Name) (value : Name → Bool) : Bool :=
  read (value ∘ name) obs.clock obs.point == obs.bit

theorem Observation.compile_exact (name : Int → Name) (obs : Observation) (value : Name → Bool) :
    (obs.compile name).all (Clause.eval value) = obs.accepts name value := by
  unfold Observation.compile Observation.accepts
  rw [List.all_map]
  simp only [Function.comp_def,Clause.eval_rename]
  have assigned : (fun role => value (obs.binds name role)) =
      (fun role : Bool => if role then value (name (obs.point.2/4)) else value (name (obs.point.2/4-1))) := by
    funext role
    cases role <;> rfl
  rw [assigned]
  exact localClauses_exact (phase obs.clock) obs.rowIndex
    (value (name (obs.point.2/4-1))) (value (name (obs.point.2/4))) obs.bit

@[nospecialize] def compileHistory (name : Int → Name) (history : List Observation) : List (Clause Name) :=
  history.flatMap (Observation.compile name)

theorem compileHistory_exact (name : Int → Name) (history : List Observation) (value : Name → Bool) :
    (compileHistory name history).all (Clause.eval value) = history.all (fun obs => obs.accepts name value) := by
  induction history with
  | nil => rfl
  | cons head tail ih =>
    simp only [compileHistory,List.flatMap_cons,List.all_append,List.all_cons,
      Observation.compile_exact]
    rw [← compileHistory,ih]

namespace Clause

/-- Two names are enough to program any clause into a private pair of
    consecutive source slots. The fallback is only used for a constant. -/
def ports (fallback : Name) : Clause Name → Name × Name
  | .reject => (fallback,fallback)
  | .pin name _ => (name,name)
  | .arrow src dst => (src,dst)

def probe (site : Int) : Clause Name → Observation
  | .reject => ⟨0,(0,4*site),true⟩
  | .pin _ bit => ⟨0,(0,4*site+1),bit⟩
  | .arrow _ _ => ⟨1,(0,4*site),true⟩

theorem probe_exact (site : Int) (name : Int → Name) (fallback : Name) (c : Clause Name)
    (left : name (site-1) = (c.ports fallback).1) (right : name site = (c.ports fallback).2) :
    (c.probe site).compile name = [c] := by
  have atZero : (4*site)/4 = site ∧ (4*site)%4 = 0 := by omega
  have atOne : (4*site+1)/4 = site ∧ (4*site+1)%4 = 1 := by omega
  have zeroRow (clock : Int) (bit : Bool) :
      (Observation.mk clock (0,4*site) bit).rowIndex = (0 : Fin 4) := by
    apply Fin.ext
    simp [Observation.rowIndex,atZero.2]
  have firstRow (clock : Int) (bit : Bool) :
      (Observation.mk clock (0,4*site+1) bit).rowIndex = (1 : Fin 4) := by
    apply Fin.ext
    simp [Observation.rowIndex,atOne.2]
  cases c with
  | reject =>
    rw [probe,Observation.compile,zeroRow]
    rfl
  | pin key bit =>
    rw [probe,Observation.compile,firstRow]
    change [Clause.pin (name ((4*site+1)/4)) (Bool.xor bit false)] = [Clause.pin key bit]
    rw [atOne.1,right]
    cases bit <;> rfl
  | arrow src dst =>
    rw [probe,Observation.compile,zeroRow]
    change [Clause.arrow (name ((4*site)/4-1)) (name ((4*site)/4))] = [Clause.arrow src dst]
    rw [atZero.1,left,right]
    rfl

end Clause

namespace Clause

private def seeds (clauses : List (Clause Name)) : List Name :=
  clauses.filterMap fun c => match c with
    | .pin key true => some key
    | _ => none

private theorem mem_seeds (clauses : List (Clause Name)) (key : Name) :
    key ∈ seeds clauses ↔ .pin key true ∈ clauses := by
  simp only [seeds,List.mem_filterMap]
  constructor
  · rintro ⟨c,occurs,success⟩
    cases c with
    | reject => contradiction
    | arrow src dst => contradiction
    | pin name bit =>
      cases bit
      · contradiction
      · simp only [Option.some.injEq] at success
        subst name
        exact occurs
  · intro found
    exact ⟨.pin key true,found,rfl⟩

private def advance (clause : Clause (Fin n)) (state : Fin n) : Fin n :=
  match clause with
  | .arrow src dst => if state = src then dst else state
  | _ => state

private def machine (clauses : Array (Clause (Fin n))) : BoundaryMachine (Fin n) (Fin clauses.size) Unit :=
  ⟨fun i s => advance clauses[i] s,fun _ => ()⟩

private def reachable (clauses : List (Clause (Fin n))) : List (Fin n) :=
  (machine clauses.toArray).reachableStates (seeds clauses)

/-- Assign true to precisely the names that are forced by positive pins. -/
def candidate (clauses : List (Clause (Fin n))) : Fin n → Bool :=
  let reached := reachable clauses
  reached.contains

private theorem candidate_true (clauses : List (Clause (Fin n))) (key : Fin n) :
    candidate clauses key = true ↔ key ∈ reachable clauses := List.contains_iff_mem

/-- Directed propagation through the compiled clauses, with the
    originating positive pin retained in the logical derivation. -/
inductive Forced (clauses : List (Clause Name)) : Name → Prop where
  | pinned : .pin key true ∈ clauses → Forced clauses key
  | step : .arrow src dst ∈ clauses → Forced clauses src → Forced clauses dst

private theorem candidate_pin (clauses : List (Clause (Fin n))) (key : Fin n)
    (present : .pin key true ∈ clauses) : candidate clauses key = true := by
  apply (candidate_true clauses key).mpr
  apply (BoundaryMachine.mem_reachableStates ..).mpr
  exact ⟨key,(mem_seeds clauses key).mpr present,[],rfl⟩

private theorem candidate_arrow (clauses : List (Clause (Fin n))) (a b : Fin n)
    (present : .arrow a b ∈ clauses) (source : candidate clauses a = true) :
    candidate clauses b = true := by
  obtain ⟨i,hi,atIndex⟩ := List.mem_iff_getElem.mp present
  let j : Fin clauses.toArray.size := ⟨i,by simpa using hi⟩
  have input : (machine clauses.toArray).advance j a = b := by
    change advance clauses.toArray[j] a = b
    simp [j,atIndex,advance]
  rw [← input]
  apply (candidate_true clauses _).mpr
  exact BoundaryMachine.reachable_list_closed _ _ _ rfl _ ((candidate_true clauses a).mp source) j

theorem candidate_iff_forced (clauses : List (Clause (Fin n))) (key : Fin n) :
    candidate clauses key = true ↔ Forced clauses key := by
  constructor
  · intro forced
    have reached := (BoundaryMachine.mem_reachableStates ..).mp ((candidate_true clauses key).mp forced)
    apply BoundaryMachine.reachFrom_invariant _ _ (Forced clauses) _ _ reached
    · exact fun seed found => .pinned ((mem_seeds clauses seed).mp found)
    · intro current known command
      change Forced clauses (advance clauses.toArray[command] current)
      generalize indexed : clauses.toArray[command] = c
      cases c with
      | reject => exact known
      | pin => exact known
      | arrow src dst =>
        by_cases same : current = src
        · subst current
          have listed : .arrow src dst ∈ clauses := by
            rw [← indexed]
            change clauses[command.val]'(by simp [command.isLt]) ∈ clauses
            exact List.getElem_mem _
          simpa [advance] using Forced.step listed known
        · simpa [advance,same] using known
  · intro proof
    induction proof with
    | pinned pin => exact candidate_pin _ _ pin
    | step arrow _ ih => exact candidate_arrow _ _ _ arrow ih

theorem candidate_least (clauses : List (Clause (Fin n))) (value : Fin n → Bool)
    (satisfies : clauses.all (eval value) = true) (key : Fin n) (forced : candidate clauses key = true) :
    value key = true := by
  have reached := (BoundaryMachine.mem_reachableStates ..).mp ((candidate_true clauses key).mp forced)
  apply BoundaryMachine.reachFrom_invariant _ _ (fun x => value x = true) _ _ reached
  · intro seed present
    have checked := List.all_eq_true.mp satisfies _ ((mem_seeds clauses seed).mp present)
    simpa [eval] using checked
  · intro current live command
    change value (advance clauses.toArray[command] current) = true
    generalize indexed : clauses.toArray[command] = c
    have seen : c ∈ clauses := by
      rw [← indexed]
      change clauses[command.val]'(by simp [command.isLt]) ∈ clauses
      exact List.getElem_mem _
    have checked := List.all_eq_true.mp satisfies c seen
    cases c with
    | reject => exact live
    | pin => exact live
    | arrow src dst =>
      by_cases same : current = src
      · subst current
        simpa [advance,eval,live] using checked
      · simpa [advance,same] using live

theorem candidate_completes (clauses : List (Clause (Fin n))) (value : Fin n → Bool)
    (satisfies : clauses.all (eval value) = true) : clauses.all (eval (candidate clauses)) = true := by
  apply List.all_eq_true.mpr
  intro c present
  cases c with
  | reject => exact List.all_eq_true.mp satisfies .reject present
  | arrow src dst =>
    by_cases forced : candidate clauses src = true
    · simp [eval,forced,candidate_arrow clauses src dst present forced]
    · simp [eval,Bool.eq_false_iff.mpr forced]
  | pin key bit =>
    cases bit with
    | true => simp [eval,candidate_pin clauses key present]
    | false =>
      have notTrue : candidate clauses key ≠ true := by
        intro forced
        have live := candidate_least clauses value satisfies key forced
        have checked := List.all_eq_true.mp satisfies (.pin key false) present
        simp [eval,live] at checked
      simp [eval,Bool.eq_false_iff.mpr notTrue]

@[nospecialize] def solve (clauses : List (Clause (Fin n))) : Option (Fin n → Bool) :=
  let value := candidate clauses
  if clauses.all (eval value) then some value else none

theorem solve_some (clauses : List (Clause (Fin n))) (value : Fin n → Bool)
    (found : solve clauses = some value) :
    clauses.all (eval value) = true ∧ value = candidate clauses := by
  dsimp only [solve] at found
  split at found
  · rename_i good
    cases found
    exact ⟨good,rfl⟩
  · contradiction

theorem solve_none (clauses : List (Clause (Fin n))) :
    solve clauses = none ↔ ¬ ∃ value, clauses.all (eval value) = true := by
  constructor
  · rintro none ⟨value,satisfies⟩
    simp [solve,candidate_completes clauses value satisfies] at none
  · intro impossible
    dsimp only [solve]
    split
    · rename_i found
      exact (impossible ⟨candidate clauses,found⟩).elim
    · rfl

theorem solve_none_iff_conflict (clauses : List (Clause (Fin n))) :
    solve clauses = none ↔
      .reject ∈ clauses ∨ ∃ key, .pin key false ∈ clauses ∧ Forced clauses key := by
  constructor
  · intro failed
    apply Classical.byContradiction
    intro absent
    have valid : clauses.all (eval (candidate clauses)) = true := by
      apply List.all_eq_true.mpr
      intro c listed
      cases c with
      | reject => exact (absent (Or.inl listed)).elim
      | arrow src dst =>
        by_cases forced : candidate clauses src = true
        · simp [eval,forced,candidate_arrow clauses src dst listed forced]
        · simp [eval,Bool.eq_false_iff.mpr forced]
      | pin name bit =>
        cases bit with
        | true => simp [eval,candidate_pin clauses name listed]
        | false =>
          have zero : candidate clauses name = false := Bool.eq_false_iff.mpr fun one =>
            absent (Or.inr ⟨name,listed,(candidate_iff_forced clauses name).mp one⟩)
          simp [eval,zero]
    simp [solve,valid] at failed
  · intro conflict
    apply (solve_none clauses).mpr
    rintro ⟨v,valid⟩
    cases conflict with
    | inl reject => exact Bool.noConfusion (List.all_eq_true.mp valid .reject reject)
    | inr blocked =>
      obtain ⟨key,listed,forced⟩ := blocked
      have one := candidate_least clauses v valid key ((candidate_iff_forced clauses key).mpr forced)
      have check := List.all_eq_true.mp valid (.pin key false) listed
      simp [eval,one] at check

end Clause

def solveHistory (name : Int → Fin n) (history : List Observation) : Option (Fin n → Bool) :=
  Clause.solve (compileHistory name history)

theorem solveHistory_some (name : Int → Fin n) (history : List Observation) (value : Fin n → Bool)
    (found : solveHistory name history = some value) :
    ∀ obs ∈ history, obs.accepts name value = true := by
  have checked := (Clause.solve_some _ _ found).1
  exact List.all_eq_true.mp ((compileHistory_exact name history value) ▸ checked)

theorem solveHistory_none (name : Int → Fin n) (history : List Observation) :
    solveHistory name history = none ↔ ¬ ∃ value, ∀ obs ∈ history, obs.accepts name value = true := by
  simp only [solveHistory,Clause.solve_none,compileHistory_exact,List.all_eq_true]

theorem solveHistory_least (name : Int → Fin n) (history : List Observation) (value alternative : Fin n → Bool)
    (found : solveHistory name history = some value)
    (satisfies : ∀ obs ∈ history, obs.accepts name alternative = true)
    (key : Fin n) (forced : value key = true) : alternative key = true := by
  have least := (Clause.solve_some _ _ found).2
  have checked : (compileHistory name history).all (Clause.eval alternative) = true := by
    rw [compileHistory_exact]
    exact List.all_eq_true.mpr satisfies
  rw [least] at forced
  exact Clause.candidate_least _ _ checked key forced

/-- A checked result is a closed source assignment. Observations are
    construction conditions, and subsequent reads are unconditional. -/
structure Solution (name : Int → Fin n) (history : List Observation) where
  value : Fin n → Bool
  valid : ∀ obs ∈ history, obs.accepts name value = true

def solveCertified (name : Int → Fin n) (history : List Observation) : Option (Solution name history) :=
  match found : solveHistory name history with
  | none => none
  | some value => some ⟨value,solveHistory_some name history value found⟩

def Solution.decode {name : Int → Fin n} {history : List Observation} (solution : Solution name history)
    (clock : Int) : Config := read (solution.value ∘ name) clock

theorem Solution.read_observed {name : Int → Fin n} {history : List Observation} (solution : Solution name history)
    (obs : Observation) (member : obs ∈ history) : solution.decode obs.clock obs.point = obs.bit :=
  beq_iff_eq.mp (solution.valid obs member)

theorem Solution.read_advance {name : Int → Fin n} {history : List Observation} (solution : Solution name history)
    (clock : Int) (extra : Nat) :
    solution.decode (clock+extra) = evolve highLife extra (solution.decode clock) :=
  HighLifeRowBlocks.read_advance (solution.value ∘ name) clock extra

end CVLab.HighLifeRowBlocks
