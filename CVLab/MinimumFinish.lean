import Std

namespace CVLab.MinimumFinish

/-- Select a witness and its score without discarding its provenance. -/
def choose (finish : α → Int) (first second : Option α) : Option α :=
  match first,second with
  | none,candidate => candidate
  | candidate,none => candidate
  | some a,some b => if finish a ≤ finish b then some a else some b

theorem choose_sound (finish : α → Int) {first second : Option α} {a : α}
    (selected : choose finish first second = some a) :
    first = some a ∨ second = some a := by
  cases first <;> cases second <;> simp [choose] at selected ⊢ <;> try assumption
  split at selected <;> simp_all

theorem choose_bound (finish : α → Int) {first second : Option α} {a : α}
    (present : first = some a ∨ second = some a) :
    ∃ b, choose finish first second = some b ∧ finish b ≤ finish a := by
  rcases present with rfl|rfl
  · cases second with
    | none => exact ⟨a,rfl,Int.le_refl _⟩
    | some other =>
      change ∃ b, (if finish a ≤ finish other then some a else some other) = some b ∧ _
      split
      · exact ⟨a,rfl,Int.le_refl _⟩
      · exact ⟨other,rfl,by omega⟩
  · cases first with
    | none => exact ⟨a,rfl,Int.le_refl _⟩
    | some other =>
      change ∃ b, (if finish other ≤ finish a then some other else some a) = some b ∧ _
      split
      · exact ⟨other,rfl,by assumption⟩
      · exact ⟨a,rfl,Int.le_refl _⟩

def select (finish : α → Int) (candidates : List (Option α)) : Option α :=
  candidates.foldl (choose finish) none

private theorem fold_sound (finish : α → Int) (candidates : List (Option α))
    (current : Option α) (a : α) (selected : candidates.foldl (choose finish) current = some a) :
    current = some a ∨ some a ∈ candidates := by
  induction candidates generalizing current with
  | nil => exact .inl selected
  | cons head tail prior =>
    rcases prior _ selected with chosen|chosen
    · rcases choose_sound finish chosen with same|same
      · exact .inl same
      · exact .inr (List.mem_cons.mpr (.inl same.symm))
    · exact .inr (List.mem_cons_of_mem _ chosen)

theorem select_sound (finish : α → Int) {candidates : List (Option α)} {a : α}
    (selected : select finish candidates = some a) : some a ∈ candidates :=
  (fold_sound finish candidates none a selected).resolve_left (by simp)

private theorem fold_bound (finish : α → Int) (candidates : List (Option α))
    (current : Option α) (a : α) (present : current = some a ∨ some a ∈ candidates) :
    ∃ b, candidates.foldl (choose finish) current = some b ∧ finish b ≤ finish a := by
  induction candidates generalizing current a with
  | nil =>
    exact ⟨a,present.resolve_right (by simp),Int.le_refl _⟩
  | cons head tail prior =>
    have step : current = some a ∨ head = some a ∨ some a ∈ tail := by
      simpa [eq_comm (a := some a)] using present
    rcases step with same|same|inTail
    · obtain ⟨b,chosen,le⟩ := choose_bound finish (.inl same : current = some a ∨ head = some a)
      obtain ⟨c,last,le'⟩ := prior _ b (.inl chosen)
      exact ⟨c,last,Int.le_trans le' le⟩
    · obtain ⟨b,chosen,le⟩ := choose_bound finish (.inr same : current = some a ∨ head = some a)
      obtain ⟨c,last,le'⟩ := prior _ b (.inl chosen)
      exact ⟨c,last,Int.le_trans le' le⟩
    · exact prior _ a (.inr inTail)

theorem select_bound (finish : α → Int) {candidates : List (Option α)} {a : α}
    (present : some a ∈ candidates) :
    ∃ b, select finish candidates = some b ∧ finish b ≤ finish a :=
  fold_bound finish candidates none a (.inr present)

/-- The executable transition. Its relation also describes every valid move
    with the same endpoints, including witnesses that finish later. -/
structure Model (State : Type) where
  finish : State → Int
  start : State
  extend : Nat → Nat → State → Option State
  Step : Nat → Nat → State → State → Prop
  sound : ∀ i j before after, extend i j before = some after → Step i j before after
  dominate : ∀ i j before earlier after, finish earlier ≤ finish before → Step i j before after →
    ∃ next, extend i j earlier = some next ∧ finish next ≤ finish after

inductive Reach (model : Model State) : Nat → State → Prop
  | start : Reach model 0 model.start
  | step : i < j → Reach model i before → model.Step i j before after → Reach model j after

def entry (items : List (Option State)) (i : Nat) : Option State :=
  items[i]?.getD none

private def incoming (model : Model State) (j : Nat) (items : List (Option State)) :
    List (Option State) :=
  (List.range j).map fun i => (entry items i).bind (model.extend i j)

/-- A forward dynamic program storing one realizable witness per prefix. -/
def table (model : Model State) : Nat → List (Option State)
  | 0 => [some model.start]
  | n+1 =>
    let earlier := table model n
    earlier ++ [select model.finish (incoming model (n+1) earlier)]

def solve (model : Model State) (n : Nat) : Option State := entry (table model n) n

theorem table_length (model : Model State) (n : Nat) : (table model n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n prior => simp [table,prior]

private theorem previous (model : Model State) (n i : Nat) (lt : i ≤ n) :
    entry (table model (n+1)) i = entry (table model n) i := by
  change ((table model n) ++ [_])[i]?.getD none = (table model n)[i]?.getD none
  rw [List.getElem?_append_left (by rw [table_length]; omega)]

private theorem at_prefix (model : Model State) (n i : Nat) (le : i ≤ n) :
    entry (table model n) i = solve model i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n prior =>
    by_cases same : i = n+1
    · subst i
      rfl
    · have low : i ≤ n := by omega
      rw [previous model n i low,prior low]

private theorem solve_next (model : Model State) (n : Nat) :
    solve model (n+1) = select model.finish (incoming model (n+1) (table model n)) := by
  change ((table model n) ++ [_])[n+1]?.getD none = _
  rw [List.getElem?_append_right (by simp only [table_length,Nat.le_refl])]
  simp [table_length]

theorem solve_sound (model : Model State) (n : Nat) (state : State)
    (selected : solve model n = some state) : Reach model n state := by
  induction n using Nat.strongRecOn generalizing state with
  | ind n prior =>
    cases n with
    | zero =>
      have h : model.start = state := Option.some.inj selected
      subst state
      exact .start
    | succ n =>
      rw [solve_next] at selected
      obtain ⟨i,mem,found⟩ := List.mem_map.mp (select_sound _ selected)
      have lt := List.mem_range.mp mem
      obtain ⟨before,stored,advanced⟩ := Option.bind_eq_some.mp found
      rw [at_prefix model n i (by omega)] at stored
      exact .step lt (prior i lt before stored) (model.sound i _ before state advanced)

theorem solve_dominates (model : Model State) {n : Nat} {state : State}
    (existsState : Reach model n state) :
    ∃ earlier, solve model n = some earlier ∧ model.finish earlier ≤ model.finish state := by
  induction existsState with
  | start => exact ⟨_,rfl,Int.le_refl _⟩
  | @step i j before after lt _ step prior =>
    obtain ⟨earlier,stored,le⟩ := prior
    obtain ⟨next,advanced,bound⟩ := model.dominate i j before earlier after le step
    cases j with
    | zero => omega
    | succ j =>
      rw [solve_next]
      have mem : some next ∈ incoming model (j+1) (table model j) := by
        refine List.mem_map.mpr ⟨i,List.mem_range.mpr lt,?_⟩
        rw [at_prefix model j i (by omega),stored]
        exact advanced
      obtain ⟨best,chosen,finishLe⟩ := select_bound _ mem
      exact ⟨best,chosen,Int.le_trans finishLe bound⟩

end CVLab.MinimumFinish
