import CVLab.FrontSixthManyMeasure
import CVLab.FrontSixthSide

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.Sharp

open SharedProgram
open FrontFifth.History.OrdinalActionProgram (Kind)
open FrontStream (span)
open Universal (compile RightZero locate rightZero_eight)
open Graph (Value)
open Multiplicity (mapEnv)

variable {n : Nat}

/-- One variable, no literal padding. -/
def projection (i : Fin n) : Request n :=
  ⟨[.action],false,60,.ret .here,.cons (.var i) .nil,8⟩

private def scope : Nat → List Kind
  | 0 => []
  | k+1 => .action :: scope k

private def variables : (xs : List (Fin n)) → Env (Value (Slot n)) (scope xs.length)
  | [] => .nil
  | i::xs => .cons (.var i) (variables xs)

/-- One concatenation per input and a zero-width literal for the
    empty sum. Each input appears exactly once. -/
private def chain : (k : Nat) → Program (ActionProgram.Op false 60) (scope k) .action
  | 0 => .node (.block false 0) .nil (.ret .here)
  | k+1 =>
    let tail : Program (ActionProgram.Op false 60) (.action :: scope k) .action :=
      (chain k).rename (fun r => .there r)
    tail.bind (.node .concat (.cons (.there .here) (.cons .here .nil)) (.ret .here))

def joined (n : Nat) : Request n :=
  let xs := List.finRange n
  ⟨scope xs.length,false,60,chain xs.length,variables xs,8*n+1⟩

def requests (n : Nat) : List (Request n) := joined n :: (List.finRange n).map projection

theorem length (n : Nat) : (requests n).length = n+1 := by
  simp only [requests,List.length_cons,List.length_map,List.length_finRange]

private theorem chain_nodes (k : Nat) : (chain k).nodes = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [chain,Program.bind_nodes,Program.rename_nodes,ih]
    rfl

theorem joined_nodes (n : Nat) : (joined n).graph.nodes = n+1 := by
  simp only [joined,chain_nodes,List.length_finRange]

private theorem measure_cons (i : Fin n) (xs : List (Fin n)) :
    measure (chain (i::xs).length) (variables (i::xs)) =
      Plan.add (Plan.unit i) (measure (chain xs.length) (variables xs)) := by
  change measure (chain (xs.length+1)) (variables (i::xs)) = _
  unfold measure
  rw [chain,Program.eval_bind]
  let ren : Renaming (scope xs.length) (.action :: scope xs.length) := fun r => .there r
  let run : Interpreter (ActionProgram.Op false 60) (Value (Plan n)) :=
    Graph.project (fun _ k => Plan.fixed k) Plan.add
  change Plan.add (Plan.unit i) (((chain xs.length).rename ren).eval (Value := Value (Plan n)) (s := .action) run
    (mapEnv Slot.plan (variables (i::xs)))) = _
  apply congrArg (Plan.add (Plan.unit i))
  exact Program.eval_rename run ren _ _ _ (fun _ => rfl)

private theorem measure_chain (xs : List (Fin n)) (w : Fin n → Nat) :
    (measure (chain xs.length) (variables xs)).eval w = (xs.map w).sum := by
  induction xs with
  | nil => exact Plan.eval_fixed 0 w
  | cons i xs ih =>
    rw [measure_cons,Plan.eval_add,Plan.eval_unit,ih,List.map_cons,List.sum_cons]

theorem eval_joined (w : Fin n → Nat) :
    (joined n).plan.eval w = ((List.finRange n).map w).sum :=
  measure_chain _ w

theorem eval_projection (i : Fin n) (w : Fin n → Nat) :
    (projection i).plan.eval w = w i :=
  Plan.eval_unit i w

theorem mem_requests (r : Request n) :
    r ∈ requests n ↔ r = joined n ∨ ∃ i, projection i = r := by
  simp only [requests,List.mem_cons,List.mem_map,mem_finRange,true_and]

theorem distinct (n : Nat) : (requests n).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    have bad : 8 = 8*n+1 := congrArg Request.target eq
    omega
  · apply List.pairwise_map.mpr
    apply (finRange_distinct n).imp
    intro i j ne eq
    change projection i = projection j at eq
    let w := fun k => if i = k then 9 else 8
    have same := congrArg (fun r : Request n => r.plan.eval w) eq
    simp only [eval_projection,w,ne,if_false,if_true] at same
    contradiction

/-- The contradiction is independent of lower bounds on widths and
    even applies at n = 0, when the empty sum is required to be one. -/
theorem impossible (w : Fin n → Nat) :
    ¬ ∀ r ∈ requests n, r.plan.eval w = r.target := by
  intro all
  have each (i : Fin n) : w i = 8 := by
    rw [← eval_projection i w]
    exact all _ ((mem_requests _).mpr (.inr ⟨i,rfl⟩))
  have sum (xs : List (Fin n)) : (xs.map w).sum = 8*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => rw [List.map_cons,List.sum_cons,each,ih,List.length_cons]; omega
  have total := all _ ((mem_requests _).mpr (.inl rfl))
  rw [eval_joined,sum,List.length_finRange] at total
  change 8*n = 8*n+1 at total
  omega

private def raise (i j : Fin n) : Nat := if i = j then 9 else 8

private theorem raise_sum (i : Fin n) (xs : List (Fin n)) (unique : xs.Nodup) :
    (xs.map (raise i)).sum = 8*xs.length + if i ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    simp only [List.map_cons,List.sum_cons,ih rest,List.length_cons,List.mem_cons,raise]
    by_cases eq : i = j
    · subst j
      simp only [fresh,if_false,if_true,true_or]
      omega
    · simp only [eq,false_or,if_false]
      omega

/-- The only widths needed for a proper subfamily are eight and nine.
    If one projection is absent we increase exactly that coordinate. -/
theorem widths_iff (rs : List (Request n)) (included : rs ⊆ requests n) :
    (∃ w : Fin n → Nat, (∀ i, w i = 8 ∨ w i = 9) ∧
      ∀ r ∈ rs, r.plan.eval w = r.target) ↔ ¬ requests n ⊆ rs := by
  constructor
  · rintro ⟨w,_,ok⟩ all
    exact impossible w (fun r mem => ok r (all mem))
  intro missing
  by_cases absent : ∃ i : Fin n, projection i ∉ rs
  · obtain ⟨i,absent⟩ := absent
    refine ⟨raise i,fun j => by unfold raise; split <;> simp,?_⟩
    intro r mem
    rcases (mem_requests r).mp (included mem) with rfl | ⟨j,rfl⟩
    · rw [eval_joined,raise_sum _ _ (finRange_distinct n),if_pos (mem_finRange i),
        List.length_finRange]
      rfl
    · have ne : i ≠ j := fun eq => absent (eq.symm ▸ mem)
      rw [eval_projection,raise,if_neg ne]
      rfl
  · have absentSum : joined n ∉ rs := by
      intro hit
      apply missing
      intro r mem
      rcases (mem_requests r).mp mem with rfl | ⟨i,rfl⟩
      · exact hit
      · exact Classical.byContradiction fun h => absent ⟨i,h⟩
    refine ⟨fun _ => 8,fun _ => .inl rfl,?_⟩
    intro r mem
    rcases (mem_requests r).mp (included mem) with rfl | ⟨i,rfl⟩
    · exact False.elim (absentSum mem)
    · rw [eval_projection]
      rfl

def Feasible (rs : List (Request n)) (z : Fin n → Nat) : Prop :=
  ∃ x : Fin n → Input, (∀ i, compile (x i) = z i) ∧ ∀ r ∈ rs, r.holds x

/-- Equal actions at different variable identities need not have the
    same physical width. Two realizations of a single action suffice
    for every proper subfamily, including repetitions and permutations. -/
theorem physical_iff (zero : RightZero z) (len : locate z = 8)
    (rs : List (Request n)) (included : rs ⊆ requests n) :
    Feasible rs (fun _ => z) ↔ ¬ requests n ⊆ rs := by
  constructor
  · rintro ⟨x,_,ok⟩ all
    exact impossible (fun i => span (x i)) fun r mem => (r.holds_iff x).mp (ok r (all mem))
  intro missing
  obtain ⟨w,range,ok⟩ := (widths_iff rs included).mpr missing
  have realize (k : Nat) (lo : 8 ≤ k) : ∃ a : Input, compile a = z ∧ span a = k := by
    apply Universal.Side.realize
    rw [Universal.lift_iff,if_pos zero,len]
    exact lo
  obtain ⟨a,act,size⟩ := realize 8 (by decide)
  obtain ⟨b,act',size'⟩ := realize 9 (by decide)
  let x := fun i => if w i = 8 then a else b
  have widths : (fun i => span (x i)) = w := by
    funext i
    rcases range i with eq | eq <;> simp [x,eq,size,size']
  refine ⟨x,fun i => by unfold x; split <;> assumption,?_⟩
  intro r mem
  rw [Request.holds_iff,widths]
  exact ok r mem

theorem small (zero : RightZero z) (len : locate z = 8)
    (rs : List (Request n)) (included : rs ⊆ requests n) (short : rs.length ≤ n) :
    Feasible rs (fun _ => z) := by
  classical
  apply (physical_iff zero len rs included).mpr
  intro all
  have le := nodup_length_of_subset _ rs (distinct n) (fun _ h => all h)
  rw [length] at le
  omega

/-- For each arity n the n+1 requests jointly fail, whereas every
    sublist of at most n requests admits a shared set of physical inputs. -/
theorem lower (n : Nat) : ∃ z, RightZero z ∧ locate z = 8 ∧
    ¬ Feasible (requests n) (fun _ => z) ∧
    ∀ rs : List (Request n), rs ⊆ requests n → rs.length ≤ n → Feasible rs (fun _ => z) := by
  obtain ⟨z,zero,len⟩ := rightZero_eight
  refine ⟨z,zero,len,?_,small zero len⟩
  exact fun ok => (physical_iff zero len _ (fun _ h => h)).mp ok (fun _ h => h)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.Sharp
