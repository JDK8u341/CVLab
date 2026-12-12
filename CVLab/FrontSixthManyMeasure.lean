import CVLab.FrontSixthRelativeMultiplicity

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many

open SharedProgram
open FrontFifth.History.OrdinalActionProgram (Kind)
open Graph (Value)
open Multiplicity (mapEnv lookup_map)
open NaturalGraph (runWidth runRelative)
open FrontStream (span)

variable {n : Nat} {Γ : List Kind}

structure Plan (n : Nat) where
  constant : Nat
  coeff : Fin n → Nat

def Plan.eval (p : Plan n) (x : Fin n → Nat) :=
  p.constant + ((List.finRange n).map (fun i => p.coeff i * x i)).sum

def Plan.fixed (k : Nat) : Plan n := ⟨k,fun _ => 0⟩

def Plan.unit (i : Fin n) : Plan n := ⟨0,fun j => if i = j then 1 else 0⟩

/-- Materialize the entries once at each concatenation. Storing only a
    closure over the two predecessor functions would replay shared paths
    whenever a coefficient was queried. -/
@[noinline] private def Plan.cached (k : Nat) (entries : Vector Nat n) : Plan n :=
  ⟨k,fun i => entries[i.val]⟩

def Plan.add (p q : Plan n) : Plan n :=
  cached (p.constant+q.constant) (Vector.ofFn (fun i => p.coeff i + q.coeff i))

theorem Plan.coeff_add (p q : Plan n) (i : Fin n) :
    (p.add q).coeff i = p.coeff i + q.coeff i := by
  simp only [add,cached,Vector.getElem_ofFn]

theorem Plan.constant_add (p q : Plan n) :
    (p.add q).constant = p.constant + q.constant := rfl

/-- Each typed action reference is assigned either a concrete input
    or a variable identity. Distinct references may share an identity. -/
inductive Slot (n : Nat) where
  | fixed (input : Input)
  | var (i : Fin n)

def Slot.input (x : Fin n → Input) : Slot n → Input
  | .fixed a => a
  | .var i => x i

def Slot.plan : Slot n → Plan n
  | .fixed a => .fixed (span a)
  | .var i => .unit i

def measure (graph : Program (ActionProgram.Op high t) Γ .action)
    (slots : Env (Value (Slot n)) Γ) : Plan n :=
  graph.eval (Value := Value (Plan n)) (s := .action)
    (Graph.project (fun _ k => Plan.fixed k) Plan.add) (mapEnv Slot.plan slots)

structure Request (n : Nat) where
  Γ : List Kind
  high : Bool
  t : Nat
  graph : Program (ActionProgram.Op high t) Γ .action
  slots : Env (Value (Slot n)) Γ
  target : Nat

def Request.plan (r : Request n) := measure r.graph r.slots

def Request.expand (r : Request n) (x : Fin n → Input) : Input :=
  Graph.expand r.graph (mapEnv (Slot.input x) r.slots)

def Request.holds (r : Request n) (x : Fin n → Input) : Prop :=
  span (r.expand x) = r.target

private theorem sum_unit (ids : List (Fin n)) (distinct : ids.Nodup) (i : Fin n)
    (x : Fin n → Nat) :
    (ids.map (fun j => (if i = j then 1 else 0) * x j)).sum =
      if i ∈ ids then x i else 0 := by
  induction ids with
  | nil => simp
  | cons j rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    by_cases eq : i = j
    · subst j
      simp [ih tail,fresh]
    · simp [eq,ih tail]

theorem Plan.eval_unit (i : Fin n) (x : Fin n → Nat) : (Plan.unit i).eval x = x i := by
  simp only [eval,unit,sum_unit _ (finRange_distinct n),mem_finRange,if_true,Nat.zero_add]

theorem Plan.eval_fixed (k : Nat) (x : Fin n → Nat) : (Plan.fixed k).eval x = k := by
  simp only [eval,fixed,Nat.zero_mul]
  induction List.finRange n <;> simp_all

private theorem sum_add (ids : List (Fin n)) (f g : Fin n → Nat) :
    (ids.map (fun i => f i + g i)).sum = (ids.map f).sum + (ids.map g).sum := by
  induction ids with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem Plan.eval_add (p q : Plan n) (x : Fin n → Nat) :
    (p.add q).eval x = p.eval x + q.eval x := by
  simp only [eval,constant_add,coeff_add,Nat.add_mul]
  rw [sum_add _ (fun i => p.coeff i*x i) (fun i => q.coeff i*x i)]
  omega

def Slot.width (x : Fin n → Nat) : Slot n → Nat
  | .fixed a => span a
  | .var i => x i

theorem Slot.eval_plan (s : Slot n) (x : Fin n → Nat) : s.plan.eval x = s.width x := by
  cases s with
  | fixed a => exact Plan.eval_fixed _ _
  | var i => exact Plan.eval_unit _ _

theorem width_eq (graph : Program (ActionProgram.Op high t) Γ .action)
    (slots : Env (Value (Slot n)) Γ) (x : Fin n → Nat) :
    runWidth graph (mapEnv (Slot.width x) slots) = (measure graph slots).eval x := by
  refine Graph.simulate (fun k p => k = p.eval x) (fun _ k => k) Nat.add
    (fun _ k => Plan.fixed k) Plan.add ?_ ?_ graph (mapEnv (Slot.width x) slots)
      (mapEnv Slot.plan slots) ?_
  · intro _ k
    exact (Plan.eval_fixed k x).symm
  · intro u v p q left right
    change u+v = (p.add q).eval x
    rw [left,right,Plan.eval_add]
  · intro k r
    cases k with
    | action =>
      change (mapEnv (Slot.width x) slots).lookup r = ((mapEnv Slot.plan slots).lookup r).eval x
      rw [lookup_map,lookup_map,Slot.eval_plan]
    | history | response => trivial

theorem span_eq (graph : Program (ActionProgram.Op high t) Γ .action)
    (slots : Env (Value (Slot n)) Γ) (x : Fin n → Input) :
    span (Graph.expand graph (mapEnv (Slot.input x) slots)) =
      (measure graph slots).eval (fun i => span (x i)) := by
  rw [← width_eq]
  apply Eq.symm
  apply NaturalGraph.runWidth_exact
  intro r
  rw [lookup_map,lookup_map]
  cases slots.lookup r <;> rfl

theorem Request.span_eq (r : Request n) (x : Fin n → Input) :
    span (r.expand x) = r.plan.eval (fun i => span (x i)) :=
  Many.span_eq r.graph r.slots x

theorem Request.holds_iff (r : Request n) (x : Fin n → Input) :
    r.holds x ↔ r.plan.eval (fun i => span (x i)) = r.target := by
  rw [holds,r.span_eq]

/-- The action projection uses the very same slot identities as the
    width projection. Fixed slots retain their complete relative actions. -/
def Slot.code (z : Fin n → Nat) : Slot n → Nat
  | .fixed a => Universal.compile a
  | .var i => z i

def Request.relative (r : Request n) (z : Fin n → Nat) : Nat :=
  runRelative r.graph (mapEnv (Slot.code z) r.slots)

variable {x y : Fin n → Input} {z : Fin n → Nat}

theorem Request.relative_eq (r : Request n) (ok : ∀ i, Universal.compile (x i) = z i) :
    r.relative z = Universal.compile (r.expand x) := by
  apply NaturalGraph.runRelative_exact
  intro ref
  rw [lookup_map,lookup_map]
  cases r.slots.lookup ref with
  | fixed _ => rfl
  | var i => exact (ok i).symm

/-- The requested cut and the relative projection already determine
    the exact layout of every expansion satisfying this request. -/
theorem Request.lift_output (r : Request n) (ok : ∀ i, Universal.compile (x i) = z i)
    (hit : r.holds x) :
    Universal.lift? (r.relative z) r.target = some (Dense.Layout.compile (r.expand x)) := by
  rw [Universal.lift_some,Universal.forget_compile,Universal.distance,Dense.Layout.compile_span]
  exact ⟨(r.relative_eq ok).symm,hit⟩

theorem Request.compatible (r : Request n) (left : ∀ i, Universal.compile (x i) = z i)
    (right : ∀ i, Universal.compile (y i) = z i) (hit : r.holds x) (also : r.holds y) :
    Dense.Layout.compile (r.expand x) = Dense.Layout.compile (r.expand y) :=
  Option.some.inj ((r.lift_output left hit).symm.trans (r.lift_output right also))

/-- Total multiplicity counts every expanded occurrence, including those
    assigned the same identity by different references. -/
def Plan.uses (p : Plan n) := ((List.finRange n).map p.coeff).sum

theorem Plan.eval_one (p : Plan n) : p.eval (fun _ => 1) = p.constant+p.uses := by
  simp only [eval,uses,Nat.mul_one]

theorem Plan.uses_add (p q : Plan n) : (p.add q).uses = p.uses+q.uses := by
  have h := p.eval_add q (fun _ => 1)
  simp only [eval_one,constant_add] at h
  omega

theorem Plan.uses_fixed (k : Nat) : (Plan.fixed k : Plan n).uses = 0 := by
  have h := Plan.eval_fixed k (fun _ : Fin n => 1)
  rw [Plan.eval_one] at h
  exact Nat.add_left_cancel (show k+(Plan.fixed k : Plan n).uses = k+0 from h)

private def within (n limit : Nat) : (k : Kind) → Value (Plan n) k → Prop
  | .action,p => p.uses ≤ limit
  | .history,_ | .response,_ => True

private theorem bound (graph : Program (ActionProgram.Op high t) Γ k)
    (env : Env (Value (Plan n)) Γ) (limit : Nat)
    (ok : ∀ ref : Ref Γ .action, (env.lookup ref).uses ≤ limit) :
    within n (2^graph.nodes*limit) k
      (graph.eval (Value := Value (Plan n))
        (Graph.project (fun _ w => Plan.fixed w) Plan.add) env) := by
  induction graph generalizing limit with
  | @ret _ s ref =>
    cases s with
    | action =>
      change (env.lookup ref).uses ≤ 2^0*limit
      simpa using ok ref
    | history | response => trivial
  | node op args body ih =>
    have size : (Program.node op args body).nodes = body.nodes+1 := rfl
    rw [size,Nat.pow_succ,Nat.mul_assoc,Program.eval]
    apply ih
    intro ref
    cases ref with
    | there old => exact Nat.le_trans (ok old) (by omega)
    | here =>
      cases op with
      | block bit len =>
        cases args
        change (Plan.fixed len : Plan n).uses ≤ 2*limit
        rw [Plan.uses_fixed]
        exact Nat.zero_le _
      | concat =>
        obtain _ | ⟨a,_ | ⟨b,tail⟩⟩ := args
        cases tail
        change ((env.lookup a).add (env.lookup b)).uses ≤ 2*limit
        rw [Plan.uses_add,Nat.two_mul]
        exact Nat.add_le_add (ok a) (ok b)

theorem uses_le (graph : Program (ActionProgram.Op high t) Γ .action)
    (slots : Env (Value (Slot n)) Γ) : (measure graph slots).uses ≤ 2^graph.nodes := by
  rw [← Nat.mul_one (2^graph.nodes)]
  apply bound graph (mapEnv Slot.plan slots)
  intro ref
  rw [lookup_map]
  cases slots.lookup ref with
  | fixed a =>
    change (Plan.fixed (span a) : Plan n).uses ≤ 1
    rw [Plan.uses_fixed]
    decide
  | var i =>
    have eq := Plan.eval_unit i (fun _ => 1)
    rw [Plan.eval_one] at eq
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq eq)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many
