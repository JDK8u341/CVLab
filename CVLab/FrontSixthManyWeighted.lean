import CVLab.FrontSixthManyMeasure

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many

open SharedProgram
open FrontFifth.History.OrdinalActionProgram (Kind)
open Graph (Value)
open NaturalGraph (runWidth)
open Multiplicity (mapEnv)
open FrontStream (span)

variable {n : Nat} {Γ : List Kind}

private abbrev Op := ActionProgram.Op false 60

/-- Add k copies of a to b, inspecting k from the low bit upwards.
    Each doubling references the same predecessor twice. The final bit
    needs only the addition, and zero needs no instructions. -/
private def accumulate {Γ : List Kind} (k : Nat) (a b : Ref Γ .action) : Program Op Γ .action :=
  if k = 0 then .ret b
  else if k = 1 then .node .concat (.cons b (.cons a .nil)) (.ret .here)
  else if k%2 = 0 then
    .node .concat (.cons a (.cons a .nil)) (accumulate (k/2) .here (.there b))
  else
    .node .concat (.cons b (.cons a .nil))
      (.node .concat (.cons (.there a) (.cons (.there a) .nil))
        (accumulate (k/2) .here (.there .here)))
termination_by k
decreasing_by all_goals omega

private theorem accumulate_width (k : Nat) (a b : Ref Γ .action) (env : Env (Value Nat) Γ) :
    runWidth (accumulate k a b) env = k * env.lookup a + env.lookup b := by
  induction k using Nat.strongRecOn generalizing Γ with
  | ind k ih =>
    rw [accumulate]
    split
    · rename_i zero
      rw [zero,Nat.zero_mul,Nat.zero_add]
      rfl
    split
    · rename_i one
      change env.lookup b + env.lookup a = _
      rw [one,Nat.one_mul,Nat.add_comm]
    split
    · change runWidth (accumulate (k/2) .here (.there b))
        (.cons (env.lookup a + env.lookup a) env) = _
      rw [ih _ (by omega)]
      change k/2 * (env.lookup a + env.lookup a) + env.lookup b = _
      rw [← Nat.two_mul,← Nat.mul_assoc,show k/2*2 = k by omega]
    · change runWidth (accumulate (k/2) .here (.there .here))
        (.cons (env.lookup a + env.lookup a)
          (.cons (s := .action) (env.lookup b + env.lookup a) env)) = _
      rw [ih _ (by omega)]
      change k/2 * (env.lookup a + env.lookup a) + (env.lookup b + env.lookup a) = _
      have odd := congrArg (fun z => z * env.lookup a) (show k/2*2+1 = k by omega)
      dsimp only at odd
      rw [Nat.add_mul,Nat.one_mul] at odd
      rw [← Nat.two_mul,← Nat.mul_assoc]
      rw [← odd,Nat.add_assoc,Nat.add_comm (env.lookup a) (env.lookup b)]

private def scope : Nat → List Kind
  | 0 => []
  | k+1 => .action :: scope k

private def variables : (ids : List (Fin n)) → Env (Value (Slot n)) (scope ids.length)
  | [] => .nil
  | i::ids => .cons (.var i) (variables ids)

private def chain (w : Fin n → Nat) :
    (ids : List (Fin n)) → Program Op (scope ids.length) .action
  | [] => .node (.block false 0) .nil (.ret .here)
  | i::ids =>
    let tail : Program Op (.action :: scope ids.length) .action :=
      (chain w ids).rename (fun ref => .there ref)
    tail.bind (accumulate (w i) (.there .here) .here)

/-- Each input identity occurs in the scope once. A zero coefficient
    leaves its input unobserved, including when every coefficient is zero.
    The concatenation starts with the last variable and works backwards. -/
def weighted (w : Fin n → Nat) (target : Nat) : Request n :=
  let ids := List.finRange n
  ⟨scope ids.length,false,60,chain w ids,variables ids,target⟩

private theorem chain_width (w : Fin n → Nat) (ids : List (Fin n)) (x : Fin n → Nat) :
    runWidth (chain w ids) (mapEnv (Slot.width x) (variables ids)) =
      (ids.map (fun i => w i * x i)).sum := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    let env := mapEnv (Slot.width x) (variables ids)
    let ren : Renaming (scope ids.length) (.action :: scope ids.length) := fun ref => .there ref
    let tail := (chain w ids).rename ren
    let ext := Env.cons (Value := Value Nat) (s := .action) (x i) env
    have agree : runWidth tail ext = runWidth (chain w ids) env := by
      unfold runWidth
      exact Program.eval_rename _ ren _ _ _ (fun _ => rfl)
    change runWidth (tail.bind (accumulate (w i) (.there .here) .here)) ext = _
    unfold runWidth
    rw [Program.eval_bind]
    change runWidth (accumulate (w i) (.there .here) .here)
      (.cons (runWidth tail ext) ext) = _
    rw [accumulate_width]
    change w i * x i + runWidth tail ext = _
    rw [agree]
    exact congrArg (w i*x i + ·) ih

theorem weighted_eval (w : Fin n → Nat) (target : Nat) (x : Fin n → Nat) :
    (weighted w target).plan.eval x =
      ((List.finRange n).map (fun i => w i * x i)).sum := by
  rw [Request.plan,← width_eq]
  exact chain_width w _ x

theorem weighted_iff (w : Fin n → Nat) (target : Nat) (x : Fin n → Input) :
    (weighted w target).holds x ↔
      ((List.finRange n).map (fun i => w i * span (x i))).sum = target := by
  rw [Request.holds_iff,weighted_eval]
  rfl

private theorem dot_unit (f : Fin n → Nat) (i : Fin n) :
    ((List.finRange n).map (fun j => f j * (if i = j then 1 else 0))).sum = f i := by
  have eq := Plan.eval_unit i f
  simp only [Plan.eval,Plan.unit,Nat.zero_add] at eq
  exact (congrArg List.sum (List.map_congr_left (fun j _ => Nat.mul_comm (f j) _))).trans eq

/-- Re-measuring a weighted program recovers the original coefficients,
    independently of the numerical target. -/
theorem weighted_plan (w : Fin n → Nat) (target : Nat) :
    (weighted w target).plan = ⟨0,w⟩ := by
  have zero := weighted_eval w target (fun _ => 0)
  simp only [Plan.eval,Nat.mul_zero] at zero
  have constant := Nat.add_right_cancel (zero.trans (Nat.zero_add _).symm)
  have coeff : (weighted w target).plan.coeff = w := by
    funext i
    have probe := weighted_eval w target (fun j => if i = j then 1 else 0)
    rw [Plan.eval,constant,Nat.zero_add,dot_unit,dot_unit] at probe
    exact probe
  change (⟨(weighted w target).plan.constant,(weighted w target).plan.coeff⟩ : Plan n) = _
  rw [constant,coeff]

theorem weighted_scope (w : Fin n → Nat) (target : Nat) :
    (weighted w target).Γ.length = n := by
  have len (k : Nat) : (scope k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (·+1) ih
  exact (len _).trans List.length_finRange

/-- For k > 0 there are floor(log₂ k) doublings and at most one
    addition per binary digit. -/
def weightCost (k : Nat) := if k = 0 then 0 else 2*k.log2+1

private theorem cost_step (k : Nat) (big : 2 ≤ k) :
    weightCost k = weightCost (k/2)+2 := by
  unfold weightCost
  rw [if_neg (by omega),if_neg (by omega),Nat.log2,if_pos big]
  omega

private theorem accumulate_cost (k : Nat) (a b : Ref Γ .action) :
    (accumulate k a b).nodes ≤ weightCost k ∧
      (accumulate k a b).edges = 2*(accumulate k a b).nodes := by
  induction k using Nat.strongRecOn generalizing Γ with
  | ind k ih =>
    rw [accumulate]
    split
    · rename_i zero
      subst k
      exact ⟨Nat.le_refl 0,rfl⟩
    split
    · rename_i one
      subst k
      refine ⟨?_,rfl⟩
      change 1 ≤ weightCost 1
      rw [weightCost,if_neg (by decide : ¬ 1 = 0)]
      omega
    rw [cost_step k (by omega)]
    split
    · let tail := accumulate (k/2) .here (.there b)
      have h := ih (k/2) (by omega) .here (.there b)
      change tail.nodes ≤ weightCost (k/2) ∧ tail.edges = 2*tail.nodes at h
      change tail.nodes+1 ≤ weightCost (k/2)+2 ∧ 2+tail.edges = 2*(tail.nodes+1)
      omega
    · let tail := accumulate (Γ := .action :: .action :: Γ) (k/2) .here (.there .here)
      have h := ih (k/2) (by omega) (Γ := .action :: .action :: Γ) .here (.there .here)
      change tail.nodes ≤ weightCost (k/2) ∧ tail.edges = 2*tail.nodes at h
      change tail.nodes+1+1 ≤ weightCost (k/2)+2 ∧ 2+(2+tail.edges) = 2*(tail.nodes+1+1)
      omega

private theorem edge_cost (g : Program Op Γ s) :
    g.edges = g.instructionCost (fun {args _} _ => args.length) := by
  induction g with
  | ret => rfl
  | @node ks _ _ _ op args body ih =>
    have len : args.length = ks.length := by
      clear ih body op
      induction args with
      | nil => rfl
      | cons _ _ prev => exact congrArg (·+1) prev
    rw [Program.edges,Program.instructionCost,ih,len,Nat.add_comm]

private theorem chain_cost (w : Fin n → Nat) (ids : List (Fin n)) :
    (chain w ids).nodes ≤ 1+(ids.map (fun i => weightCost (w i))).sum ∧
      (chain w ids).edges + 2 = 2*(chain w ids).nodes := by
  induction ids with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons i ids ih =>
    let f := accumulate (Γ := .action :: .action :: scope ids.length) (w i) (.there .here) .here
    have h : f.nodes ≤ weightCost (w i) ∧ f.edges = 2*f.nodes := accumulate_cost _ _ _
    rw [chain,Program.bind_nodes,Program.rename_nodes,edge_cost,Program.bind_instructionCost,
      Program.rename_instructionCost,← edge_cost,← edge_cost,List.map_cons,List.sum_cons]
    change (chain w ids).nodes + f.nodes ≤ 1 + (weightCost (w i) + _) ∧
      (chain w ids).edges + f.edges + 2 = 2*((chain w ids).nodes+f.nodes)
    omega

theorem weighted_nodes (w : Fin n → Nat) (target : Nat) :
    (weighted w target).graph.nodes ≤ 1 + ((List.finRange n).map (fun i => weightCost (w i))).sum :=
  (chain_cost w _).1

theorem weighted_edges (w : Fin n → Nat) (target : Nat) :
    (weighted w target).graph.edges + 2 = 2 * (weighted w target).graph.nodes :=
  (chain_cost w _).2

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many
