import CVLab.FrontSixthMaskProbeUpper

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine.Probe

open ContiguousSeam.CountTransfer (Pair)
open Priority.Code (lookup)

/-- Pairs of distinct left summaries and their positive weights. -/
private abbrev Demand := Fin 94 × Fin 94 × Nat

private def demands : List Demand :=
  [(18,50,2),(18,64,2),(18,77,2),
   (37,71,2),(37,82,2),(37,90,2),
   (28,61,2),(28,74,2),(28,85,2),
   (18,48,2),(18,62,2),(18,75,2),(0,13,2),
   (26,58,1),(40,71,1),(53,82,1)]

private theorem different : ∀ w ∈ demands, w.1 ≠ w.2.1 := by
  simp [demands]

private def weight (w : Demand) := w.2.2

private def credit (f : Fin 94 → Option Pair) (w : Demand) :=
  if f w.1 = f w.2.1 then 0 else weight w

private def score (f : Fin 94 → Option Pair) :=
  (demands.map (credit f)).sum

/-- For a fixed entrance, any suffix and final pair induce a subset
    of the four intermediate pairs. Even allowing all sixteen subsets,
    each test distinguishes at most two units of demand. -/
private def filterOf (a b c d : Bool) : Pair → Bool
  | (false,false) => a
  | (true,false) => b
  | (false,true) => c
  | (true,true) => d

set_option maxHeartbeats 0 in
private theorem one_test (x y a b c d : Bool) :
    score (fun i => (lookup i (x,y)).find? (filterOf a b c d)) ≤ 2 := by
  revert x y a b c d
  decide +kernel

private theorem score_le (t : Test) : score (fun i => read i t) ≤ 2 := by
  let f := fun p => Priority.Code.hit (Priority.Code.rank t.suffix) p t.exit
  have e : f = filterOf (f (false,false)) (f (true,false)) (f (false,true)) (f (true,true)) := by
    funext p
    rcases p with ⟨x,y⟩
    cases x <;> cases y <;> rfl
  change score (fun i => (lookup i t.entrance).find? f) ≤ 2
  rw [e]
  exact one_test t.entrance.1 t.entrance.2 _ _ _ _

private def collected (ts : List Test) (w : Demand) :=
  (ts.map fun t => credit (fun i => read i t) w).sum

private theorem unpaid (ts : List Test) (w : Demand)
    (small : collected ts w < weight w) : ∀ t ∈ ts, read w.1 t = read w.2.1 t := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have split : collected (t::ts) w =
        credit (fun i => read i t) w + collected ts w := rfl
    rw [split] at small
    intro u mem
    rcases List.mem_cons.mp mem with rfl|h
    · simp only [credit] at small
      split at small
      · assumption
      · omega
    · exact ih (by omega) u h

private theorem total_le (ts : List Test)
    (sep : ∀ i j : Fin 94, (∀ t ∈ ts, read i t = read j t) → i = j)
    (ws : List Demand) (neq : ∀ w ∈ ws, w.1 ≠ w.2.1) :
    (ws.map weight).sum ≤ (ws.map (collected ts)).sum := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    have enough : weight w ≤ collected ts w := by
      apply Nat.le_of_not_gt
      intro small
      exact neq w List.mem_cons_self (sep _ _ (unpaid ts w small))
    exact Nat.add_le_add enough (ih (fun v h => neq v (List.mem_cons_of_mem _ h)))

private theorem collect_cons (t : Test) (ts : List Test) (ws : List Demand) :
    (ws.map (collected (t::ts))).sum =
      (ws.map (credit (fun i => read i t))).sum + (ws.map (collected ts)).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    have split : collected (t::ts) w =
        credit (fun i => read i t) w + collected ts w := rfl
    rw [split]
    omega

private theorem budget (ts : List Test) :
    (demands.map (collected ts)).sum ≤ 2*ts.length := by
  induction ts with
  | nil => decide +kernel
  | cons t ts ih =>
    rw [collect_cons,List.length_cons,Nat.mul_succ,Nat.add_comm (2*ts.length)]
    exact Nat.add_le_add (score_le t) ih

/-- Nonadaptive separation for every left code, with no bound on the
    length of the suffix in any query. -/
theorem lower (ts : List Test)
    (sep : ∀ i j : Fin 94, (∀ t ∈ ts, read i t = read j t) → i = j) :
    15 ≤ ts.length := by
  have h : 29 ≤ 2*ts.length := Nat.le_trans (total_le ts sep demands different) (budget ts)
  omega

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine.Probe
