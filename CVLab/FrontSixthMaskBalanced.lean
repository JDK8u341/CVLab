import CVLab.FrontSixthMaskEngine

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine

variable {a b : Engine} {xs ys : List Engine} {u v m : List Bool} {k h : Nat}

/-- Only the proposition mentions the possibly enormous expanded mask. -/
inductive ModelsList : List Engine → List Bool → Prop where
  | nil : ModelsList [] []
  | cons {a : Engine} {xs : List Engine} {u v : List Bool} (h : a.Models u)
      (t : ModelsList xs v) : ModelsList (a::xs) (u++v)

def ceilLog2 (n : Nat) := if n ≤ 1 then 0 else (n-1).log2+1

theorem ceilLog2_le {n h : Nat} : ceilLog2 n ≤ h ↔ n ≤ 2^h := by
  unfold ceilLog2
  split
  · have : 0 < 2^h := Nat.pow_pos (by decide)
    omega
  · have step := Nat.log2_lt (n := n-1) (k := h) (by omega)
    omega

/-- One pass joins consecutive pairs and carries a trailing singleton. -/
private def pairs : List Engine → List Engine
  | [] => []
  | [a] => [a]
  | a::b::xs => a.append b :: pairs xs

/-- The compiled pass uses a reversed accumulator. Across the entire
    reduction a list of N positive length requires exactly N-1 joins. -/
private def collect : List Engine → List Engine → List Engine
  | [],acc => acc.reverse
  | [a],acc => (a::acc).reverse
  | a::b::xs,acc => collect xs (a.append b :: acc)

private theorem collect_eq (xs acc : List Engine) :
    collect xs acc = acc.reverse ++ pairs xs := by
  induction xs using pairs.induct generalizing acc with
  | case1 | case2 => simp [collect,pairs]
  | case3 a b xs ih => simp [collect,ih,pairs]

private def pairsTR (xs : List Engine) := collect xs []

@[csimp] private theorem pairs_compilation : pairs = pairsTR := by
  funext xs
  simp [pairsTR,collect_eq]

private theorem pairs_length (xs : List Engine) : (pairs xs).length = (xs.length+1)/2 := by
  induction xs using pairs.induct with
  | case1 | case2 => simp [pairs]
  | case3 a b xs ih => simp only [pairs,List.length_cons,ih]; omega

/-- Group by number of blocks. No mask length is used as a split index. -/
def balanced : List Engine → Engine
  | [] => run false 0
  | [a] => a
  | a::b::xs => balanced (pairs (a::b::xs))
termination_by xs => xs.length
decreasing_by rw [pairs_length]; simp only [List.length_cons]; omega

private theorem pairs_models (ok : ModelsList xs m) : ModelsList (pairs xs) m := by
  induction xs using pairs.induct generalizing m with
  | case1 | case2 => rw [pairs]; exact ok
  | case3 a b xs ih =>
    rw [pairs]
    cases ok with
    | cons first tail =>
      cases tail with
      | cons second rest =>
        rw [← List.append_assoc]
        exact .cons (first.append second) (ih rest)

theorem balanced_models (ok : ModelsList xs m) : (balanced xs).Models m := by
  induction xs using balanced.induct generalizing m with
  | case1 =>
    cases ok
    rw [balanced]
    exact run_models false 0
  | case2 a =>
    cases ok with
    | cons one tail =>
      cases tail
      rw [balanced,List.append_nil]
      exact one
  | case3 a b xs ih => rw [balanced]; exact ih (pairs_models ok)

private theorem pairs_depth (bound : ∀ a ∈ xs, a.data.depth ≤ k) :
    ∀ a ∈ pairs xs, a.data.depth ≤ k+1 := by
  induction xs using pairs.induct with
  | case1 | case2 =>
    rw [pairs]
    exact fun a mem => Nat.le_succ_of_le (bound a mem)
  | case3 a b xs ih =>
    rw [pairs]
    intro d hit
    rcases List.mem_cons.mp hit with rfl | later
    · exact Nat.succ_le_succ (Nat.max_le.mpr ⟨bound a List.mem_cons_self,
        bound b (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    · exact ih (fun a h => bound a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) d later

theorem balanced_depth_pow (bound : ∀ a ∈ xs, a.data.depth ≤ k) (size : xs.length ≤ 2^h) :
    (balanced xs).data.depth ≤ k+h := by
  induction xs using balanced.induct generalizing k h with
  | case1 => rw [balanced]; exact Nat.zero_le _
  | case2 a => rw [balanced]; exact Nat.le_trans (bound a List.mem_cons_self) (Nat.le_add_right _ _)
  | case3 a b xs ih =>
    rw [balanced]
    cases h with
    | zero => simp at size
    | succ h =>
      have slots : (pairs (a::b::xs)).length ≤ 2^h := by
        rw [pairs_length]
        rw [Nat.pow_succ] at size
        omega
      have le := ih (pairs_depth bound) slots
      omega

theorem balanced_depth (bound : ∀ a ∈ xs, a.data.depth ≤ k) :
    (balanced xs).data.depth ≤ k + ceilLog2 xs.length :=
  balanced_depth_pow bound (ceilLog2_le.mp (Nat.le_refl _))

theorem ModelsList.append (x : ModelsList xs u) (y : ModelsList ys v) :
    ModelsList (xs ++ ys) (u ++ v) := by
  induction x with
  | nil => exact y
  | cons head _ ih => rw [List.cons_append,List.append_assoc]; exact .cons head ih

theorem ModelsList.of_map {α : Type} {pack : α → Engine} {spec : α → List Bool}
    {items : List α} (ok : ∀ a ∈ items, (pack a).Models (spec a)) :
    ModelsList (items.map pack) (items.map spec).flatten := by
  induction items with
  | nil => exact .nil
  | cons a items ih =>
    exact .cons (ok a List.mem_cons_self) (ih (fun x h => ok x (List.mem_cons_of_mem _ h)))

theorem balanced_map {α : Type} {pack : α → Engine} {spec : α → List Bool}
    {items : List α} (ok : ∀ a ∈ items, (pack a).Models (spec a)) :
    (balanced (items.map pack)).Models (items.map spec).flatten :=
  balanced_models (.of_map ok)

/-- An explicit list of per-block specifications, kept out of runtime data. -/
theorem balanced_flatten {ms : List (List Bool)} (length : xs.length = ms.length)
    (ok : ∀ p ∈ xs.zip ms, p.1.Models p.2) : (balanced xs).Models ms.flatten := by
  apply balanced_models
  induction xs generalizing ms with
  | nil =>
    cases ms with
    | nil => exact .nil
    | cons => contradiction
  | cons a xs ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      exact .cons (ok (a,m) List.mem_cons_self)
        (ih (Nat.succ.inj length) (fun p h => ok p (List.mem_cons_of_mem _ h)))

def maxChildDepth (xs : List Engine) :=
  xs.foldr (fun a d => max a.data.depth d) 0

theorem balanced_max_depth (xs : List Engine) :
    (balanced xs).data.depth ≤ maxChildDepth xs + ceilLog2 xs.length := by
  apply balanced_depth
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro b h
    rcases List.mem_cons.mp h with rfl | later
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih _ later) (Nat.le_max_right ..)

/-- Each reader can cover at most 2^depth leaves. Combining a pair
    preserves this bound, including unequal input depths. -/
private def weight (xs : List Engine) :=
  (xs.map (fun a => 2^a.data.depth : Engine → Nat)).sum

private theorem weight_pairs (xs : List Engine) : weight xs ≤ weight (pairs xs) := by
  induction xs using pairs.induct with
  | case1 | case2 => simp [pairs]
  | case3 a b xs ih =>
    have left := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_max_left a.data.depth b.data.depth)
    have right := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_max_right a.data.depth b.data.depth)
    rw [pairs]
    change 2^a.data.depth + (2^b.data.depth + weight xs) ≤
      2^(max a.data.depth b.data.depth + 1) + weight (pairs xs)
    rw [Nat.pow_succ]
    omega

theorem balanced_depth_lower (xs : List Engine) :
    ceilLog2 xs.length ≤ (balanced xs).data.depth := by
  rw [ceilLog2_le]
  have leaves : xs.length ≤ weight xs := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a xs ih =>
      change xs.length+1 ≤ 2^a.data.depth + weight xs
      have : 0 < 2^a.data.depth := Nat.pow_pos (by decide)
      omega
  apply Nat.le_trans leaves
  clear leaves
  induction xs using balanced.induct with
  | case1 => exact Nat.zero_le _
  | case2 a => simp [balanced,weight]
  | case3 a b xs ih => rw [balanced]; exact Nat.le_trans (weight_pairs _) ih

theorem balanced_depth_flat (flat : ∀ a ∈ xs, a.data.depth = 0) :
    (balanced xs).data.depth = ceilLog2 xs.length := by
  apply Nat.le_antisymm _ (balanced_depth_lower _)
  simpa only [Nat.zero_add] using balanced_depth (fun a h => Nat.le_of_eq (flat a h))

theorem foldr_models (ok : ModelsList xs m) :
    (xs.foldr append (run false 0)).Models m := by
  induction ok with
  | nil => exact run_models false 0
  | cons h _ ih => exact h.append ih

private theorem common (xs : List Engine) :
    ∃ mask, (balanced xs).Models mask ∧ (xs.foldr append (run false 0)).Models mask := by
  have all : ∃ mask, ModelsList xs mask := by
    induction xs with
    | nil => exact ⟨[],.nil⟩
    | cons a xs ih =>
      obtain ⟨u,p,proof⟩ := a.certified
      obtain ⟨v,t⟩ := ih
      exact ⟨u++v,.cons ⟨p,proof⟩ t⟩
  obtain ⟨mask,proof⟩ := all
  exact ⟨mask,balanced_models proof,foldr_models proof⟩

theorem balanced_len (xs : List Engine) :
    (balanced xs).data.len = (xs.foldr append (run false 0)).data.len := by
  obtain ⟨_,x,y⟩ := common xs
  exact x.len.trans y.len.symm

theorem balanced_code (xs : List Engine) :
    (balanced xs).data.code = (xs.foldr append (run false 0)).data.code := by
  obtain ⟨_,x,y⟩ := common xs
  exact x.code.trans y.code.symm

open ContiguousSeam.CountTransfer (Pair)

theorem balanced_accept (xs : List Engine) (l r : Pair) :
    (balanced xs).data.accept l r = (xs.foldr append (run false 0)).data.accept l r := by
  rw [Reader.accept,Reader.accept,balanced_code]

/-- The lexicographic witness is the same for all accepted endpoints
    and valid positions. Different tree shapes can change visit counts. -/
theorem balanced_bits (xs : List Engine) {l r : Pair}
    (ok : (balanced xs).data.accept l r = true) (i : Nat) (inside : i < (balanced xs).data.len+2) :
    (balanced xs).bits l r i = (xs.foldr append (run false 0)).bits l r i := by
  obtain ⟨_,x,y⟩ := common xs
  exact x.same y ok i inside

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine
