import CVLab.IndependentChainConditionalBudget

namespace CVLab.IndependentChainConditionalBudget

variable {m : Nat}

theorem total_succ (f : Fin (m+1) → Nat) : total f = f 0 + total (fun i => f i.succ) := by
  simp [total,List.finRange_succ,List.map_map,Function.comp_def]

theorem total_empty (f : Fin 0 → Nat) : total f = 0 := rfl

/-- A first-batch allocation and its exact worst remaining number of queries. -/
structure Allocation (widths : Fin m → Nat) where
  counts : Fin m → Nat
  cost : Nat
  cost_eq : cost = total fun i => laneBudget (widths i) (counts i)

private def Allocation.prepend (widths : Fin (m+1) → Nat) (x : Nat)
    (suffix : Allocation (fun i => widths i.succ)) : Allocation widths :=
  ⟨Fin.cases x suffix.counts,laneBudget (widths 0) x + suffix.cost,by
    rw [suffix.cost_eq,total_succ]
    rfl⟩

private theorem Allocation.prepend_total (widths : Fin (m+1) → Nat) (x : Nat)
    (suffix : Allocation (fun i => widths i.succ)) :
    total (suffix.prepend widths x).counts = x + total suffix.counts := by
  rw [total_succ]
  rfl

private def chooseCheaper {widths : Fin m → Nat} (a b : Allocation widths) : Allocation widths :=
  if a.cost ≤ b.cost then a else b

private theorem chooseCheaper_spec {widths : Fin m → Nat} (a b : Allocation widths) :
    let chosen := chooseCheaper a b
    (chosen = a ∨ chosen = b) ∧ chosen.cost ≤ a.cost ∧ chosen.cost ≤ b.cost := by
  unfold chooseCheaper
  split
  · rename_i within
    exact ⟨.inl rfl,Nat.le_refl _,within⟩
  · rename_i more
    exact ⟨.inr rfl,Nat.le_of_lt (Nat.lt_of_not_ge more),Nat.le_refl _⟩

private theorem foldCheaper_spec {widths : Fin m → Nat} (seed : Allocation widths) (choices : List (Allocation widths)) :
    let found := choices.foldl chooseCheaper seed
    (found = seed ∨ found ∈ choices) ∧ found.cost ≤ seed.cost ∧
      ∀ c ∈ choices, found.cost ≤ c.cost := by
  induction choices generalizing seed with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨pick,seedBound,headBound⟩ := chooseCheaper_spec seed head
    obtain ⟨kept,limit,smaller⟩ := ih (chooseCheaper seed head)
    refine ⟨?_,Nat.le_trans limit seedBound,?_⟩
    · rcases kept with equal | rest
      · rcases pick with same | same
        · exact .inl (equal.trans same)
        · exact .inr (List.mem_cons.mpr (.inl (equal.trans same)))
      · exact .inr (List.mem_cons_of_mem _ rest)
    · intro c listed
      rcases List.mem_cons.mp listed with rfl | rest
      · exact Nat.le_trans limit headBound
      · exact smaller c rest

private def candidate {P : Nat} (widths : Fin (m+1) → Nat)
    (suffix : Vector (Allocation (fun i => widths i.succ)) (P+1)) (available : Fin (P+1))
    (x : Fin (available.val+1)) : Allocation widths :=
  (suffix.get ⟨available.val-x.val,by have := available.isLt; omega⟩).prepend widths x.val

private def chooseRow {P : Nat} (widths : Fin (m+1) → Nat)
    (suffix : Vector (Allocation (fun i => widths i.succ)) (P+1)) (available : Fin (P+1)) : Allocation widths :=
  let option := candidate widths suffix available
  ((List.finRange (available.val+1)).map option).foldl chooseCheaper (option 0)

private def table (m : Nat) (widths : Fin m → Nat) (P : Nat) : Vector (Allocation widths) (P+1) :=
  match m with
  | 0 => Vector.ofFn fun _ => ⟨Fin.elim0,0,rfl⟩
  | n+1 =>
    let suffix := table n (fun i => widths i.succ) P
    Vector.ofFn (chooseRow widths suffix)

private theorem table_zero (widths : Fin 0 → Nat) (P : Nat) (b : Fin (P+1)) :
    (table 0 widths P).get b = ⟨Fin.elim0,0,rfl⟩ := Vector.getElem_ofFn b.isLt

private theorem table_succ (widths : Fin (m+1) → Nat) (P : Nat) (b : Fin (P+1)) :
    (table (m+1) widths P).get b = chooseRow widths (table m (fun i => widths i.succ) P) b :=
  Vector.getElem_ofFn b.isLt

private theorem table_exact (m : Nat) (widths : Fin m → Nat) (P : Nat) (b : Fin (P+1)) :
    let chosen := (table m widths P).get b
    total chosen.counts ≤ b.val ∧
      ∀ alternative : Fin m → Nat, total alternative ≤ b.val →
        chosen.cost ≤ total (fun i => laneBudget (widths i) (alternative i)) := by
  induction m generalizing b with
  | zero =>
    rw [table_zero]
    exact ⟨Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    rw [table_succ]
    let suffix := table n (fun i => widths i.succ) P
    let option := candidate widths suffix b
    let choices := (List.finRange (b.val+1)).map option
    obtain ⟨picked,_,minimal⟩ := foldCheaper_spec (option 0) choices
    have fits (x : Fin (b.val+1)) : total (option x).counts ≤ b.val := by
      let left : Fin (P+1) := ⟨b.val-x.val,by have := b.isLt; omega⟩
      change total ((suffix.get left).prepend widths x.val).counts ≤ b.val
      rw [Allocation.prepend_total]
      have rest : total (suffix.get left).counts ≤ b.val-x.val := (ih (fun i => widths i.succ) left).1
      have within := x.isLt
      omega
    constructor
    · change total (choices.foldl chooseCheaper (option 0)).counts ≤ b.val
      rcases picked with equal | listed
      · rw [equal]
        exact fits 0
      · obtain ⟨x,_,equal⟩ := List.mem_map.mp listed
        rw [← equal]
        exact fits x
    · intro alternative canUse
      rw [total_succ] at canUse ⊢
      let x : Fin (b.val+1) := ⟨alternative 0,by omega⟩
      let left : Fin (P+1) := ⟨b.val-x.val,by have := b.isLt; omega⟩
      have restFits : total (fun i => alternative i.succ) ≤ left.val := by
        change total (fun i => alternative i.succ) ≤ b.val - alternative 0
        omega
      have rest := (ih (fun i => widths i.succ) left).2 _ restFits
      exact Nat.le_trans (minimal (option x) (List.mem_map_of_mem (mem_finRange x))) (Nat.add_le_add_left rest _)

private theorem full_cost (widths : Fin m → Nat) : 0 = total (fun i => laneBudget (widths i) (widths i)) := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [total_succ, ← ih (fun i => widths i.succ)]
    simp [laneBudget,Nat.div_eq_of_lt (Nat.lt_succ_self _)]

/-- Minimize worst second-batch reads. An allowance covering all markers needs no table. -/
def allocate (widths : Fin m → Nat) (first : Nat) : Allocation widths :=
  if total widths ≤ first then ⟨widths,0,full_cost widths⟩
  else (table m widths first).get ⟨first,Nat.lt_succ_self _⟩

theorem allocate_exact (widths : Fin m → Nat) (first : Nat) :
    total (allocate widths first).counts ≤ first ∧
      ∀ second, HasBudget widths first second ↔ (allocate widths first).cost ≤ second := by
  have spec : total (allocate widths first).counts ≤ first ∧
      ∀ alternative, total alternative ≤ first → (allocate widths first).cost ≤
        total (fun i => laneBudget (widths i) (alternative i)) := by
    unfold allocate
    split
    · rename_i within
      exact ⟨within,fun _ _ => Nat.zero_le _⟩
    · exact table_exact m widths first ⟨first,Nat.lt_succ_self _⟩
  refine ⟨spec.1,fun second => ?_⟩
  rw [budget_exact]
  exact ⟨fun ⟨alternative,fits,cap⟩ => Nat.le_trans (spec.2 alternative fits) cap,
    fun enough => ⟨(allocate widths first).counts, spec.1, (allocate widths first).cost_eq ▸ enough⟩⟩

end CVLab.IndependentChainConditionalBudget
