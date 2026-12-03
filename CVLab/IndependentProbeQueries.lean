import CVLab.HighLifeChainQueries
import CVLab.CellQueryCapacity

namespace CVLab.IndependentProbeQueries

open HighLifeRowBlocks.Clause

/-- A probe may be constant or test one coordinate of a product input. -/
inductive Probe (m : Nat) where
  | constant (value : Bool)
  | coordinate (lane : Fin m) (test : Nat → Bool)

def Probe.eval (input : Fin m → Nat) : Probe m → Bool
  | .constant value => value
  | .coordinate lane test => test (input lane)

def budget (domain : Fin m → List Nat) : Nat :=
  ((List.finRange m).map (fun lane => Chain.budget ((domain lane).length-1))).sum

private def replace (input : Fin m → α) (lane : Fin m) (value : α) : Fin m → α :=
  fun i => if i = lane then value else input i

private theorem coordinate_budget (all kept : List Nat) (nonempty : kept ≠ [])
    (majority : all.length ≤ 2*kept.length) :
    Chain.budget (all.length-1) ≤ Chain.budget (kept.length-1)+1 := by
  have keepPos := List.length_pos_iff.mpr nonempty
  have keepBound := (Chain.budget_exact (kept.length-1) _).mp (Nat.le_refl _)
  apply (Chain.budget_exact (all.length-1) _).mpr
  rw [Nat.pow_succ]
  have allPos : all.length ≤ 1 ∨ all.length-1+1 = all.length := by omega
  omega

private theorem sum_change (items : List (Fin m)) (unique : items.Nodup) (lane : Fin m)
    (before after : Fin m → Nat) (same : ∀ i, i ≠ lane → before i = after i)
    (loss : before lane ≤ after lane+1) :
    (items.map before).sum ≤ (items.map after).sum+1 := by
  induction items with
  | nil => simp
  | cons i rest ih =>
    have ⟨outside,distinct⟩ := List.nodup_cons.mp unique
    by_cases equal : i = lane
    · subst i
      have tail : rest.map before = rest.map after := List.map_congr_left
        (fun j used => same j (fun eq => outside (eq ▸ used)))
      simpa [tail,Nat.add_assoc,Nat.add_comm 1] using Nat.add_le_add_right loss (rest.map after).sum
    · have tail := ih distinct
      simp only [List.map_cons,List.sum_cons,same i equal]
      omega

private theorem terminal_budget (domain : Fin m → List Nat) (nonempty : ∀ i, domain i ≠ [])
    (unique : ∀ i, (domain i).Nodup) (result : Fin m → Nat)
    (solves : ∀ input, (∀ i, input i ∈ domain i) → result = input) : budget domain = 0 := by
  have single (i : Fin m) : (domain i).length ≤ 1 := by
    apply nodup_length_of_subset (domain i) [result i] (unique i)
    intro x member
    let sample := fun j => (domain j).head (nonempty j)
    have fit (j : Fin m) : replace sample i x j ∈ domain j := by
      by_cases eq : j = i
      · simpa [replace,eq] using member
      · simp [replace,eq,sample]
    have atLane := congrFun (solves _ fit) i
    simp [replace] at atLane
    simp [atLane]
  have zero (i : Fin m) : Chain.budget ((domain i).length-1) = 0 := by
    rw [show (domain i).length-1 = 0 by have := single i; omega]
    rfl
  unfold budget
  simp [zero,List.map_const']

/-- Even interleaving queries cannot save depth on a product when each probe reads one coordinate. -/
theorem worst_input (plan : CellQueryPlan.Plan (Fin m → Nat) Q) (query : Q → Probe m)
    (domain : Fin m → List Nat) (nonempty : ∀ i, domain i ≠ []) (distinct : ∀ i, (domain i).Nodup)
    (solves : ∀ input, (∀ i, input i ∈ domain i) →
      CellQueryPlan.run (fun q => (query q).eval input) plan = input) :
    ∃ input, (∀ i, input i ∈ domain i) ∧
      budget domain ≤ (CellQueryPlan.runCounted (fun q => (query q).eval input) plan).2 := by
  induction plan generalizing domain with
  | done result =>
    exact ⟨fun i => (domain i).head (nonempty i),fun _ => List.head_mem _,
      Nat.le_of_eq (terminal_budget domain nonempty distinct result solves)⟩
  | ask address next ih =>
    cases q : query address with
    | constant sign =>
      obtain ⟨input,fits,visited⟩ := ih sign domain nonempty distinct (fun input fits => by
        simpa [CellQueryPlan.run,q,Probe.eval] using solves input fits)
      exact ⟨input,fits,by simpa [CellQueryPlan.runCounted,q,Probe.eval] using Nat.le_trans visited (Nat.le_succ _)⟩
    | coordinate lane test =>
      let parts := fun sign => (domain lane).filter (fun x => test x == sign)
      let sign := decide ((parts false).length ≤ (parts true).length)
      have split : (parts sign).length+(parts (!sign)).length = (domain lane).length :=
        CellQueryPlan.filter_partition _ _ _
      have dominates : (parts (!sign)).length ≤ (parts sign).length := by
        by_cases choose : (parts false).length ≤ (parts true).length
        · simp [sign,choose]
        · simpa [sign,choose] using Nat.le_of_lt (Nat.lt_of_not_ge choose)
      have keep : parts sign ≠ [] := by
        have positive := List.length_pos_iff.mpr (nonempty lane)
        intro empty
        have emptyLen := congrArg List.length empty
        change (parts sign).length = 0 at emptyLen
        omega
      let updated := replace domain lane (parts sign)
      have newOK (i : Fin m) : updated i ≠ [] := by
        by_cases eq : i = lane
        · simpa [updated,replace,eq] using keep
        · simpa [updated,replace,eq] using nonempty i
      have newDistinct (i : Fin m) : (updated i).Nodup := by
        by_cases eq : i = lane
        · simpa [updated,replace,eq,parts] using (distinct lane).filter (fun x => test x == sign)
        · simpa [updated,replace,eq] using distinct i
      have follows (input : Fin m → Nat) (inPart : ∀ i, input i ∈ updated i) :
          (∀ i, input i ∈ domain i) ∧ test (input lane) = sign := by
        have within (i : Fin m) : input i ∈ domain i := by
          have listed := inPart i
          by_cases eq : i = lane <;> simp [updated,replace,eq,parts] at listed ⊢
          · exact listed.1
          · exact listed
        have onLane : test (input lane) = sign := by
          have selected := inPart lane
          simp [updated,replace,parts] at selected
          exact selected.2
        exact ⟨within,onLane⟩
      have lose : budget domain ≤ budget updated+1 := by
        apply sum_change _ (finRange_distinct m) lane
        · intro i ne
          simp [updated,replace,ne]
        · simpa [updated,replace] using coordinate_budget (domain lane) (parts sign) keep (by omega)
      obtain ⟨input,fits,visited⟩ := ih sign updated newOK newDistinct (fun input inPart => by
        have ⟨within,onLane⟩ := follows input inPart
        simpa [CellQueryPlan.run,q,Probe.eval,onLane] using solves input within)
      have ⟨within,onLane⟩ := follows input fits
      exact ⟨input,within,by simpa [CellQueryPlan.runCounted,q,Probe.eval,onLane] using
        (Nat.le_trans lose (Nat.add_le_add_right visited 1))⟩

theorem depth_lower_bound (plan : CellQueryPlan.Plan (Fin m → Nat) Q) (query : Q → Probe m)
    (domain : Fin m → List Nat) (nonempty : ∀ i, domain i ≠ []) (distinct : ∀ i, (domain i).Nodup)
    (solves : ∀ input, (∀ i, input i ∈ domain i) →
      CellQueryPlan.run (fun q => (query q).eval input) plan = input) : budget domain ≤ plan.depth := by
  obtain ⟨input,_,visits⟩ := worst_input plan query domain nonempty distinct solves
  exact Nat.le_trans visits (CellQueryPlan.counted_le_depth _ _)

end CVLab.IndependentProbeQueries
