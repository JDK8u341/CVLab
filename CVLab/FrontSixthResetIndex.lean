import CVLab.FrontSixthResetSchema

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset

/-- The number of eight-cell shifts before reaching the first active
    length, together with its normalized representative. -/
def index (h : Fin 7) (m : Nat) : Option (Nat × Nat) :=
  if live h m then some ((m-start h m)/8, norm h (start h m)) else none

private theorem start_mod {m n : Nat} (h : Fin 7) (eq : m%8 = n%8) :
    start h m = start h n := by
  simp only [start,eq]

private theorem active_start {h : Fin 7} {m : Nat} (active : live h m) :
    start h m % 8 = m%8 ∧ allowed h (norm h (start h m)) ∧
      norm h (start h m) ≤ start h m ∧ 109 ≤ norm h (start h m) ∧
      norm h (start h m) ≤ 122 := by
  have table : ∀ h : Fin 7, ∀ x : Fin 8, (h.val ≠ 6 ∨ x.val = 7) →
      start h x.val % 8 = x.val ∧ allowed h (norm h (start h x.val)) ∧
        norm h (start h x.val) ≤ start h x.val ∧ 109 ≤ norm h (start h x.val) ∧
        norm h (start h x.val) ≤ 122 := by decide +kernel
  rw [start_mod h (Nat.mod_mod m 8).symm]
  exact table h ⟨m%8,by omega⟩ active.2

theorem index_none {h : Fin 7} {m : Nat} :
    index h m = none ↔ ¬ live h m := by
  unfold index
  split <;> simp [*]

theorem index_at {h : Fin 7} {m i a : Nat} (hit : index h m = some (i,a)) :
    allowed h a ∧ m = 8*i + start h m ∧ a = norm h (start h m) ∧
      a ≤ start h m ∧ 109 ≤ a ∧ a ≤ 122 := by
  unfold index at hit
  split at hit
  · rename_i active
    obtain ⟨residue,ok,rest⟩ := active_start active
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    have := active.1
    exact ⟨ok,by omega,rfl,rest⟩
  · contradiction

private theorem allowed_start {h : Fin 7} {a : Nat} (ha : allowed h a) :
    start h a = a ∧ norm h a = a ∧ (h.val ≠ 6 ∨ a%8 = 7) := by
  have table : ∀ h : Fin 7, ∀ a ∈ bases h,
      start h a = a ∧ norm h a = a ∧ (h.val ≠ 6 ∨ a%8 = 7) := by decide +kernel
  exact table h a ha

theorem index_rep {h : Fin 7} {a : Nat} (ha : allowed h a) (i : Nat) :
    index h (8*i+a) = some (i,a) := by
  obtain ⟨first,normal,valid⟩ := allowed_start ha
  have eq : (8*i+a)%8 = a%8 := by omega
  have head : start h (8*i+a) = a := (start_mod h eq).trans first
  have active : live h (8*i+a) := by
    unfold live
    rw [head,eq]
    exact ⟨by omega,valid⟩
  rw [index,if_pos active,head,normal,show (8*i+a-a)/8 = i by omega]

/-- Subtraction translates the shift count until the entire signal
    vanishes. A shift past length zero is also covered. -/
theorem index_shift (h : Fin 7) (m i : Nat) :
    index h (m-8*i) = (index h m).bind (fun p => if i ≤ p.1 then some (p.1-i,p.2) else none) := by
  by_cases enough : 8*i ≤ m
  · have eq : (m-8*i)%8 = m%8 := by omega
    have head := start_mod h eq
    have survives : live h (m-8*i) ↔ live h m ∧ i ≤ (m-start h m)/8 := by
      unfold live
      rw [head,eq]
      omega
    simp only [index,survives,head]
    by_cases active : live h m
    · rw [if_pos active]
      simp only [active,true_and,Option.bind]
      split
      · congr 2
        omega
      · rfl
    · simp [active]
  · have zero : ¬ live h 0 := by revert h; decide +kernel
    rw [show m-8*i = 0 by omega,index_none.mpr zero]
    unfold index
    split
    · simp only [Option.bind,if_neg (by omega : ¬ i ≤ (m-start h m)/8)]
    · rfl

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset
