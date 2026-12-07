import Std

namespace CVLab

namespace IntervalMarkCounts

/-- The mathematical count of marked slots in a half-open interval. -/
def count (mark : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | width+1 => count mark start width + (mark (start+width)).toNat

theorem count_split (mark : Nat → Bool) (start l r : Nat) :
    count mark start (l+r) = count mark start l + count mark (start+l) r := by
  induction r with
  | zero => simp [count]
  | succ r ih =>
    change count mark start (l+r+1) = count mark start l + count mark (start+l) (r+1)
    rw [count,count,ih]
    simp only [Nat.add_assoc]

theorem count_le_width (mark : Nat → Bool) (start width : Nat) : count mark start width ≤ width := by
  induction width with
  | zero => exact Nat.le_refl _
  | succ w ih =>
    have bit : (mark (start+w)).toNat ≤ 1 := by cases mark (start+w) <;> decide
    simp only [count]
    omega

theorem count_positive (mark : Nat → Bool) (start width : Nat) :
    0 < count mark start width ↔ ∃ i, start ≤ i ∧ i < start+width ∧ mark i = true := by
  induction width with
  | zero => simp only [count,Nat.lt_irrefl,Nat.add_zero,false_iff]; omega
  | succ w ih =>
    simp only [count]
    by_cases hit : mark (start+w) = true
    · constructor
      · intro _
        exact ⟨start+w,by omega,by omega,hit⟩
      · intro _
        simp [hit]
    · have clearBit : mark (start+w) = false := Bool.eq_false_iff.mpr hit
      simp only [clearBit,Bool.toNat_false,Nat.add_zero,ih]
      constructor
      · rintro ⟨i,lo,hi,seen⟩
        exact ⟨i,lo,by omega,seen⟩
      · rintro ⟨i,lo,hi,seen⟩
        have different : i ≠ start+w := fun same => hit (same ▸ seen)
        exact ⟨i,lo,by omega,seen⟩

/-- If any two marked slots in the span are equal, its count is at most one. -/
theorem count_le_one (mark : Nat → Bool) (start width : Nat)
    (unique : ∀ i j, start ≤ i → i < j → j < start+width → mark i = true → mark j = true → False) :
    count mark start width ≤ 1 := by
  induction width with
  | zero => simp [count]
  | succ w ih =>
    cases last : mark (start+w) with
    | false =>
      simpa only [count,last,Bool.toNat_false,Nat.add_zero] using
        ih (fun i j lo before hi a b => unique i j lo before (by omega) a b)
    | true =>
      have none : count mark start w = 0 := by
        cases on : count mark start w with
        | zero => rfl
        | succ n =>
          have positive : 0 < count mark start w := by omega
          obtain ⟨i,lo,hi,seen⟩ := (count_positive mark start w).mp positive
          exact (unique i (start+w) lo hi (by omega) seen last).elim
      simp only [count,last,Bool.toNat_true,none,Nat.zero_add,Nat.le_refl]

structure Prefix (mark : Nat → Bool) (slots : Nat) where
  entries : Vector Nat (slots+1)
  exactAt : ∀ i : Fin (slots+1), entries.get i = count mark 0 i.val

private def Prefix.push (prior : Prefix mark slots) : Prefix mark (slots+1) :=
  let last := prior.entries.get ⟨slots,by omega⟩
  let next := last + (mark slots).toNat
  ⟨prior.entries.push next,fun i => by
    change (prior.entries.push next)[i.val] = _
    by_cases older : i.val < slots+1
    · rw [Vector.getElem_push_lt older]
      exact prior.exactAt ⟨i.val,older⟩
    · have index : i.val = slots+1 := by have := i.isLt; omega
      simp only [index,Vector.getElem_push_eq,next,last,prior.exactAt,count,Nat.zero_add]⟩

private def fill (prior : Prefix mark filled) : (remaining : Nat) → Prefix mark (filled+remaining)
  | 0 => prior
  | remaining+1 => (by omega : (filled+1)+remaining = filled+(remaining+1)) ▸ fill prior.push remaining
termination_by remaining => remaining

/-- A single prefix scan supports any interval query by two array reads. -/
def build (mark : Nat → Bool) (slots : Nat) : Prefix mark slots :=
  let empty : Prefix mark 0 := ⟨#v[0],fun i => by
    have zero : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    rfl⟩
  (Nat.zero_add slots) ▸ fill empty slots

def Prefix.query (index : Prefix mark slots) (start width : Nat) : Nat :=
  if fits : start+width ≤ slots then
    index.entries.get ⟨start+width,by omega⟩ - index.entries.get ⟨start,by omega⟩
  else 0

theorem Prefix.query_eq (index : Prefix mark slots) {start width : Nat} (fits : start+width ≤ slots) :
    index.query start width = count mark start width := by
  simp only [query,fits,dif_pos,index.exactAt,count_split,Nat.zero_add,Nat.add_sub_cancel_left]

end IntervalMarkCounts
end CVLab
