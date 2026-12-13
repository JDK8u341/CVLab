import CVLab.FrontSixthMaskSparse
import CVLab.FrontSixthMaskWindow
import CVLab.FrontSixthExactOneHole

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

open ContiguousSeam.CountTransfer (Pair edgeBits)
open Diagram.Bucket.Sliding.OneHole (Index)

variable {n t l r : Nat} {p q : Pair} {x y : Nat → Bool}

theorem valid_sparse (n : Nat) (holes : List Nat) (x : Nat → Bool) :
    Valid (Engine.maskOf n holes) x ↔
    ∀ j < n, j ∉ holes → (x j).toNat + (x (j+1)).toNat + (x (j+2)).toNat = 1 := by
  rw [valid_iff]
  constructor
  · intro ok j small miss
    exact ok j (by simpa [Engine.maskOf_length]) (by simp [Engine.maskOf,miss])
  · intro ok j h on
    rw [Engine.maskOf_length] at h
    exact ok j h (by simpa [Engine.maskOf] using on)

private theorem third {a b c d e f : Bool} (one : a.toNat + b.toNat + c.toNat = 1)
    (other : d.toNat + e.toNat + f.toNat = 1) (same : a = d) (next : b = e) : c = f := by
  subst d e
  apply Bool.eq_iff_iff.mpr
  rw [← Bool.toNat_eq_one,← Bool.toNat_eq_one]
  omega

private theorem first {a b c d e f : Bool} (one : a.toNat + b.toNat + c.toNat = 1)
    (other : d.toNat + e.toNat + f.toNat = 1) (same : b = e) (next : c = f) : a = d := by
  subst e f
  apply Bool.eq_iff_iff.mpr
  rw [← Bool.toNat_eq_one,← Bool.toNat_eq_one]
  omega

/-- A single missing test leaves no internal ambiguity once the two
    outer pairs have been fixed. Propagate inwards from both ends.
    This includes a missing first or last test and even an empty chain. -/
theorem determined (a : Fits (Engine.maskOf n [t]) p q x)
    (b : Fits (Engine.maskOf n [t]) p q y) (i : Nat) (hi : i < n+2) : x i = y i := by
  have start := a.1.trans b.1.symm
  have stop := a.2.1.trans b.2.1.symm
  rw [Engine.maskOf_length] at stop
  have left := (valid_sparse ..).mp a.2.2
  have right := (valid_sparse ..).mp b.2.2
  by_cases early : i < t+2
  · induction i using Nat.strongRecOn with
    | ind i ih =>
      match i with
      | 0 => exact congrArg Prod.fst start
      | 1 => exact congrArg Prod.snd start
      | j+2 =>
        have miss : j ∉ [t] := by simp; omega
        exact third (left j (by omega) miss) (right j (by omega) miss)
          (ih j (by omega) (by omega) (by omega)) (ih (j+1) (by omega) (by omega) (by omega))
  · generalize d : n+1-i = k
    induction k using Nat.strongRecOn generalizing i with
    | ind k ih =>
      by_cases last : i = n+1
      · subst i; exact congrArg Prod.snd stop
      by_cases penultimate : i = n
      · subst i; exact congrArg Prod.fst stop
      have miss : i ∉ [t] := by simp; omega
      exact first (left i (by omega) miss) (right i (by omega) miss)
        (ih (n+1-(i+1)) (by omega) (i+1) (by omega) (by omega) rfl)
        (ih (n+1-(i+2)) (by omega) (i+2) (by omega) (by omega) rfl)

theorem recover (a : Fits (Engine.maskOf n [t]) p q x)
    (s : (Engine.sparse n [t]).Answer p q) (i : Nat) (hi : i < n+2) :
    (s.point i).1 = x i := by
  rw [s.eq]
  exact determined ((Engine.sparse_models n [t]).sound s.accepted) a i hi

open Diagram.Bucket.Sliding in
theorem oneHole_iff (l r : Nat) (x : Nat → Bool) :
    Valid (Engine.maskOf (l+1+r) [l]) x ↔ Satisfies (OneHole.clauses l r) (slot x) := by
  rw [valid_sparse,OneHole.rows_iff]
  constructor
  · exact fun ok t diff => ok t.val t.isLt (by simpa)
  · exact fun ok j h miss => ok ⟨j,h⟩ (by simpa using miss)

open Diagram.Bucket.Sliding in
theorem label_read (hl : 0 < l) (hr : 0 < r)
    (s : (Engine.sparse (l+1+r) [l]).Answer p q) :
    ∃ c : Fin 5, ∀ z (i : Index l r), s.input z i.val = OneHole.read l r z c i := by
  let x := fun i => (s.point i).1
  have valid : Valid (Engine.maskOf (l+1+r) [l]) x := by
    unfold x
    rw [s.eq]
    exact ((Engine.sparse_models _ _).sound s.accepted).2.2
  obtain ⟨c,eq⟩ := (OneHole.classify hl hr _).mp ((oneHole_iff ..).mp valid)
  refine ⟨c,fun z i => ?_⟩
  rw [OneHole.read,eq]
  rfl

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain
