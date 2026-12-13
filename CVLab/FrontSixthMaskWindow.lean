import CVLab.FrontSixthMaskPower

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine.Answer

open ContiguousSeam.CountTransfer (Pair edgeBits)
open Universal (RightZero locate)
open FrontStream (span)
open Diagram.Bucket.Sliding (row)

variable {m : List Bool} {a b : Engine} {l r : Pair} {z : Nat}

theorem boundary (s : a.Answer l r) (zero : RightZero z) (len : locate z = 8) :
    span (s.input z 0) = 8 + l.1.toNat ∧ span (s.input z 1) = 8 + l.2.toNat ∧
    span (s.input z a.data.len) = 8 + r.1.toNat ∧
    span (s.input z (a.data.len+1)) = 8 + r.2.toNat := by
  obtain ⟨m,h⟩ := a.certified
  have x : a.Models m := h
  obtain ⟨front,back,_⟩ := x.sound s.accepted
  cases l; cases r
  simp only [edgeBits,bits,Prod.mk.injEq] at front back
  simp only [input,s.eq,replay_width zero len,x.len,front.1,front.2,back.1,back.2,and_self]

def window (s : a.Answer l r) (base size : Nat) : List (Bool × Nat) :=
  (List.range size).map fun i => s.point (base+i)

theorem window_at (s : a.Answer l r) (base size i : Nat) (hi : i < size) :
    (s.window base size)[i]? = some (s.point (base+i)) := by
  rw [window,List.getElem?_map,List.getElem?_eq_getElem (by simpa),List.getElem_range]
  rfl

private theorem sum_le (xs : List Nat) (d : Nat) (h : ∀ x ∈ xs, x ≤ d) :
    xs.sum ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ y => h _ (List.mem_cons_of_mem _ y))) (h _ List.mem_cons_self)

theorem window_cost (s : a.Answer l r) (base size : Nat) :
    ((s.window base size).map Prod.snd).sum ≤ size * a.data.depth := by
  have h := sum_le ((s.window base size).map Prod.snd) a.data.depth (by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    rw [s.eq]
    exact a.visits ..)
  simpa [window] using h

theorem window_bits (s : a.Answer l r) (t : b.Answer l r) (x : a.Models m) (y : b.Models m)
    (base size : Nat) (inside : base+size ≤ a.data.len+2) :
    (s.window base size).map Prod.fst = (t.window base size).map Prod.fst := by
  simp only [window,List.map_map,Function.comp_def,s.eq,t.eq]
  apply List.map_congr_left
  intro i hi
  exact x.same y s.accepted _ (Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (List.mem_range.mp hi) _) inside)

/-- Interpret only the requested triple. An omitted row can have a
    different span, so the placement guarantee explicitly requires it. -/
def triple (s : a.Answer l r) (z j : Nat) : Input :=
  (s.input z j ++ s.input z (j+1)) ++ s.input z (j+2)

private theorem expand_row (x : Nat → Input) (j : Fin n) :
    ((x j.val ++ x (j.val+1)) ++ x (j.val+2)) =
      (row j).request.expand (fun i => x i.val) := rfl

theorem triple_eq (s : a.Answer l r) (j : Fin m.length) :
    s.triple z j.val =
      (row j).request.expand (fun i => s.input z i.val) := expand_row (s.input z) j

theorem placement (s : a.Answer l r) (x : a.Models m) (zero : RightZero z)
    (len : locate z = 8) (j : Fin m.length) (kept : m[j.val] = true) :
    Universal.lift? z 25 = some (Dense.Layout.compile (s.triple z j.val)) := by
  rw [triple_eq s j]
  exact ExactOne.placement zero (s.joint x zero len) (row_mem j kept)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine.Answer
