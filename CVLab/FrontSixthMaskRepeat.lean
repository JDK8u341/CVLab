import CVLab.FrontSixthMaskDirect

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

open ContiguousSeam.CountTransfer (Pair)

theorem copies_mul (m : List Bool) (i j : Nat) :
    copies (copies m i) j = copies m (j*i) := by
  induction j with
  | zero => simp [copies]
  | succ j ih => rw [copies,ih,Nat.succ_mul,Nat.add_comm,copies_add]

namespace Engine

open Priority.Code (preperiod period jump jump_iff)

variable {a : Engine} {l r : Pair} {n : Nat}

/-- Flattening two repeat nodes changes lengths of paths but preserves
    feasible endpoints and all valid point reads. -/
theorem flatten (a : Engine) (i j : Nat) (l r : Pair) :
    ((a.direct i).direct j).data.accept l r = (a.direct (j*i)).data.accept l r ∧
    (((a.direct i).direct j).data.accept l r = true →
      ∀ k, k < j*i*a.data.len+2 →
        ((a.direct i).direct j).bits l r k = (a.direct (j*i)).bits l r k) := by
  obtain ⟨u,x⟩ := a.certified
  have h : a.Models u := x
  have left := (h.direct i).direct j
  rw [copies_mul] at left
  have right := h.direct (j*i)
  refine ⟨(left.hit l r).trans (right.hit l r).symm,fun ok k hk =>
    left.same right ok k ?_⟩
  rwa [direct_length,direct_length,← Nat.mul_assoc]

private theorem at_copy (a : Engine) (l r : Pair) (n k t : Nat)
    (inside : k < n) (offset : t < a.data.len) :
    (a.direct n).data.query l r (t+k*a.data.len) =
      let u := jump a.data.code k
      let v := jump a.data.code (n-(k+1))
      let c := Priority.Code.pick u (Priority.Code.compose a.data.code v) l r
      let d := Priority.Code.pick a.data.code v c r
      let x := a.data.query c d t
      (x.1,x.2+2) := by
  have pos : 0 < a.data.len := by omega
  have idx : (t+k*a.data.len)/a.data.len = k := by
    rw [Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt offset,Nat.zero_add]
  have hit := (Nat.div_lt_iff_lt_mul pos).mp (idx.symm ▸ inside :
    (t+k*a.data.len)/a.data.len < n)
  simp only [direct,directReader,if_pos hit,idx,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt offset]

/-- A whole interior copy, including the route followed inside it,
    repeats once both outside powers are in their periodic regimes.
    The bounds count complete copies on each side, not generations. -/
theorem periodic_read (s : (a.direct n).Answer l r) (k t : Nat)
    (offset : t < a.data.len) (left : preperiod a.data.code ≤ k)
    (right : k + period a.data.code + 1 + preperiod a.data.code ≤ n) :
    s.point (t+k*a.data.len) =
      s.point (t+(k+period a.data.code)*a.data.len) := by
  have front : jump a.data.code k = jump a.data.code (k+period a.data.code) := by
    rw [jump_iff,Nat.add_mod_right]
    omega
  have back : jump a.data.code (n-(k+1)) =
      jump a.data.code (n-(k+period a.data.code+1)) := by
    rw [jump_iff]
    right
    refine ⟨by omega,by omega,?_⟩
    rw [show n-(k+1) = n-(k+period a.data.code+1)+period a.data.code by omega,
      Nat.add_mod_right]
  rw [s.eq,at_copy a l r n k t (by omega) offset,
    at_copy a l r n (k+period a.data.code) t (by omega) offset,front,back]

theorem periodic_input (s : (a.direct n).Answer l r) (k t z : Nat)
    (offset : t < a.data.len) (left : preperiod a.data.code ≤ k)
    (right : k + period a.data.code + 1 + preperiod a.data.code ≤ n) :
    s.input z (t+k*a.data.len) =
      s.input z (t+(k+period a.data.code)*a.data.len) := by
  simp only [Answer.input,replay,periodic_read s k t offset left right]

end Engine
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain
