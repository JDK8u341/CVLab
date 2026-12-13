import CVLab.FrontSixthMaskCycle
import CVLab.FrontSixthMaskRedirect

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine

open ContiguousSeam.CountTransfer (Pair)
open Priority.Code (pick compose jump jump_rank)

variable {a : Engine} {m : List Bool} {l r : Pair}

/-- A single block lookup between two virtual cuts. The prefix and the
    suffix are consulted only through their ordered boundary codes.
    The last two bits come from the checked exit, including when the
    length or exponent vanishes. -/
def directReader (a : Reader) (n : Nat) : Reader :=
  ⟨n*a.len,jump a.code n,a.depth+2,fun l r i =>
    if i < n*a.len then
      let k := i/a.len
      let u := jump a.code k
      let v := jump a.code (n-(k+1))
      let c := pick u (compose a.code v) l r
      let d := pick a.code v c r
      let t := a.query c d (i%a.len)
      (t.1,t.2+2)
    else (if i = n*a.len then r.1 else r.2,0)⟩

theorem direct_budget (a : Engine) (n : Nat) : (directReader a.data n).Bounded := by
  intro l r i
  simp only [directReader]
  split
  · exact Nat.add_le_add_right (a.visits ..) _
  · exact Nat.zero_le _

private theorem power_code (a : Engine) (n : Nat) :
    (a.power n).data.code = jump a.data.code n := by
  obtain ⟨u,x⟩ := a.certified
  have h : a.Models u := x
  rw [(h.power n).code,h.code,jump_rank]

private theorem direct_inside (a : Engine) (n : Nat) (l r : Pair)
    (ok : (a.power n).data.accept l r = true) (i : Nat) (hi : i < n*a.data.len) :
    ((directReader a.data n).query l r i).1 = (a.power n).bits l r i := by
  have pos : 0 < a.data.len := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.mul_zero] at hi
    omega
  let k := i/a.data.len
  let s := n-(k+1)
  have hk : k < n := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have sum : k+(s+1) = n := by dsimp only [s]; omega
  obtain ⟨u,h⟩ := a.certified
  have base : a.Models u := h
  have cut := (base.power k).append (base.append (base.power s))
  rw [← copies,← copies_add,sum] at cut
  rw [(base.power n).same cut ok i (by rw [power_length]; omega)]
  have lo : ¬ i < (a.power k).data.len := by
    rw [power_length]
    exact Nat.not_lt.mpr (Nat.div_mul_le_self ..)
  have rem : i - (a.power k).data.len = i%a.data.len := by
    rw [power_length,Nat.mod_eq_sub_div_mul]
  simp only [directReader,if_pos hi,bits,append,Reader.append,if_neg lo,rem,
    if_pos (Nat.mod_lt i pos),power_code]
  rfl

theorem direct_same (a : Engine) (n : Nat) (l r : Pair)
    (ok : (a.power n).data.accept l r = true)
    (i : Nat) (hi : i < (a.power n).data.len+2) :
    ((directReader a.data n).query l r i).1 = (a.power n).bits l r i := by
  by_cases lt : i < n*a.data.len
  · exact direct_inside a n l r ok i lt
  obtain ⟨u,h⟩ := a.certified
  have base : a.Models u := h
  have ending := ((base.power n).sound ok).2.1
  rw [copies_length,← base.len] at ending
  rw [power_length] at hi
  simp only [directReader,if_neg lt]
  split
  · rename_i he
    subst i
    exact (congrArg Prod.fst ending).symm
  · rw [show i = n*a.data.len+1 by omega]
    exact (congrArg Prod.snd ending).symm

private theorem implements_direct (h : a.Models m) (n : Nat) :
    ∃ p : Piece (copies m n), (directReader a.data n).Implements p :=
  (h.power n).redirect _ (a.power_length n).symm (power_code a n).symm
    (direct_budget a n) (direct_same a n)

/-- A repeat node stores one reference to the block, without building
    intermediate powers. The old exponentiation tree is proof-only. -/
def direct (a : Engine) (n : Nat) : Engine :=
  ⟨directReader a.data n,by
    obtain ⟨u,h⟩ := a.certified
    exact ⟨_,implements_direct (a := a) (m := u) h n⟩,direct_budget a n⟩

theorem Models.direct (h : a.Models m) (n : Nat) : (a.direct n).Models (copies m n) :=
  implements_direct h n

theorem direct_length (a : Engine) (n : Nat) : (a.direct n).data.len = n*a.data.len := rfl

theorem direct_visits (a : Engine) (n : Nat) (l r : Pair) (i : Nat) :
    ((a.direct n).data.query l r i).2 ≤ a.data.depth + 2 :=
  (a.direct n).visits ..

theorem direct_accept (a : Engine) (n : Nat) (l r : Pair) :
    (a.direct n).data.accept l r = (a.power n).data.accept l r := by
  simp only [Reader.accept,power_code,direct,directReader]

theorem direct_eq (a : Engine) (n : Nat) (l r : Pair)
    (ok : (a.direct n).data.accept l r = true)
    (i : Nat) (hi : i < n*a.data.len+2) :
    (a.direct n).bits l r i = (a.power n).bits l r i :=
  direct_same a n l r ((a.direct_accept n l r).symm.trans ok) i (by rwa [power_length])

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine
