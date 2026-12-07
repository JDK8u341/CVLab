import Init.Data.BitVec.Lemmas

namespace CVLab.PeriodicColumns

private def joinBlocks (low high : BitVec (2^n*w)) : BitVec (2^(n+1)*w) :=
  (high ++ low).cast (by rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc,Nat.two_mul])

private theorem joinBlocks_read (low high : BitVec (2^n*w)) (i : Nat) :
    (joinBlocks low high).getLsbD i =
      if i < 2^n*w then low.getLsbD i else high.getLsbD (i-2^n*w) := by
  simp only [joinBlocks,BitVec.getLsbD_cast,BitVec.getLsbD_append]

/-- One Boolean per block, so each lookup is shared by every lane in its block. -/
def tabulateBlocks (f : Nat → Bool) (start w : Nat) : (n : Nat) → BitVec (2^n*w)
  | 0 => if f start then ~~~0 else 0
  | n+1 => joinBlocks (tabulateBlocks f start w n) (tabulateBlocks f (start+2^n) w n)

theorem tabulateBlocks_read (f : Nat → Bool) (start w n i : Nat) (positive : 0 < w)
    (fits : i < 2^n*w) :
    (tabulateBlocks f start w n).getLsbD i = f (start+i/w) := by
  induction n generalizing start i with
  | zero =>
    have small : i < w := by simpa only [Nat.pow_zero,Nat.one_mul] using fits
    have zero : (0 : BitVec (2^0*w)).getLsbD i = false := BitVec.getLsbD_zero
    rw [Nat.div_eq_of_lt small,Nat.add_zero,tabulateBlocks]
    cases f start <;>
      simp only [Bool.false_eq_true,if_false,if_true,BitVec.getLsbD_not,zero,
        decide_eq_true fits,Bool.true_and,Bool.not_false]
  | succ n ih =>
    rw [tabulateBlocks,joinBlocks_read]
    split
    · exact ih start i ‹i < 2^n*w›
    · rename_i large
      have upper : i-2^n*w < 2^n*w := by
        rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc,Nat.two_mul] at fits
        omega
      have form : i-2^n*w + 2^n*w = i := Nat.sub_add_cancel (by omega)
      have div := Nat.add_mul_div_right (i-2^n*w) (2^n) positive
      rw [form] at div
      rw [ih _ _ upper,div]
      congr 1
      ac_rfl

def repeatLanes (word : BitVec w) : (n : Nat) → BitVec (2^n*w)
  | 0 => word.cast (Nat.one_mul w).symm
  | n+1 =>
    let prior := repeatLanes word n
    joinBlocks prior prior

theorem repeatLanes_read (word : BitVec w) (n i : Nat) (fits : i < 2^n*w) :
    (repeatLanes word n).getLsbD i = word.getLsbD (i%w) := by
  induction n generalizing i with
  | zero =>
    have small : i < w := by simpa only [Nat.pow_zero,Nat.one_mul] using fits
    simp only [repeatLanes,BitVec.getLsbD_cast,Nat.mod_eq_of_lt small]
  | succ n ih =>
    rw [repeatLanes,joinBlocks_read]
    split
    · exact ih i ‹i < 2^n*w›
    · rename_i large
      have upper : i-2^n*w < 2^n*w := by
        rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc,Nat.two_mul] at fits
        omega
      have form : i-2^n*w + 2^n*w = i := Nat.sub_add_cancel (by omega)
      have rem : (i-2^n*w + 2^n*w)%w = (i-2^n*w)%w := Nat.add_mul_mod_self_right ..
      rw [form] at rem
      rw [ih _ upper,rem]

end CVLab.PeriodicColumns
