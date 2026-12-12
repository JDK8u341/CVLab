import CVLab.FrontSixthSpanBook
import CVLab.FrontSixthSpanCount
import CVLab.FrontSixthLocate

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense.Layout

/-- The same natural code works under any larger bound, or without a
    supplied bound. Concatenate all width classes in increasing order. -/
def ordinal (a : Token) : Nat := fast a.width + a.ordinal

def capacity (M : Nat) := fast (M+1)

theorem strict {a b : Nat} (lt : a < b) : fast a < fast b := by
  rw [fast_eq,fast_eq]
  exact base_strict lt

theorem interval (a : Token) : fast a.width ≤ ordinal a ∧ ordinal a < fast (a.width+1) := by
  rw [ordinal,fast_eq,fast_eq,base_succ]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left a.valid _⟩

theorem fits (a : Token) (M : Nat) : ordinal a < capacity M ↔ a.width ≤ M := by
  have h := interval a
  rw [capacity,fast_eq]
  rw [fast_eq,fast_eq] at h
  constructor
  · intro small
    apply Nat.le_of_not_lt
    intro big
    have := base_mono (m := M+1) big
    omega
  · intro ok
    exact Nat.lt_of_lt_of_le h.2 (base_mono (Nat.succ_le_succ ok))

theorem injective {a b : Token} (hit : ordinal a = ordinal b) : a = b := by
  have len := Nat.le_antisymm
    ((fits a b.width).mp (hit.symm ▸ (interval b).2))
    ((fits b a.width).mp (hit ▸ (interval a).2))
  apply Token.ext len
  rw [ordinal,ordinal,len] at hit
  exact Nat.add_left_cancel hit

/-- Use a checked ordinal when the caller knows the maximum span. -/
def unpack (M : Nat) (z : Fin (capacity M)) : Token :=
  let w := Locate.find fast M z.val
  let i := z.val-fast w
  have valid : i < count w := by
    obtain ⟨_,lo,hi⟩ := Locate.spec fast M z.val strict (by rw [fast_eq,base]; omega) z.isLt
    change fast w ≤ z.val at lo
    change z.val < fast (w+1) at hi
    rw [fast_eq,base_succ,← fast_eq] at hi
    dsimp only [i]
    omega
  ⟨w,i,valid⟩

theorem ordinal_unpack (M : Nat) (z : Fin (capacity M)) : ordinal (unpack M z) = z.val := by
  have bound := (Locate.spec fast M z.val strict (by rw [fast_eq,base]; omega) z.isLt).2.1
  exact Nat.add_sub_of_le bound

theorem unpack_width (M : Nat) (z : Fin (capacity M)) : (unpack M z).width ≤ M :=
  Locate.find_le fast M z.val

theorem unpack_ordinal (M : Nat) (a : Token) (ok : a.width ≤ M) :
    unpack M ⟨ordinal a,(fits a M).mpr ok⟩ = a :=
  injective (ordinal_unpack _ _)

theorem base_ge (n : Nat) : n ≤ base n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [base_succ]; have := count_pos n; omega

/-- No maximum span and no holes. The number itself is always a valid
    upper bound on its width. -/
def restore (z : Nat) : Token :=
  unpack z ⟨z,by rw [capacity,fast_eq]; exact base_ge (z+1)⟩

theorem ordinal_restore (z : Nat) : ordinal (restore z) = z := ordinal_unpack _ _

theorem restore_ordinal (a : Token) : restore (ordinal a) = a :=
  injective (ordinal_restore _)

def book (M : Nat) : Book true M (capacity M) where
  rank a := ordinal (Token.ofWord a)
  get i := (unpack M i).word
  bound a h := (fits _ M).mpr h
  width i := unpack_width M i
  rank_get i := by rw [Token.ofWord_word,ordinal_unpack]
  congr a b _ _ len same := congrArg ordinal ((Token.equal_iff a b).mpr (same.eqv (len rfl)))
  restore a h := by
    dsimp only
    rw [unpack_ordinal M (Token.ofWord a) h]
    exact ⟨fun _ => rfl,Relative.of_eqv (get_rank a)⟩

theorem alphabet_iff (M k : Nat) : Service true M (Fin k) ↔ capacity M ≤ k :=
  (book M).alphabet k

theorem bits_iff (M w : Nat) : Service true M (BitVec w) ↔ capacity M ≤ 2^w :=
  (book M).bits w

/-- Total operations on natural codes, with literal equality and no
    caller-maintained length or table. -/
def compile (a : Input) : Nat := ordinal (Token.compile a)

def append (x y : Nat) : Nat := ordinal ((restore x).append (restore y))

def power (x n : Nat) : Nat := ordinal ((restore x).power n)

theorem compile_append (a b : Input) : compile (a++b) = append (compile a) (compile b) := by
  rw [append,compile,compile,compile,Token.compile_append,restore_ordinal,restore_ordinal]

theorem compile_power (a : Input) (n : Nat) : compile (copies a n) = power (compile a) n := by
  rw [power,compile,compile,Token.compile_power,restore_ordinal]

theorem append_assoc (a b c : Nat) : append (append a b) c = append a (append b c) := by
  simp only [append,restore_ordinal,Token.append_assoc]

theorem compile_span (a : Input) : (restore (compile a)).width = FrontStream.span a := by
  rw [compile,restore_ordinal]
  rfl

theorem compile_read (a : Input) (q : BlockProgram rule t) (late : 60 ≤ t)
    (past future : Int → Bool) (offset : Nat) :
    (restore (compile a)).word.decode q late past future offset = read rule t a past future offset := by
  rw [compile,restore_ordinal]
  exact (decode_rank _ q late past future offset).trans (decode_encode q late a past future offset)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense.Layout
