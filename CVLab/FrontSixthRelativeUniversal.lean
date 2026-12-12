import CVLab.FrontSixthRelativeBirth
import CVLab.FrontSixthRelativeLocate
import CVLab.FrontSixthSpanBits

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal

theorem start_inc (w : Nat) : start w + inc w = start (w+1) := by
  cases w with
  | zero => rw [inc_zero]; rfl
  | succ n => exact inc_succ n

theorem inc_periodic (w : Nat) (large : 120 ≤ w) : inc (w+8) = inc w := by
  have a := start_periods w large 1
  have b := start_periods (w+1) (by omega) 1
  simp only [Nat.mul_one] at a b
  have := start_inc w
  have later := start_inc (w+8)
  rw [show w+8+1 = w+1+8 by omega] at later
  omega

private theorem minimal (a : Word) : (name (shortest a)).minWidth = (shortest a).width := by
  rw [name_shortest,shortest_width]

/-- Enumerate in increasing order of the first span at which each
    relative action occurs. There is no ambient maximum in this code. -/
def ordinal (a : Word) : Nat := start (shortest a).width + localRank (shortest a)

theorem interval (a : Word) :
    start (shortest a).width ≤ ordinal a ∧ ordinal a < start ((shortest a).width+1) := by
  rw [ordinal,← start_inc]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (local_lt _ (minimal a)) _⟩

theorem locate_ordinal (a : Word) : locate (ordinal a) = (shortest a).width :=
  locate_of (interval a).1 (interval a).2

theorem fits (a : Word) (M : Nat) : ordinal a < capacity M ↔ (shortest a).width ≤ M := by
  rw [← locate_le_iff,locate_ordinal]

private def index (z : Nat) : Fin (inc (locate z)) :=
  ⟨z-start (locate z),by
    obtain ⟨lo,hi⟩ := bracket z
    rw [← start_inc] at hi
    omega⟩

/-- Every natural number denotes an action, with a shortest realization. -/
def restore (z : Nat) : Word := localGet (locate z) (index z)

theorem restore_width (z : Nat) : (restore z).width = locate z := rfl

theorem restore_min (z : Nat) : (name (restore z)).minWidth = (restore z).width :=
  localGet_min _ _

private theorem local_congr (same : a.Eqv b) : localRank a = localRank b := by
  obtain ⟨len,slot⟩ := (Dense.eqv_slot a b).mp same
  simp only [localRank,← len,slot]

theorem ordinal_restore (z : Nat) : ordinal (restore z) = z := by
  have len : (shortest (restore z)).width = (restore z).width := restore_min z
  have same := Equiv.eqv (shortest_equiv (restore z)) len
  rw [ordinal,len,local_congr same,restore,localGet_width,localRank_get]
  exact Nat.add_sub_of_le (bracket z).1

private theorem local_eq {i : Fin (inc w)} {j : Fin (inc v)}
    (len : w = v) (idx : i.val = j.val) : localGet w i = localGet v j := by
  subst v
  rw [Fin.ext idx]

theorem restore_ordinal (a : Word) : Equiv (restore (ordinal a)) a := by
  let b := shortest a
  have eq : restore (ordinal a) = localGet b.width ⟨localRank b,local_lt _ (minimal a)⟩ := by
    refine local_eq (locate_ordinal a) ?_
    change ordinal a - start (locate (ordinal a)) = localRank b
    rw [locate_ordinal,ordinal,Nat.add_sub_cancel_left]
  intro rule t q late code
  rw [eq]
  exact ((localGet_rank b (minimal a)).2 q late code).trans (shortest_equiv a q late code)

theorem exact (a b : Word) : ordinal a = ordinal b ↔ Equiv a b := by
  constructor
  · intro same
    apply Equiv.trans (Equiv.symm (restore_ordinal a))
    rw [same]
    exact restore_ordinal b
  · intro same
    rw [ordinal,ordinal,shortest_eq.mpr same]

/-- The code is valid simultaneously at every bound. Its prefix up to
    the capacity at M is exactly the set of actions realizable by M. -/
def book (M : Nat) : Book false M (capacity M) where
  rank := ordinal
  get i := restore i.val
  bound a small := (fits a M).mpr (Nat.le_trans (shortest_le a) small)
  width i := (locate_le_iff _ _).mpr i.isLt
  rank_get i := ordinal_restore i.val
  congr a b _ _ _ same := (exact a b).mpr same
  restore a _ := ⟨fun h => by contradiction,restore_ordinal a⟩

theorem realizable_iff (z M : Nat) :
    (∃ a : Word, a.width ≤ M ∧ ordinal a = z) ↔ z < capacity M := by
  refine ⟨?_,fun fit => ⟨restore z,(locate_le_iff _ _).mpr fit,ordinal_restore _⟩⟩
  rintro ⟨a,small,rfl⟩
  exact (book M).bound a small

def compile (a : Input) : Nat := ordinal (encode a)

def append (x y : Nat) : Nat := ordinal ((restore x).append (restore y))

def power (x n : Nat) : Nat := ordinal ((restore x).power n)

theorem compile_exact (a b : Input) :
    compile a = compile b ↔ ∀ rule t, 60 ≤ t → ∀ past future j,
      read rule t a past future j = read rule t b past future j := by
  rw [compile,compile,exact,inputs]

theorem append_ordinal (a b : Word) :
    append (ordinal a) (ordinal b) = ordinal (a.append b) :=
  (exact _ _).mpr (Equiv.append (restore_ordinal a) (restore_ordinal b))

theorem power_ordinal (a : Word) (n : Nat) : power (ordinal a) n = ordinal (a.power n) :=
  (exact _ _).mpr (Equiv.power (restore_ordinal a) n)

theorem compile_append (a b : Input) : compile (a++b) = append (compile a) (compile b) := by
  rw [compile,compile,compile,append_ordinal,exact]
  apply of_eqv
  rw [← Dense.Token.equal_iff,← Dense.Token.append_ofWord]
  exact Dense.Token.compile_append a b

theorem compile_power (a : Input) (n : Nat) : compile (copies a n) = power (compile a) n := by
  rw [compile,compile,power_ordinal,exact]
  exact of_eqv (power_encode a n).symm

theorem append_assoc (x y z : Nat) : append (append x y) z = append x (append y z) := by
  have both := (exact _ _).mpr (of_eqv (Word.append_assoc (restore x) (restore y) (restore z)))
  simpa only [← append_ordinal,ordinal_restore] using both

theorem restore_apply (a : Input) (q : BlockProgram rule t) (late : 60 ≤ t)
    (code : CompactCode rule t) :
    (restore (compile a)).apply q late code = q.advance late code a :=
  (Equiv.apply (restore_ordinal _) q late code).trans (apply_encode q late _ _)

theorem restore_read (a : Input) (q : BlockProgram rule t) (late : 60 ≤ t)
    (past future : Int → Bool) (j : Nat) :
    (restore (compile a)).decode q late past future j = read rule t a past future j := by
  rw [Word.decode,restore_apply,q.advance_encode,q.catalog.exact late]
  rfl

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal
