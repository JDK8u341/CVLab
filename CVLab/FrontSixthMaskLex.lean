import CVLab.FrontSixthMask

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

open ContiguousSeam.CountTransfer

/-- Compare the n+2 input bits of n windows, leftmost first, false before true.
    The infinite extensions of the inputs beyond the chain are immaterial. -/
def Lex (n : Nat) (x y : Nat → Bool) :=
  ∀ i < n+2, (∀ j < i, x j = y j) → x i = true → y i = true

variable {n : Nat} {x y z : Nat → Bool}

theorem Lex.refl (n : Nat) (x : Nat → Bool) : Lex n x x := fun _ _ _ h => h

theorem Lex.total (n : Nat) (x y : Nat → Bool) : Lex n x y ∨ Lex n y x := by
  apply Classical.or_iff_not_imp_left.mpr
  intro h i hi prior yi
  apply Classical.byContradiction
  intro xi
  apply h
  intro j _ earlier xj
  rcases Nat.lt_trichotomy j i with lt|eq|gt
  · exact (prior j lt).trans xj
  · exact False.elim (xi (eq ▸ xj))
  · exact False.elim (xi ((earlier i gt).trans yi))

theorem Lex.trans (a : Lex n x y) (b : Lex n y z) : Lex n x z := by
  intro i hi prior xi
  have same : ∀ j < i, x j = y j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      have left (k : Nat) (hk : k < j) := ih k hk (by omega)
      have right (k : Nat) (hk : k < j) := (left k hk).symm.trans (prior k (by omega))
      exact Bool.eq_iff_iff.mpr ⟨a j (by omega) left,
        fun h => (prior j hj).trans (b j (by omega) right h)⟩
  exact b i hi (fun j hj => (same j hj).symm.trans (prior j hj)) (a i hi same xi)

theorem Lex.eq (a : Lex n x y) (b : Lex n y x) (i : Nat) (hi : i < n+2) : x i = y i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have prior (j : Nat) (hj : j < i) := ih j hj (by omega)
    exact Bool.eq_iff_iff.mpr ⟨a i hi prior,b i hi (fun j hj => (prior j hj).symm)⟩

def pairLE (r s : Pair) : Bool :=
  if r.1 = s.1 then !r.2 || s.2 else !r.1

private theorem pairLE_iff (r s : Pair) :
    pairLE r s = true ↔
      (r.1 = true → s.1 = true) ∧ (r.1 = s.1 → r.2 = true → s.2 = true) := by
  rcases r with ⟨a,b⟩
  rcases s with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- In a homogeneous run with prescribed entrance, comparing the two
    exit pairs suffices whenever the preceding n bits agree. -/
theorem lex_pair (same : ∀ i < n, x i = y i) :
    pairLE (edgeBits x n) (edgeBits y n) = true ↔ Lex n x y := by
  rw [pairLE_iff]
  constructor
  · rintro ⟨first,second⟩ i hi prior xi
    by_cases earlier : i < n
    · exact (same i earlier).symm.trans xi
    rcases (show i = n ∨ i = n+1 by omega) with rfl|rfl
    · exact first xi
    · exact second (prior n (by omega)) xi
  · intro h
    refine ⟨h n (by omega) same,fun eq => h (n+1) (by omega) ?_⟩
    intro i hi
    rcases (show i < n ∨ i = n by omega) with lt|rfl
    · exact same i lt
    · exact eq

theorem minimum {α : Type} (xs : List α) (n : Nat) (f : α → Nat → Bool) (nonempty : xs ≠ []) :
    ∃ a ∈ xs, ∀ b ∈ xs, Lex n (f a) (f b) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs
      exact ⟨x,List.mem_cons_self,fun b hb => (List.mem_singleton.mp hb).symm ▸ Lex.refl n (f x)⟩
    obtain ⟨a,ha,least⟩ := ih empty
    rcases Lex.total n (f x) (f a) with front|back
    · refine ⟨x,List.mem_cons_self,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|tail
      · exact Lex.refl _ _
      · exact front.trans (least b tail)
    · refine ⟨a,List.mem_cons_of_mem x ha,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|tail
      · exact back
      · exact least b tail

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain
