import CVLab.FrontSixthAllAges

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

theorem copies_width (input : Input) (n : Nat) :
    FrontStream.span (copies input n) = n * FrontStream.span input := by
  induction n with
  | zero => simp [copies,FrontStream.span]
  | succ n ih => rw [copies,span_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_size (input : Input) (n : Nat) :
    (copies input n).length = n * input.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

/-- The smallest number of *additional* full copies that puts the last
    dead cell of the first retained copy behind the guard. -/
def extra (width last : Nat) := (7-last+(width-1))/width

theorem extra_iff (positive : 0 < width) (last n : Nat) :
    extra width last ≤ n ↔ 7 ≤ last + n*width := by
  rw [extra,Nat.div_le_iff_le_mul positive]
  omega

theorem extra_small (positive : 0 < width) (last : Nat) :
    extra width last ≤ 7 := (extra_iff positive last _).mpr (by omega)

theorem forget_prefix (q : BlockProgram high t) (late : 60 ≤ t)
    (input : Input) (mixed : finalLive input < FrontStream.span input)
    (s : Nat) (wide : extra (FrontStream.span input) (finalLive input) ≤ s)
    (a b : CompactCode high t) :
    q.advance late a (copies input (s+1)) = q.advance late b (copies input (s+1)) := by
  rcases suffix_split input with ⟨live,_⟩ | ⟨_,reset⟩
  · omega
  obtain ⟨l,left⟩ := reset q late a
  obtain ⟨r,right⟩ := reset q late b
  rw [copies,q.advance_append,q.advance_append,left,right]
  let tail : Input := ⟨true,finalLive input⟩ :: copies input s
  have size : 7 ≤ FrontStream.span tail := by
    change 7 ≤ finalLive input + FrontStream.span (copies input s)
    rw [copies_width]
    exact (extra_iff (by omega) _ _).mp wide
  exact (q.guarded late).advance_dead_guard l r tail size

/-- The omitted prefix becomes one dead block of equal physical span.
    The right edge stays at its original absolute position. -/
def compactCopies (input : Input) (n : Nat) : Input :=
  let width := FrontStream.span input
  let last := finalLive input
  if last = width then [⟨true,n*width⟩]
  else
    let keep := extra width last + 1
    ⟨false,(n-keep)*width⟩ :: copies input (min n keep)

theorem compact_width (input : Input) (n : Nat) :
    FrontStream.span (compactCopies input n) = n * FrontStream.span input := by
  unfold compactCopies
  dsimp only
  split
  · exact Nat.add_zero _
  · let k := extra (FrontStream.span input) (finalLive input)+1
    change (n-k)*FrontStream.span input + FrontStream.span (copies input (min n k)) = _
    rw [copies_width,← Nat.add_mul,show n-k+min n k = n by omega]

theorem compact_size (input : Input) (n : Nat) :
    (compactCopies input n).length ≤ 1+8*input.length := by
  unfold compactCopies
  dsimp only
  split
  · simp
  · rename_i ne
    have := finalLive_le input
    have h := extra_small (by omega : 0 < FrontStream.span input) (finalLive input)
    rw [List.length_cons,copies_size,Nat.add_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

private theorem copies_live (q : BlockProgram high t) (late : 60 ≤ t) (input : Input)
    (live : finalLive input = FrontStream.span input) (n : Nat) (code : CompactCode high t) :
    q.advance late code (copies input n) = q.appendBlock late code true (n*FrontStream.span input) := by
  rcases suffix_split input with ⟨_,shift⟩ | ⟨dead,_⟩
  · induction n generalizing code with
    | zero => rw [Nat.zero_mul]; rfl
    | succ n ih =>
      rw [copies,q.advance_append,ih,shift q late code,live,q.appendBlock_merge,Nat.succ_mul,Nat.add_comm]
  · omega

theorem compact_exact (q : BlockProgram high t) (late : 60 ≤ t) (input : Input)
    (n : Nat) (code : CompactCode high t) :
    q.advance late code (compactCopies input n) = q.advance late code (copies input n) := by
  unfold compactCopies
  dsimp only
  split
  · rename_i live
    exact (copies_live q late input live n code).symm
  · rename_i mixed
    have := finalLive_le input
    let s := extra (FrontStream.span input) (finalLive input)
    by_cases short : n ≤ s+1
    · rw [Nat.min_eq_left short,Nat.sub_eq_zero_of_le short,Nat.zero_mul]
      rfl
    · rw [Nat.min_eq_right (by omega : s+1 ≤ n)]
      conv =>
        rhs
        rw [show n = n-(s+1)+(s+1) by omega,copies_add,q.advance_append]
      exact forget_prefix q late input (by omega) s (Nat.le_refl _)
        (q.appendBlock late code false ((n-(s+1))*FrontStream.span input)) _

def Word.power (a : Word) (n : Nat) : Word := encode (compactCopies a.replay n)

theorem Word.power_width (a : Word) (n : Nat) : (a.power n).width = n*a.width := by
  change FrontStream.span (compactCopies a.replay n) = _
  rw [compact_width,a.span]

theorem Word.power_size (a : Word) (n : Nat) : (compactCopies a.replay n).length ≤ 73 := by
  have := compact_size a.replay n
  have := a.size
  omega

theorem Word.apply_power (a : Word) (n : Nat) (q : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) :
    (a.power n).apply q late code = q.advance late code (copies a.replay n) := by
  rw [power,apply_encode,compact_exact]

theorem Word.power_spec {a : Word} {input : Input} (same : a.Eqv (encode input)) (n : Nat) :
    (a.power n).Eqv (encode (copies input n)) := by
  refine ⟨?_,?_⟩
  · rw [power_width,same.1]
    exact (copies_width input n).symm
  intro high t q late code
  rw [apply_power,apply_encode]
  induction n generalizing code with
  | zero => rfl
  | succ n ih =>
    rw [copies,copies,q.advance_append,q.advance_append,a.apply_replay,same.2 q late,apply_encode,ih]

theorem power_encode (input : Input) (n : Nat) :
    ((encode input).power n).Eqv (encode (copies input n)) :=
  Word.power_spec ⟨rfl,fun _ _ _ => rfl⟩ n

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
