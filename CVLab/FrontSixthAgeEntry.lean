import CVLab.FrontSixthAgeSupplement

namespace CVLab.FrontSixth.History.ActionRank.AgeTransfer.Universal

variable {p : BlockProgram high t} {q : BlockProgram rule u}
  {early : 60 ≤ t} {late : 60 ≤ u}

theorem clip_add (u a b : Nat) : clip u (clip u a + clip u b) = clip u (a+b) := by
  unfold clip
  omega

theorem clip_mul (u a n : Nat) : clip u (clip u a * n) = clip u (a*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ,← clip_add,ih]
    have idempotent : clip u (clip u a) = clip u a := by unfold clip; omega
    rw [idempotent,clip_add]

/-- A shared input witness is required for all three fields. It is a
    proposition and is erased, as are the validity proofs of the ranks. -/
structure Entry (before : Directory p early) (after : Directory q late) where
  /-- Length capped at 2u+7, for relative observations only. -/
  width : Nat
  old : Fin (count p early)
  tag : Fin (capacity rule t u)
  valid : ∃ input, width = clip u (FrontStream.span input) ∧ old = before.encode input ∧
    tag = repack t after width (after.encode input)

namespace Entry

variable {before : Directory p early} {after : Directory q late}

def encode (before : Directory p early) (after : Directory q late) (input : Input) :
    Entry before after :=
  ⟨clip u (FrontStream.span input),before.encode input,
    repack t after (clip u (FrontStream.span input)) (after.encode input),
    input,rfl,rfl,rfl⟩

def target (a : Entry before after) : Fin (count q late) :=
  recover before after a.old a.width a.tag

theorem target_encode (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (input : Input) :
    (encode before after input).target = after.encode input :=
  recover_repack_clip before after later input

theorem represented (a : Entry before after) : ∃ input, encode before after input = a := by
  obtain ⟨w,i,j,input,rfl,rfl,rfl⟩ := a
  exact ⟨input,rfl⟩

theorem width_le (a : Entry before after) : a.width ≤ 2*u+7 := by
  obtain ⟨input,rfl⟩ := a.represented
  exact Nat.min_le_left _ _

/-- Canonical on the two physical actions and the capped span. -/
theorem encode_eq_iff (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (a b : Input) :
    encode before after a = encode before after b ↔
      clip u (FrontStream.span a) = clip u (FrontStream.span b) ∧ before.encode a = before.encode b ∧
        after.encode a = after.encode b := by
  constructor
  · intro same
    have result := congrArg target same
    rw [target_encode before after later,target_encode before after later] at result
    exact ⟨congrArg width same,congrArg old same,result⟩
  · rintro ⟨len,first,last⟩
    simp only [encode,len,first,last]

theorem decode_exact (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (input : Input) (past future : Int → Bool) (offset : Nat) :
    after.decode (encode before after input).target past future offset =
      read rule u input past future offset := by
  rw [target_encode before after later]
  exact after.correct input past future offset

/-- Old and new ranks compose separately. Repack only the result at the
    target age. Neither operand is expanded to a list. -/
def append (later : t ≤ u) (a b : Entry before after) : Entry before after :=
  let width := clip u (a.width + b.width)
  let j := after.compose a.target b.target
  ⟨width,before.compose a.old b.old,repack t after width j,by
    obtain ⟨left,h₁⟩ := a.represented
    obtain ⟨right,h₂⟩ := b.represented
    refine ⟨left ++ right,?_⟩
    dsimp only [width,j]
    rw [← h₁,← h₂,span_append,before.encode_append,after.encode_append,
      target_encode before after later,target_encode before after later]
    simp only [encode,clip_add,and_self]⟩

theorem append_encode (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (a b : Input) :
    append later (encode before after a) (encode before after b) = encode before after (a ++ b) := by
  simp only [append,target_encode before after later]
  simp only [encode,span_append,before.encode_append,after.encode_append,clip_add]

theorem target_append (later : t ≤ u) (a b : Entry before after) :
    (append later a b).target = after.compose a.target b.target := by
  obtain ⟨x,rfl⟩ := a.represented
  obtain ⟨y,rfl⟩ := b.represented
  simp only [append_encode,target_encode before after later,after.encode_append]

theorem append_assoc (later : t ≤ u) (a b c : Entry before after) :
    append later (append later a b) c = append later a (append later b c) := by
  obtain ⟨x,rfl⟩ := a.represented
  obtain ⟨y,rfl⟩ := b.represented
  obtain ⟨z,rfl⟩ := c.represented
  simp only [append_encode,List.append_assoc]

theorem span_power (input : Input) (n : Nat) :
    FrontStream.span (copies input n) = FrontStream.span input * n := by
  induction n with
  | zero => simp [copies,FrontStream.span]
  | succ n ih => rw [copies,span_append,ih,Nat.mul_succ,Nat.add_comm]

/-- A binary repetition count needs one span multiplication, two
    single-age powers and one bounded repacking. -/
def power (later : t ≤ u) (a : Entry before after) (n : Nat) : Entry before after :=
  let width := clip u (a.width*n)
  let j := after.power a.target n
  ⟨width,before.power a.old n,repack t after width j,by
    obtain ⟨input,h⟩ := a.represented
    refine ⟨copies input n,?_⟩
    dsimp only [width,j]
    rw [← h,span_power,target_encode before after later,after.power_exact,after.iterate_encode,
      before.power_exact,← before.iterate_encode]
    simp only [encode,clip_mul,and_self]⟩

theorem power_encode (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (input : Input) (n : Nat) :
    power later (encode before after input) n = encode before after (copies input n) := by
  simp only [power,target_encode before after later,after.power_exact,after.iterate_encode]
  simp only [encode,span_power,before.power_exact,before.iterate_encode,clip_mul]

theorem target_power (later : t ≤ u) (a : Entry before after) (n : Nat) :
    (power later a n).target = after.power a.target n := by
  obtain ⟨x,rfl⟩ := a.represented
  rw [power_encode,target_encode before after later,target_encode before after later,
    after.power_exact,after.iterate_encode]

theorem power_add (later : t ≤ u) (a : Entry before after) (m n : Nat) :
    a.power later (m+n) = append later (a.power later m) (a.power later n) := by
  obtain ⟨x,rfl⟩ := a.represented
  simp only [power_encode,append_encode,copies_add]


theorem power_saturated (later : t ≤ u) (a : Entry before after)
    (left : 2*u+7 ≤ m) (right : 2*u+7 ≤ n) :
    power later a m = power later a n := by
  have span : clip u (a.width*m) = clip u (a.width*n) := by
    by_cases empty : a.width = 0
    · rw [empty,Nat.zero_mul,Nat.zero_mul]
    · have h₁ := Nat.le_mul_of_pos_left m (by omega : 0 < a.width)
      have h₂ := Nat.le_mul_of_pos_left n (by omega : 0 < a.width)
      unfold clip
      omega
  have old : before.power a.old m = before.power a.old n := by
    rw [before.power_cap a.old m,before.power_cap a.old n,
      Nat.min_eq_right (by omega : 2*t ≤ m),Nat.min_eq_right (by omega : 2*t ≤ n)]
  have new : after.power a.target m = after.power a.target n := by
    rw [after.power_cap a.target m,after.power_cap a.target n,
      Nat.min_eq_right (by omega : 2*u ≤ m),Nat.min_eq_right (by omega : 2*u ≤ n)]
  simp only [power,span,old,new]

/-- This is sharp for the chosen triple, which retains capped length.
    The two physical actions by themselves stabilize earlier. -/
theorem power_stable_iff (before : Directory p early) (after : Directory q late) (later : t ≤ u)
    (n : Nat) : (∀ a : Entry before after, power later a n = power later a (n+1)) ↔
      2*u+7 ≤ n := by
  constructor
  · intro all
    have eq := congrArg width (all (encode before after [⟨true,1⟩]))
    have one : clip u 1 = 1 := by unfold clip; omega
    change clip u (clip u 1*n) = clip u (clip u 1*(n+1)) at eq
    rw [one,Nat.one_mul,Nat.one_mul] at eq
    unfold clip at eq
    omega
  · intro large a
    exact power_saturated later a large (by omega)

def doubleFast (later : t ≤ u) (a : Entry before after) (e : Nat) : Entry before after :=
  power later a (2 ^ min e ((2*u+7).log2+1))

theorem doubleFast_exact (later : t ≤ u) (a : Entry before after) (e : Nat) :
    doubleFast later a e = power later a (2^e) := by
  unfold doubleFast
  by_cases small : e ≤ (2*u+7).log2+1
  · rw [Nat.min_eq_left small]
  · rw [Nat.min_eq_right (by omega)]
    have cutoff : 2*u+7 < 2^((2*u+7).log2+1) := Nat.lt_log2_self
    have huge : 2*u+7 < 2^e := (Nat.log2_lt (by omega : 2*u+7 ≠ 0)).mp (by omega)
    exact power_saturated later a (by omega) (by omega)

end Entry
end CVLab.FrontSixth.History.ActionRank.AgeTransfer.Universal
