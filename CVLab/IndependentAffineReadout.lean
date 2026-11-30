import CVLab.OddSupportLinearLower

namespace CVLab

private theorem splitBits {n m : Nat} (word : BitVec (n+m)) :
    word.extractLsb' m n ++ word.extractLsb' 0 m = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [BitVec.getLsbD_append]
  by_cases lo : i < m
  · simp [lo]
  · have hi : i-m < n := by omega
    have same : m+(i-m)=i := by omega
    simp [lo,hi,same]

private theorem lowBits_append {n m : Nat} (upper : BitVec n) (lower : BitVec m) :
    (upper ++ lower).extractLsb' 0 m = lower := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp [BitVec.getLsbD_append,bound]

private theorem highBits_append {n m : Nat} (upper : BitVec n) (lower : BitVec m) :
    (upper ++ lower).extractLsb' m n = upper := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp [BitVec.getLsbD_append,bound,show ¬ m+i < m by omega,show m+i-m = i by omega]

def andBlocks {n m : Nat} (first : BitVec n → Bool) (second : BitVec m → Bool) (word : BitVec (n+m)) : Bool :=
  first (word.extractLsb' m n) && second (word.extractLsb' 0 m)

@[simp] theorem andBlocks_append {n m : Nat} (f : BitVec n → Bool) (g : BitVec m → Bool)
    (a : BitVec n) (b : BitVec m) : andBlocks f g (a ++ b) = (f a && g b) := by
  rw [andBlocks,highBits_append,lowBits_append]

private theorem xorTwice {n : Nat} (a d : BitVec n) : (a ^^^ d) ^^^ d = a := by
  rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

private theorem stable_true_iff {n : Nat} (f : BitVec n → Bool) (d : BitVec n)
    (forward : ∀ a, f a = true → f (a ^^^ d) = true) : ∀ a, f (a ^^^ d) = f a := by
  intro a
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun hi => by simpa only [xorTwice] using forward (a ^^^ d) hi,forward a⟩

/-- Independent acceptance conditions preserve the absence of XOR periods.
    The proof uses one accepted input in each factor. -/
theorem no_period_andBlocks {n m : Nat} (f : BitVec n → Bool) (g : BitVec m → Bool)
    (rigidF : NoXorPeriod f) (rigidG : NoXorPeriod g) (p : BitVec n) (q : BitVec m)
    (hp : f p = true) (hq : g q = true) : NoXorPeriod (andBlocks f g) := by
  intro delta preserves
  let upper := delta.extractLsb' m n
  let lower := delta.extractLsb' 0 m
  have assembled (a : BitVec n) (b : BitVec m) :
      andBlocks f g ((a ++ b) ^^^ delta) = (f (a ^^^ upper) && g (b ^^^ lower)) := by
    have same : (a ++ b) ^^^ delta = (a ^^^ upper) ++ (b ^^^ lower) := by
      conv => lhs; rw [← splitBits delta]
      rw [BitVec.xor_append]
    rw [same,andBlocks_append]
  have noUpper : upper = 0 := by
    apply rigidF
    apply stable_true_iff
    intro a yes
    have exact := preserves (a ++ q)
    rw [assembled,andBlocks_append,yes,hq] at exact
    exact (Bool.and_eq_true_iff.mp exact).1
  have noLower : lower = 0 := by
    apply rigidG
    apply stable_true_iff
    intro b yes
    have exact := preserves (p ++ b)
    rw [assembled,andBlocks_append,hp,yes] at exact
    exact (Bool.and_eq_true_iff.mp exact).2
  have split := splitBits delta
  change upper ++ lower = delta at split
  rw [noUpper,noLower] at split
  apply BitVec.eq_of_toNat_eq
  rw [← split]
  simp [BitVec.toNat_append]

/-- The product predicates use only a sequence of block reads. -/
def allBlocks {width : Nat} (accept : BitVec width → Bool) :
    (n : Nat) → BitVec (width*n) → Bool
  | 0, _ => true
  | n+1, word => andBlocks (allBlocks accept n) accept word

def repeatBlock {width : Nat} (block : BitVec width) : (n : Nat) → BitVec (width*n)
  | 0 => 0
  | n+1 => repeatBlock block n ++ block

theorem allBlocks_readsRepeat {width : Nat} (f : BitVec width → Bool) (p : BitVec width)
    (accepted : f p = true) (n : Nat) : allBlocks f n (repeatBlock p n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allBlocks,repeatBlock,ih,accepted]

theorem allBlocks_no_period {width : Nat} (f : BitVec width → Bool) (rigid : NoXorPeriod f)
    (p : BitVec width) (accepted : f p = true) (n : Nat) : NoXorPeriod (allBlocks f n) := by
  induction n with
  | zero => intro delta _; exact BitVec.eq_of_getLsbD_eq (fun i small => by omega)
  | succ n ih =>
    exact no_period_andBlocks (allBlocks f n) f ih rigid (repeatBlock p n) p
      (allBlocks_readsRepeat f p accepted n) accepted

end CVLab
