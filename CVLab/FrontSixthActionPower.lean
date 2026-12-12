import CVLab.FrontSixthRankProgram

namespace CVLab.FrontSixth.History.ActionRank

open FrontFifth.History (SegmentForm)
open FrontFifth.History.OrdinalAction (compile_exact uniform_run)

/-- Expansion used only in the reference semantics. -/
def copies (input : Input) : Nat → Input
  | 0 => []
  | n+1 => input ++ copies input n

theorem copies_add (input : Input) (m n : Nat) :
    copies input (m+n) = copies input m ++ copies input n := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [Nat.succ_add,copies,copies,ih,List.append_assoc]

private theorem span_append (a b : Input) :
    FrontStream.span (a ++ b) = FrontStream.span a + FrontStream.span b := by
  induction a with
  | nil => simp [FrontStream.span]
  | cons head tail ih =>
    simp only [FrontStream.span,List.map_cons,List.cons_append,List.sum_cons] at ih ⊢
    rw [ih,Nat.add_assoc]

private theorem span_copies (input : Input) (positive : 1 ≤ FrontStream.span input) (n : Nat) :
    n ≤ FrontStream.span (copies input n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [copies,span_append]; omega

/-- The live interval also contains the identity at length zero.
    A saturated shift lands in the constant family. -/
def shiftRank (program : BlockProgram high t) (late : 60 ≤ t) (n : Nat) : Fin (count program late) :=
  if small : n < 2*t then liveRank program late ⟨n,small⟩
  else constantRank program late (.inl ⟨2*t-7,by omega⟩)

def IsShift (program : BlockProgram high t) (late : 60 ≤ t) (i : Fin (count program late)) : Prop :=
  minimumCount high t ≤ i.val ∧ i.val < minimumCount high t + 2*t

instance (program : BlockProgram high t) (late : 60 ≤ t) (i : Fin (count program late)) :
    Decidable (IsShift program late i) := by unfold IsShift; infer_instance

theorem liveRank_isShift (program : BlockProgram high t) (late : 60 ≤ t) (n : Fin (2*t)) :
    IsShift program late (liveRank program late n) := by
  change minimumCount high t ≤ minimumCount high t+n.val ∧ minimumCount high t+n.val < minimumCount high t+2*t
  have := n.isLt
  omega

namespace Directory

variable {program : BlockProgram high t} {late : 60 ≤ t}

theorem shift_exact (dir : Directory program late) (n : Nat) (code : CompactCode high t) :
    (dir.get (shiftRank program late n)).run code = program.appendBlock late code true n := by
  rw [get_exact,shiftRank]
  split
  · rw [keyAt_live,compile_exact]
    rfl
  · rw [keyAt_constant,uniform_run,program.full_live_constant late n (by omega)]

theorem shift_eq_iff (dir : Directory program late) (m n : Nat) :
    shiftRank program late m = shiftRank program late n ↔ min (2*t) m = min (2*t) n := by
  constructor
  · intro eq
    have recover (k : Nat) : program.liveLength late (dir.get (shiftRank program late k)).run = min (2*t) k := by
      have run := funext (dir.shift_exact k)
      rw [run,program.liveLength_capped]
    rw [← recover m,← recover n,eq]
  · intro eq
    by_cases both : m < 2*t
    · rw [show m = n by omega]
    · simp only [shiftRank,dif_neg both,dif_neg (show ¬n < 2*t by omega)]

/-- Reference monoid power. Only exponents at most eight will be passed
    to this recursion by the fast operation. -/
def iterate (dir : Directory program late) (i : Fin (count program late)) : Nat → Fin (count program late)
  | 0 => shiftRank program late 0
  | n+1 => dir.compose i (dir.iterate i n)

theorem iterate_encode (dir : Directory program late) (input : Input) (n : Nat) :
    dir.iterate (dir.encode input) n = dir.encode (copies input n) := by
  induction n with
  | zero =>
    apply dir.extensional
    intro code
    rw [iterate,dir.shift_exact,dir.encode_exact]
    rfl
  | succ n ih => rw [iterate,ih,copies,dir.encode_append]

theorem iterate_add (dir : Directory program late) (i : Fin (count program late)) (m n : Nat) :
    dir.iterate i (m+n) = dir.compose (dir.iterate i m) (dir.iterate i n) := by
  obtain ⟨input,rfl⟩ := dir.encode_surjective i
  rw [iterate_encode,iterate_encode,iterate_encode,copies_add,dir.encode_append]

theorem iterate_shift (dir : Directory program late) (k n : Nat) :
    dir.iterate (shiftRank program late k) n = shiftRank program late (k*n) := by
  induction n with
  | zero => rw [iterate,Nat.mul_zero]
  | succ n ih =>
    rw [iterate,ih]
    apply dir.extensional
    intro code
    rw [compose_exact,shift_exact,shift_exact,shift_exact,program.appendBlock_merge,
      Nat.mul_succ,Nat.add_comm k]

private theorem mixed_eight (dir : Directory program late) (k : Nat) (tail : Input)
    (a b : CompactCode high t) :
    let word := (SegmentForm.mixed k tail).blocks
    (dir.get (dir.iterate (dir.encode word) 8)).run a = (dir.get (dir.iterate (dir.encode word) 8)).run b := by
  intro word
  rw [iterate_encode,encode_exact,encode_exact,copies]
  have positive : 1 ≤ FrontStream.span word := by
    simp only [word,SegmentForm.blocks,FrontStream.span,List.map_cons,List.sum_cons]
    omega
  have wide : 7 ≤ FrontStream.span (tail ++ copies word 7) := by
    rw [span_append]
    have := span_copies word positive 7
    omega
  exact SegmentForm.long_tail_constant (program.guarded late) k (tail ++ copies word 7) wide a b

/-- Eight copies of any action outside the live interval erase the
    incoming history, whatever word was used to construct the action. -/
theorem nonshift_eight (dir : Directory program late) (i : Fin (count program late))
    (other : ¬ IsShift program late i) (a b : CompactCode high t) :
    (dir.get (dir.iterate i 8)).run a = (dir.get (dir.iterate i 8)).run b := by
  obtain ⟨form,eq⟩ := keyAt_realized program late i
  cases form with
  | live k =>
    by_cases small : k < 2*t
    · have same : liveRank program late ⟨k,small⟩ = i :=
        keyAt_injective program late ((keyAt_live program late _).trans eq)
      exact False.elim (other (same ▸ liveRank_isShift program late _))
    · have same : i = shiftRank program late k := by
        apply dir.extensional
        intro code
        rw [shift_exact,get_exact,← eq,compile_exact]
        rfl
      rw [same,dir.iterate_shift,shift_exact,shift_exact,program.full_live_constant late _ (by omega),
        program.full_live_constant late _ (by omega)]
  | mixed k tail =>
    have same : i = dir.encode (SegmentForm.mixed k tail).blocks := by
      apply dir.extensional
      intro code
      rw [encode_exact,get_exact,← eq,compile_exact]
      rfl
    rw [same]
    exact dir.mixed_eight k tail a b

theorem iterate_nonshift (dir : Directory program late) (i : Fin (count program late))
    (other : ¬ IsShift program late i) (n : Nat) :
    dir.iterate i n = dir.iterate i (min n 8) := by
  by_cases small : n ≤ 8
  · rw [Nat.min_eq_left small]
  · rw [Nat.min_eq_right (by omega : 8 ≤ n)]
    calc
      _ = dir.iterate i ((n-8)+8) := by rw [Nat.sub_add_cancel (by omega : 8 ≤ n)]
      _ = _ := by
        rw [iterate_add]
        apply dir.extensional
        intro code
        rw [compose_exact]
        exact dir.nonshift_eight i other _ _

/-- The same prepared key is shared by every iteration. -/
private def follow (key : Key high t) : Nat → CompactCode high t → CompactCode high t
  | 0,code => code
  | n+1,code => follow key n (key.run code)

private theorem follow_exact (dir : Directory program late) (i : Fin (count program late)) (n : Nat)
    (code : CompactCode high t) :
    follow (dir.get i) n code = (dir.get (dir.iterate i n)).run code := by
  induction n generalizing code with
  | zero =>
    rw [iterate,dir.shift_exact]
    rfl
  | succ n ih => rw [follow,ih,iterate,compose_exact]

/-- A reset action can be ranked from just one orbit. -/
private def resetRank (dir : Directory program late) (i : Fin (count program late)) :
    Fin (count program late) :=
  constantRank program late (follow (dir.get i) 8 (.inl ⟨0,by omega⟩))

private theorem resetRank_exact (dir : Directory program late) (i : Fin (count program late))
    (other : ¬ IsShift program late i) :
    dir.resetRank i = dir.iterate i 8 := by
  apply dir.extensional
  intro code
  rw [resetRank,get_exact,keyAt_constant,uniform_run,follow_exact]
  exact dir.nonshift_eight i other _ _

/-- Binary multiplicities are never expanded into a word. The rank
    interval itself identifies when to use a capped live shift. -/
def power (dir : Directory program late) (i : Fin (count program late)) (n : Nat) : Fin (count program late) :=
  if IsShift program late i then shiftRank program late ((i.val-minimumCount high t)*n)
  else if 8 ≤ n then dir.resetRank i else dir.iterate i n

theorem power_exact (dir : Directory program late) (i : Fin (count program late)) (n : Nat) :
    dir.power i n = dir.iterate i n := by
  unfold power
  split
  · rename_i inside
    obtain ⟨lo,hi⟩ := inside
    let k := i.val-minimumCount high t
    have small : k < 2*t := by dsimp [k]; omega
    have same : shiftRank program late k = i := by
      rw [shiftRank,dif_pos small]
      apply Fin.ext
      change minimumCount high t + k = i.val
      dsimp [k]
      omega
    exact (dir.iterate_shift k n).symm.trans (congrArg (fun j => dir.iterate j n) same)
  · rename_i other
    split
    · rename_i long
      rw [dir.resetRank_exact i other,dir.iterate_nonshift i other n,Nat.min_eq_right long]
    · rfl

theorem power_encode (dir : Directory program late) (input : Input) (n : Nat) :
    dir.power (dir.encode input) n = dir.encode (copies input n) := by
  rw [power_exact,iterate_encode]

theorem power_add (dir : Directory program late) (i : Fin (count program late)) (m n : Nat) :
    dir.power i (m+n) = dir.compose (dir.power i m) (dir.power i n) := by
  rw [power_exact,power_exact,power_exact,iterate_add]

theorem power_mul (dir : Directory program late) (i : Fin (count program late)) (m n : Nat) :
    dir.power i (m*n) = dir.power (dir.power i m) n := by
  induction n with
  | zero => rw [Nat.mul_zero,power_exact,power_exact,iterate,iterate]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm _ m,power_add,ih,power_exact _ _ (n+1),iterate,← power_exact]

/-- The power sequence of every action is constant from the given
    exponent onward precisely when that exponent is at least twice the age. -/
theorem power_stable_iff (dir : Directory program late) (n : Nat) :
    (∀ i, dir.power i n = dir.power i (n+1)) ↔ 2*t ≤ n := by
  constructor
  · intro stable
    have same := stable (shiftRank program late 1)
    rw [power_exact,power_exact,iterate_shift,iterate_shift,dir.shift_eq_iff,
      Nat.one_mul,Nat.one_mul] at same
    omega
  · intro large i
    by_cases inside : IsShift program late i
    · simp only [power,if_pos inside]
      apply (dir.shift_eq_iff _ _).mpr
      by_cases zero : i.val-minimumCount high t = 0
      · rw [zero,Nat.zero_mul,Nat.zero_mul]
      · have pos : 0 < i.val-minimumCount high t := by omega
        have low := Nat.le_mul_of_pos_left n pos
        have high := Nat.le_mul_of_pos_left (n+1) pos
        omega
    · simp only [power,if_neg inside,if_pos (by omega : 8 ≤ n),if_pos (by omega : 8 ≤ n+1)]

theorem power_cap (dir : Directory program late) (i : Fin (count program late)) (n : Nat) :
    dir.power i n = dir.power i (min n (2*t)) := by
  induction n with
  | zero => rw [Nat.min_eq_left (Nat.zero_le _)]
  | succ n ih =>
    by_cases before : n < 2*t
    · rw [Nat.min_eq_left (by omega : n+1 ≤ 2*t)]
    · have same := (dir.power_stable_iff n).mpr (by omega) i
      rw [← same,ih,Nat.min_eq_right (by omega : 2*t ≤ n),Nat.min_eq_right (by omega : 2*t ≤ n+1)]

/-- Skip a shared doubling chain without even constructing its full
    multiplicity. The integer exponentiation produces at most O(log t) bits. -/
def doubleFast (dir : Directory program late) (i : Fin (count program late)) (e : Nat) :
    Fin (count program late) :=
  dir.power i (2^(min e ((2*t).log2+1)))

theorem doubleFast_exact (dir : Directory program late) (i : Fin (count program late)) (e : Nat) :
    dir.doubleFast i e = dir.power i (2^e) := by
  unfold doubleFast
  by_cases before : e ≤ (2*t).log2+1
  · rw [Nat.min_eq_left before]
  · have bound : 2*t < 2^e := (Nat.log2_lt (by omega : 2*t ≠ 0)).mp (by omega)
    have cutoff : 2*t < 2^((2*t).log2+1) := Nat.lt_log2_self
    rw [Nat.min_eq_right (by omega : (2*t).log2+1 ≤ e),power_cap,dir.power_cap i (2^e),
      Nat.min_eq_right (Nat.le_of_lt cutoff),Nat.min_eq_right (Nat.le_of_lt bound)]

/-- Replacement preserves the exact output rank for every environment,
    so later graph nodes can continue sharing it. -/
theorem doubleFast_eval (dir : Directory program late) (i : Fin (count program late)) (e : Nat)
    (env : SharedProgram.Env dir.Value Γ) :
    (ActionProgram.double high t e).eval dir.interpret (.cons (s := .action) i env) =
      dir.doubleFast i e := by
  rw [doubleFast_exact]
  induction e generalizing i Γ with
  | zero =>
    rw [Nat.pow_zero,power_exact,iterate,iterate]
    change i = dir.compose i (shiftRank program late 0)
    apply dir.extensional
    intro code
    rw [compose_exact,shift_exact]
    rfl
  | succ e ih =>
    change (ActionProgram.double high t e).eval dir.interpret
        (.cons (s := .action) (dir.compose i i) (.cons (s := .action) i env)) = _
    have once : dir.power i 1 = i := by
      rw [power_exact,iterate,iterate]
      apply dir.extensional
      intro code
      rw [compose_exact,shift_exact]
      rfl
    have twice : dir.power i 2 = dir.compose i i := by rw [show 2 = 1+1 from rfl,power_add,once]
    rw [ih,Nat.pow_succ,Nat.mul_comm,power_mul,twice]

end Directory
end CVLab.FrontSixth.History.ActionRank
