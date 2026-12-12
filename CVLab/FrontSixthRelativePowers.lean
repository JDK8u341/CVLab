import CVLab.FrontSixthRelativeUniversal
import CVLab.FrontSixthAllAgesSharp

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal

open FrontFifth.History (phaseOf)

private theorem add_copies (a : Input) (m n : Nat) :
    power (compile a) (m+n) = append (power (compile a) m) (power (compile a) n) := by
  rw [← compile_power,copies_add,compile_append,compile_power,compile_power]

/-- Once the last dead cell of the first copy has at least seven cells
    after it, any preceding action can be dropped at the relative cut. -/
theorem append_power_of_extra (a : Input) (dead : finalLive a < FrontStream.span a)
    (n : Nat) (enough : extra (FrontStream.span a) (finalLive a)+1 ≤ n) :
    ∀ x, append x (power (compile a) n) = power (compile a) n := by
  intro x
  cases n with
  | zero => omega
  | succ s =>
    rw [← compile_power,compile,← ordinal_restore x,append_ordinal,exact]
    intro rule t q late code
    change ((restore x).append (encode (copies a (s+1)))).apply q late code =
      (encode (copies a (s+1))).apply q late code
    rw [Word.apply_append,apply_encode,apply_encode]
    exact forget_prefix q late a dead s (by omega) _ _

/-- An arbitrary number of earlier copies may be removed. The physical
    span of the original input is not part of relative equality. -/
theorem power_stable (a : Input) (dead : finalLive a < FrontStream.span a)
    (m n : Nat) (enough : extra (FrontStream.span a) (finalLive a)+1 ≤ m) (le : m ≤ n) :
    power (compile a) n = power (compile a) m := by
  rw [← Nat.sub_add_cancel le,add_copies,append_power_of_extra a dead m enough]

theorem power_extra (a : Input) (dead : finalLive a < FrontStream.span a)
    (n : Nat) (enough : extra (FrontStream.span a) (finalLive a)+1 ≤ n) :
    power (compile a) n =
      power (compile a) (extra (FrontStream.span a) (finalLive a)+1) :=
  power_stable a dead _ n (Nat.le_refl _) enough

theorem append_power_eight (a : Input) (dead : finalLive a < FrontStream.span a) :
    ∀ x, append x (power (compile a) 8) = power (compile a) 8 :=
  append_power_of_extra a dead 8 (Nat.succ_le_succ (extra_small (by omega) _))

theorem power_eight (a : Input) (dead : finalLive a < FrontStream.span a)
    (n : Nat) (large : 8 ≤ n) : power (compile a) n = power (compile a) 8 :=
  power_stable a dead 8 n (Nat.succ_le_succ (extra_small (by omega) _)) large

private theorem same_powers (a : Input) (m n : Nat)
    (eq : power (compile a) m = power (compile a) n) :
    Equiv ((encode a).power m) ((encode a).power n) := by
  rw [compile,power_ordinal,power_ordinal,exact] at eq
  exact eq

private theorem cut_equal (a b : Word) (eq : Equiv a b) (q : BlockProgram high t)
    (late : 60 ≤ t) (code : CompactCode high t) (bit : Bool) :
    (a.cut q late code bit).2 = (b.cut q late code bit).2 := by
  rw [Word.cut,Word.cut,eq.apply]

private theorem distinguish (q : BlockProgram true t) (late : 60 ≤ t)
    (phase : phaseOf t = 1) (code : CompactCode true t)
    (same : Equiv ((encode deadUnit).power 7) ((encode deadUnit).power 8)) : False := by
  have eq := cut_equal _ _ same q late (q.advance late code (prior t)) false
  obtain ⟨lit,dark⟩ := seven_eight q late phase code false
  exact Bool.noConfusion (lit.symm.trans (eq.trans dark))

/-- HighLife age 61 supplies a physical witness that seven copies
    do not suffice uniformly, even after forgetting absolute width. -/
theorem dead_seven_ne_eight :
    power (compile deadUnit) 7 ≠ power (compile deadUnit) 8 := by
  intro eq
  let q := BlockProgram.prepare (t := 61) (Compiled.prepare true (phaseOf 61))
  exact distinguish q (by decide) (by decide) (.inl ⟨0,by decide⟩) (same_powers deadUnit 7 8 eq)

private theorem live_last (a : Input) (live : finalLive a = FrontStream.span a) (n : Nat) :
    finalLive (copies a n) = FrontStream.span (copies a n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,finalLive_append,if_pos ih,span_append,ih,live]

/-- Arbitrarily late ages recover the untruncated live length. Hence a
    positive all-live input generates infinitely many relative actions. -/
theorem live_power_eq (a : Input) (live : finalLive a = FrontStream.span a)
    (positive : 0 < FrontStream.span a) (m n : Nat) :
    power (compile a) m = power (compile a) n ↔ m = n := by
  refine ⟨?_,fun h => congrArg _ h⟩
  rw [← compile_power,← compile_power,compile,compile,exact]
  intro same
  have eq := Same.last same (encode (copies a m)).valid (encode (copies a n)).valid
  rw [form_encode,form_encode,analyze_last,analyze_last,live_last a live,live_last a live,
    copies_width,copies_width] at eq
  exact Nat.eq_of_mul_eq_mul_right positive eq

/-- Three bisections locate a boundary between unequal and equal values
    on the interval from 0 to 8. Only the evaluated branch is needed. -/
private def boundary (f : Nat → Nat) (target : Nat) : Nat :=
  let i := if f 4 = target then 0 else 4
  let j := if f (i+2) = target then i else i+2
  if f (j+1) = target then j+1 else j+2

private theorem boundary_spec (f : Nat → Nat) (ne : f 0 ≠ f 8) :
    let k := boundary f (f 8)
    1 ≤ k ∧ k ≤ 8 ∧ f k = f 8 ∧ f (k-1) ≠ f 8 := by
  simp only [boundary]
  split <;> split <;> split <;> simp_all

/-- For an input with a dead cell, this is the first exponent at which
    the action agrees with the eighth power. See powerCutoff for arbitrary codes. -/
def firstStable (x : Nat) : Nat := boundary (power x) (power x 8)

private theorem positive_ne (a : Input) (pos : 0 < FrontStream.span a) :
    power (compile a) 0 ≠ power (compile a) 8 := by
  intro eq
  rw [← compile_power,← compile_power,compile,compile,exact] at eq
  have opened : Open.IsOpen (encode (copies a 0)).width (encode (copies a 0)).form := by
    rw [form_encode]
    rfl
  have widths := congrArg Word.width (rigid eq opened)
  change FrontStream.span (copies a 0) = FrontStream.span (copies a 8) at widths
  rw [copies_width,copies_width] at widths
  omega

private theorem stable_from (a : Input) (dead : finalLive a < FrontStream.span a)
    (eq : power (compile a) m = power (compile a) 8) (le : m ≤ n) :
    power (compile a) n = power (compile a) 8 := by
  rw [← Nat.sub_add_cancel le,add_copies,eq,append_power_eight a dead]

theorem firstStable_iff (a : Input) (dead : finalLive a < FrontStream.span a) (n : Nat) :
    power (compile a) n = power (compile a) 8 ↔ firstStable (compile a) ≤ n := by
  obtain ⟨_,_,atK,before⟩ := boundary_spec (power (compile a)) (positive_ne a (by omega))
  unfold firstStable
  exact ⟨fun eq => Nat.le_of_not_lt fun lt => before (stable_from a dead eq (by omega)),
    stable_from a dead atK⟩

theorem firstStable_le_extra (a : Input) (dead : finalLive a < FrontStream.span a) :
    1 ≤ firstStable (compile a) ∧
      firstStable (compile a) ≤ extra (FrontStream.span a) (finalLive a)+1 := by
  refine ⟨(boundary_spec _ (positive_ne a (by omega))).1,(firstStable_iff a dead _).mp ?_⟩
  exact (power_extra a dead 8 (Nat.succ_le_succ (extra_small (by omega) _))).symm

private theorem separate_before (a : Input) (dead : finalLive a < FrontStream.span a)
    (lt : m < n) (early : m < firstStable (compile a)) :
    power (compile a) m ≠ power (compile a) n := by
  intro eq
  let d := firstStable (compile a)-1-m
  have shifted := congrArg (append (power (compile a) d)) eq
  rw [← add_copies,← add_copies] at shifted
  have stable := (firstStable_iff a dead (d+n)).mpr (by unfold d; omega)
  have impossible := (firstStable_iff a dead (d+m)).mp (shifted.trans stable)
  unfold d at impossible
  omega

/-- Every power before the first stable one is distinct. A collision
    earlier in the sequence would translate to a collision across the boundary. -/
theorem mixed_power_eq (a : Input) (dead : finalLive a < FrontStream.span a) (m n : Nat) :
    power (compile a) m = power (compile a) n ↔
      min m (firstStable (compile a)) = min n (firstStable (compile a)) := by
  constructor
  · intro eq
    by_cases left : m < n ∧ m < firstStable (compile a)
    · exact False.elim (separate_before a dead left.1 left.2 eq)
    by_cases right : n < m ∧ n < firstStable (compile a)
    · exact False.elim (separate_before a dead right.1 right.2 eq.symm)
    omega
  · intro eq
    by_cases same : m = n
    · rw [same]
    exact ((firstStable_iff a dead m).mpr (by omega)).trans
      ((firstStable_iff a dead n).mpr (by omega)).symm

/-- The first stable power is also the first one that erases all prefixes. -/
theorem append_power_iff (a : Input) (dead : finalLive a < FrontStream.span a) (n : Nat) :
    (∀ x, append x (power (compile a) n) = power (compile a) n) ↔
      firstStable (compile a) ≤ n := by
  constructor
  · intro all
    have step := all (power (compile a) 1)
    rw [← add_copies,mixed_power_eq a dead] at step
    omega
  · intro ready
    rw [(firstStable_iff a dead n).mpr ready]
    exact append_power_eight a dead

theorem dead_firstStable : firstStable (compile deadUnit) = 8 := by
  have sharp := mt (firstStable_iff deadUnit (by decide) 7).mpr dead_seven_ne_eight
  have upper := (firstStable_le_extra deadUnit (by decide)).2
  change firstStable (compile deadUnit) ≤ 8 at upper
  omega

/-- The dead singleton generates exactly nine relative actions,
    including the empty power. -/
theorem dead_power_eq (m n : Nat) :
    power (compile deadUnit) m = power (compile deadUnit) n ↔ min m 8 = min n 8 := by
  rw [mixed_power_eq deadUnit (by decide),dead_firstStable]

theorem empty_power_eq (a : Input) (empty : FrontStream.span a = 0) (m n : Nat) :
    power (compile a) m = power (compile a) n := by
  have live : finalLive a = FrontStream.span a := by have := finalLive_le a; omega
  rw [← compile_power,← compile_power,compile,compile,exact]
  intro rule t q late code
  change (encode (copies a m)).apply q late code = (encode (copies a n)).apply q late code
  rw [apply_encode,apply_encode,← compact_exact,← compact_exact]
  simp only [compactCopies,live,empty,Nat.mul_zero,if_true]

/-- For an arbitrary ordinal, none means no power repeats. Otherwise
    the returned exponent is the exact beginning of the constant tail.
    The eighth power is computed just once. -/
def powerCutoff (x : Nat) : Option Nat :=
  let y := power x 8
  if power x 0 = y then some 0
  else if power x 9 = y then some (boundary (power x) y) else none

theorem cutoff_empty (a : Input) (empty : FrontStream.span a = 0) :
    powerCutoff (compile a) = some 0 := by
  simp only [powerCutoff,if_pos (empty_power_eq a empty 0 8)]

theorem cutoff_live (a : Input) (live : finalLive a = FrontStream.span a)
    (positive : 0 < FrontStream.span a) : powerCutoff (compile a) = none := by
  simp only [powerCutoff,live_power_eq a live positive]
  rfl

theorem cutoff_mixed (a : Input) (dead : finalLive a < FrontStream.span a) :
    powerCutoff (compile a) = some (firstStable (compile a)) := by
  simp only [powerCutoff,if_neg (positive_ne a (by omega)),if_pos (power_eight a dead 9 (by decide))]
  rfl

private theorem origin (x : Nat) : ∃ a : Input, compile a = x := by
  refine ⟨(restore x).replay,Eq.trans ?_ (ordinal_restore x)⟩
  rw [compile,exact]
  intro rule t q late code
  change (encode (restore x).replay).apply q late code = (restore x).apply q late code
  rw [apply_encode,Word.apply_replay]

/-- Complete equality criterion for powers of any one ordinal, without
    requiring either the original word or its width. -/
theorem power_eq_iff (x m n : Nat) :
    power x m = power x n ↔
      match powerCutoff x with
      | none => m = n
      | some k => min m k = min n k := by
  obtain ⟨a,rfl⟩ := origin x
  by_cases empty : FrontStream.span a = 0
  · rw [cutoff_empty a empty]
    exact iff_of_true (empty_power_eq a empty _ _) (by simp)
  rcases Nat.eq_or_lt_of_le (finalLive_le a) with live | dead
  · rw [cutoff_live a live (by omega)]
    exact live_power_eq a live (by omega) _ _
  · rw [cutoff_mixed a dead]
    exact mixed_power_eq a dead _ _

private theorem single_dead (a : Input) (dead : finalLive a < FrontStream.span a)
    (unit : FrontStream.span a = 1) : compile a = compile deadUnit := by
  rw [compile,compile,exact,← name_eq]
  change name (encode a) = .tip 0 0 0
  rw [name,form_encode]
  change keyAt (FrontStream.span a) (analyze a) = _
  have ok := analyze_valid a
  have last := analyze_last a
  generalize analyze a = f at ok last ⊢
  cases f with
  | run => simp only [Form.Valid,Form.last] at ok last; omega
  | tip m s =>
    have := s.2.isLt
    simp only [Form.Valid] at ok
    simp only [keyAt,Key.tip.injEq]
    omega
  | reset => unfold Form.Valid at ok; omega

/-- At width two or greater four extra copies suffice. A nonempty dead
    input of width one necessarily denotes the dead singleton, even if
    its block list contains arbitrary zero-length entries. -/
theorem cutoff_range (found : powerCutoff x = some k) :
    k ≤ 5 ∨ (k = 8 ∧ x = compile deadUnit) := by
  obtain ⟨a,rfl⟩ := origin x
  by_cases empty : FrontStream.span a = 0
  · rw [cutoff_empty a empty] at found
    exact .inl (Option.some.inj found ▸ (by decide : 0 ≤ 5))
  rcases Nat.eq_or_lt_of_le (finalLive_le a) with live | dead
  · rw [cutoff_live a live (by omega)] at found
    contradiction
  · rw [cutoff_mixed a dead] at found
    rw [← Option.some.inj found]
    by_cases unit : FrontStream.span a = 1
    · have eq := single_dead a dead unit
      exact .inr ⟨(congrArg firstStable eq).trans dead_firstStable,eq⟩
    · have upper : extra (FrontStream.span a) (finalLive a) ≤ 4 :=
        (extra_iff (by omega) _ _).mpr (by omega)
      exact .inl (Nat.le_trans (firstStable_le_extra a dead).2 (Nat.succ_le_succ upper))

theorem cutoff_le (found : powerCutoff x = some k) : k ≤ 8 := by
  have := cutoff_range found
  omega

theorem cutoff_eight_iff (x : Nat) : powerCutoff x = some 8 ↔ x = compile deadUnit := by
  refine ⟨fun h => ((cutoff_range h).resolve_left (by decide)).2,?_⟩
  rintro rfl
  rw [cutoff_mixed deadUnit (by decide),dead_firstStable]

/-- The cutoff is exactly the least exponent equal to its successor. -/
theorem cutoff_iff (x k : Nat) : powerCutoff x = some k ↔
    ∀ n, power x n = power x (n+1) ↔ k ≤ n := by
  simp only [power_eq_iff]
  cases powerCutoff x with
  | none =>
    apply iff_of_false (by simp)
    intro h
    have := (h k).mpr (Nat.le_refl _)
    omega
  | some i =>
    simp only [Option.some.injEq]
    constructor
    · intro eq n
      omega
    · intro bound
      have := bound i
      have := bound k
      omega

/-- A preceding power that is still open cannot coincide with its
    successor, since open actions determine their width. -/
private theorem witness (a : Input) (j : Nat) (dead : finalLive a < FrontStream.span a)
    (bound : extra (FrontStream.span a) (finalLive a) ≤ j)
    (opened : Open.IsOpen (FrontStream.span (copies a j)) (analyze (copies a j))) :
    powerCutoff (compile a) = some (j+1) := by
  have lower : j < firstStable (compile a) := by
    apply Nat.lt_of_not_ge
    intro small
    have eq := ((cutoff_iff _ _).mp (cutoff_mixed a dead) j).mpr small
    rw [← compile_power,← compile_power,compile,compile,exact] at eq
    have op : Open.IsOpen (encode (copies a j)).width (encode (copies a j)).form := by
      rw [form_encode]
      exact opened
    have widths := congrArg Word.width (rigid eq op)
    change FrontStream.span (copies a j) = FrontStream.span (copies a (j+1)) at widths
    rw [copies_width,copies_width,Nat.succ_mul] at widths
    omega
  have upper := (firstStable_le_extra a dead).2
  rw [cutoff_mixed a dead,show firstStable (compile a) = j+1 by omega]

/-- Examples indexed by the desired finite cutoff. Only the entries
    for 0 through 5 and 8 are used. -/
def cutoffWitness : Nat → Input
  | 0 => []
  | 1 => [⟨false,1⟩,⟨true,7⟩]
  | 2 => [⟨false,1⟩,⟨true,3⟩]
  | 3 => [⟨false,1⟩,⟨true,2⟩]
  | 4 => [⟨false,1⟩,⟨true,1⟩]
  | 5 => [⟨true,1⟩,⟨false,1⟩]
  | _ => deadUnit

theorem cutoffWitness_spec (possible : k ≤ 5 ∨ k = 8) :
    powerCutoff (compile (cutoffWitness k)) = some k := by
  rcases possible with small | rfl
  · cases k with
    | zero => exact cutoff_empty [] rfl
    | succ j =>
      have table : ∀ i : Fin 5,
          let a := cutoffWitness (i.val+1)
          finalLive a < FrontStream.span a ∧ extra (FrontStream.span a) (finalLive a) ≤ i.val ∧
          Open.IsOpen (FrontStream.span (copies a i.val)) (analyze (copies a i.val)) := by
        decide +kernel
      obtain ⟨dead,bound,op⟩ := table ⟨j,by omega⟩
      exact witness _ j dead bound op
  · exact (cutoff_eight_iff _).mpr rfl

/-- These are precisely the reachable finite cutoffs. The only other
    possibility is an infinite injective sequence, e.g. a live singleton. -/
theorem cutoff_possible (k : Nat) : (∃ x, powerCutoff x = some k) ↔ k ≤ 5 ∨ k = 8 := by
  constructor
  · rintro ⟨x,found⟩
    exact (cutoff_range found).imp_right And.left
  · exact fun possible => ⟨_,cutoffWitness_spec possible⟩

theorem cutoff_none : powerCutoff (compile [⟨true,1⟩]) = none :=
  cutoff_live _ rfl (by decide)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal
