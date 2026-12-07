import CVLab.SortedRanks
import CVLab.PeriodicLifeBands

namespace CVLab.PeriodicColumns

private def coordinateLE (a b : Int) : Bool := decide (a ≤ b)

/-- The coordinate ordering retains repeated endpoints. -/
abbrev LifeEndpointIndex (edges : List Int) := MonotoneSearch.SortedRanks coordinateLE edges

def LifeEndpointIndex.prepare (edges : List Int) : LifeEndpointIndex edges :=
  MonotoneSearch.SortedRanks.prepare coordinateLE edges
    (by simp [coordinateLE]; exact fun _ _ _ => Int.le_trans)
    (by simp [coordinateLE]; exact Int.le_total)

def LifeEndpointIndex.rank (index : LifeEndpointIndex edges) (x : Int) : MonotoneSearch.Result :=
  MonotoneSearch.SortedRanks.rank index x

theorem LifeEndpointIndex.rank_exact (index : LifeEndpointIndex edges) (x : Int) :
    (index.rank x).index = edges.countP (fun e => decide (e ≤ x)) :=
  MonotoneSearch.SortedRanks.rank_exact index x

theorem LifeEndpointIndex.rank_comparisons (index : LifeEndpointIndex edges) (x : Int) :
    (index.rank x).comparisons ≤ index.entries.size.log2+1 :=
  MonotoneSearch.SortedRanks.rank_comparisons index x

/-- Odd multiplicity in an inclusive signed interval, with actual comparisons. -/
def LifeEndpointIndex.readRange (index : LifeEndpointIndex edges) (lo hi : Int) : Bool × Nat :=
  index.oddBetween (lo-1) hi

theorem LifeEndpointIndex.readRange_exact (index : LifeEndpointIndex edges) (lo hi : Int)
    (ordered : lo ≤ hi) :
    (index.readRange lo hi).1 = decide (edges.countP (fun e => decide (lo ≤ e ∧ e ≤ hi)) % 2 = 1) := by
  rw [readRange,index.oddBetween_exact _ _ (by simp [coordinateLE]; omega)]
  apply congrArg (fun n : Nat => decide (n%2 = 1))
  apply List.countP_congr
  intro e _
  simp only [coordinateLE,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  omega

theorem LifeEndpointIndex.readRange_comparisons (index : LifeEndpointIndex edges) (lo hi : Int) :
    (index.readRange lo hi).2 ≤ 2*(index.entries.size.log2+1) :=
  index.oddBetween_comparisons _ _

private theorem readLifeBlock_all_ones (k : Nat) (d : Int) :
    readLifeBlock (2^k-1) d = decide (0 ≤ d ∧ d ≤ ((2^k-1 : Nat) : Int)) := by
  apply Bool.eq_iff_iff.mpr
  by_cases above : 0 ≤ d
  · simp only [readLifeBlock,if_pos above,above,true_and,if_true,decide_eq_true_eq,
      Nat.and_two_pow_sub_one_eq_mod]
    constructor
    · intro same
      have within := Nat.mod_lt d.toNat (Nat.two_pow_pos k)
      rw [same] at within
      have pos := Nat.two_pow_pos k
      omega
    · intro within
      apply Nat.mod_eq_of_lt
      have pos := Nat.two_pow_pos k
      omega
  · simp [readLifeBlock,above]

private theorem readLifeBlock_add_power (mask k : Nat) (d : Int) :
    readLifeBlock (mask+2^k) d = Bool.xor (readLifeBlock mask d) (readLifeBlock mask (d-(2^k : Nat))) := by
  rw [readLifeBlock_exact,← lifeBlockPower_one_exact,← lifeBlockPower_add,lifeBlockPower_two,
    Nat.mul_one,lifeBlockPower_one_exact,← readLifeBlock_exact]
  exact Bool.xor_comm _ _

private theorem countP_parity_xor (edges : List Int) (p q : Int → Bool) :
    decide (edges.countP (fun e => Bool.xor (p e) (q e)) % 2 = 1) =
      Bool.xor (decide (edges.countP p % 2 = 1)) (decide (edges.countP q % 2 = 1)) := by
  induction edges with
  | nil => rfl
  | cons edge tail ih =>
    have toggle (n : Nat) : decide ((n+1)%2 = 1) = !decide (n%2 = 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
      omega
    cases a : p edge <;> cases b : q edge <;>
      simp only [List.countP_cons,a,b,Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,if_true,if_false,Nat.add_zero,toggle,ih] <;>
      generalize decide (tail.countP p % 2 = 1) = x <;>
      generalize decide (tail.countP q % 2 = 1) = y <;>
      revert x y <;> decide +kernel

/-- A contiguous offset range, or two translated uses of one smaller
plan. Only one copy of the smaller plan is stored. -/
inductive LifeMaskPlan where
  | range (width : Nat)
  | shiftXor (offset : Nat) (lower : LifeMaskPlan)

private theorem nonFlat_ne_zero {mask : Nat} (h : mask+1 ≠ 2^(mask+1).log2) : mask ≠ 0 := by
  intro zero
  subst mask
  apply h
  change (2^0 : Nat) = 2^(2^0 : Nat).log2
  rw [Nat.log2_two_pow]

def LifeMaskPlan.compile (mask : Nat) : LifeMaskPlan :=
  if mask+1 = 2^(mask+1).log2 then .range mask else
    let top := 2^mask.log2
    .shiftXor top (compile (mask-top))
termination_by mask
decreasing_by
  exact Nat.sub_lt (Nat.pos_of_ne_zero (nonFlat_ne_zero ‹_›)) (Nat.two_pow_pos _)

/-- Number of times a read calls the indexed range operation. -/
def LifeMaskPlan.rangeCalls : LifeMaskPlan → Nat
  | .range _ => 1
  | .shiftXor _ lower => 2*lower.rangeCalls

def LifeMaskPlan.shiftCount : LifeMaskPlan → Nat
  | .range _ => 0
  | .shiftXor _ lower => lower.shiftCount+1

theorem LifeMaskPlan.rangeCalls_exact (plan : LifeMaskPlan) :
    plan.rangeCalls = 2^plan.shiftCount := by
  induction plan with
  | range => rfl
  | shiftXor _ _ ih => simp [rangeCalls,shiftCount,ih,Nat.pow_succ,Nat.mul_comm]

theorem LifeMaskPlan.compile_shiftCount (mask : Nat) :
    (compile mask).shiftCount ≤ (mask+1).log2 := by
  induction mask using Nat.strongRecOn with
  | ind mask ih =>
    rw [compile]
    by_cases flat : mask+1 = 2^(mask+1).log2
    · rw [if_pos flat,shiftCount]
      exact Nat.zero_le _
    · rw [if_neg flat,shiftCount]
      let top := 2^mask.log2
      have nonzero := nonFlat_ne_zero flat
      have topLe : top ≤ mask := Nat.log2_self_le nonzero
      have topLt : mask < top+top := by
        simpa only [top,Nat.pow_succ,Nat.mul_two] using Nat.lt_log2_self (n := mask)
      have strict : mask-top+1 < top := by
        apply Nat.lt_of_le_of_ne (by omega)
        intro equal
        have power : mask+1 = 2^(mask.log2+1) := by
          rw [Nat.pow_succ,Nat.mul_two]
          change mask+1 = top+top
          omega
        exact flat (by rw [power,Nat.log2_two_pow])
      have lower := Nat.sub_lt (Nat.pos_of_ne_zero nonzero) (Nat.two_pow_pos mask.log2)
      have prior := ih (mask-top) lower
      have lowerLog : (mask-top+1).log2 < mask.log2 :=
        (Nat.log2_lt (by omega : mask-top+1 ≠ 0)).mpr strict
      have maskLog : mask.log2 ≤ (mask+1).log2 :=
        (Nat.le_log2 (by omega : mask+1 ≠ 0)).mpr (by change top ≤ mask+1; omega)
      change (compile (mask-top)).shiftCount+1 ≤ (mask+1).log2
      omega

def LifeMaskPlan.queryWith (readRange : Int → Int → Bool × Nat) : LifeMaskPlan → Int → Bool × Nat
  | .range width, j => readRange (j-width) j
  | .shiftXor delta lower, j =>
    let first := lower.queryWith readRange j
    let second := lower.queryWith readRange (j-delta)
    (Bool.xor first.1 second.1,first.2+second.2)

theorem LifeMaskPlan.queryWith_comparisons (readRange : Int → Int → Bool × Nat) (budget : Nat)
    (bounded : ∀ lo hi, (readRange lo hi).2 ≤ budget) (plan : LifeMaskPlan) (j : Int) :
    (plan.queryWith readRange j).2 ≤ plan.rangeCalls*budget := by
  induction plan generalizing j with
  | range width => simpa [queryWith,rangeCalls] using bounded (j-width) j
  | shiftXor delta lower ih =>
    simpa only [queryWith,rangeCalls,Nat.mul_assoc,Nat.two_mul,Nat.add_mul] using
      Nat.add_le_add (ih j) (ih (j-delta))

/-- The same clock plan can read any certified range parity oracle. -/
theorem LifeMaskPlan.queryWith_exact (edges : List Int) (readRange : Int → Int → Bool × Nat)
    (readExact : ∀ lo hi, lo ≤ hi → (readRange lo hi).1 =
      decide (edges.countP (fun e => decide (lo ≤ e ∧ e ≤ hi))%2 = 1)) (mask : Nat) (j : Int) :
    ((compile mask).queryWith readRange j).1 =
      decide (edges.countP (fun e => readLifeBlock mask (j-e))%2 = 1) := by
  induction mask using Nat.strongRecOn generalizing j with
  | ind mask ih =>
    rw [compile]
    by_cases flat : mask+1 = 2^(mask+1).log2
    · rw [if_pos flat,queryWith,readExact _ _ (by omega)]
      apply congrArg (fun n : Nat => decide (n%2 = 1))
      apply List.countP_congr
      intro e _
      let k := (mask+1).log2
      have width : mask = 2^k-1 := by dsimp [k]; omega
      rw [width,readLifeBlock_all_ones]
      simp only [decide_eq_true_eq]
      omega
    · rw [if_neg flat,queryWith]
      let top := 2^mask.log2
      have nonzero := nonFlat_ne_zero flat
      have lower : mask-top < mask := Nat.sub_lt (Nat.pos_of_ne_zero nonzero) (Nat.two_pow_pos _)
      have split : mask-top+top = mask := Nat.sub_add_cancel (Nat.log2_self_le nonzero)
      change Bool.xor (((compile (mask-top)).queryWith readRange j).1)
        (((compile (mask-top)).queryWith readRange (j-top)).1) = _
      rw [ih _ lower,ih _ lower,← countP_parity_xor]
      apply congrArg (fun n : Nat => decide (n%2 = 1))
      apply List.countP_congr
      intro e _
      have expanded := readLifeBlock_add_power (mask-top) mask.log2 (j-e)
      change readLifeBlock (mask-top+top) (j-e) = _ at expanded
      rw [split,show j-e-(top : Int) = j-top-e by omega] at expanded
      rw [expanded]

/-- Evaluate a plan when the range oracle does not return a work counter. -/
def LifeMaskPlan.evalWith (readRange : Int → Int → Bool) : LifeMaskPlan → Int → Bool
  | .range width,j => readRange (j-width) j
  | .shiftXor delta lower,j => Bool.xor (lower.evalWith readRange j) (lower.evalWith readRange (j-delta))

private theorem LifeMaskPlan.evalWith_eq (readRange : Int → Int → Bool) (plan : LifeMaskPlan) (j : Int) :
    plan.evalWith readRange j = (plan.queryWith (fun lo hi => (readRange lo hi,0)) j).1 := by
  induction plan generalizing j with
  | range => rfl
  | shiftXor _ _ ih => simp only [evalWith,queryWith,ih]

theorem LifeMaskPlan.evalWith_exact (edges : List Int) (readRange : Int → Int → Bool)
    (readExact : ∀ lo hi, lo ≤ hi → readRange lo hi =
      decide (edges.countP (fun e => decide (lo ≤ e ∧ e ≤ hi))%2 = 1)) (mask : Nat) (j : Int) :
    (compile mask).evalWith readRange j = decide (edges.countP (fun e => readLifeBlock mask (j-e))%2 = 1) := by
  rw [evalWith_eq,queryWith_exact edges _ readExact]

def LifeMaskPlan.query (index : LifeEndpointIndex edges) (plan : LifeMaskPlan) (j : Int) : Bool × Nat :=
  plan.queryWith index.readRange j

theorem LifeMaskPlan.query_comparisons (index : LifeEndpointIndex edges) (plan : LifeMaskPlan) (j : Int) :
    (plan.query index j).2 ≤ plan.rangeCalls * (2*(index.entries.size.log2+1)) :=
  plan.queryWith_comparisons index.readRange _ index.readRange_comparisons j

theorem LifeMaskPlan.query_exact (index : LifeEndpointIndex edges) (mask : Nat) (j : Int) :
    ((compile mask).query index j).1 =
      decide (edges.countP (fun e => readLifeBlock mask (j-e)) % 2 = 1) :=
  queryWith_exact edges index.readRange index.readRange_exact mask j

/-- At a fixed block clock, retain the chosen evaluator for reuse by
many coordinates. The sorted endpoints stay in the shared seed index. -/
inductive LifeBandClock : Nat → Type where
  | initial : LifeBandClock 0
  | scan (mask : Nat) : LifeBandClock (mask+1)
  | indexed (mask : Nat) (plan : LifeMaskPlan) (compiled : plan = LifeMaskPlan.compile mask) :
      LifeBandClock (mask+1)

/-- The range plan is kept when its proven comparison budget fits
within the number of endpoints. Other clocks use the linear reader. -/
def LifeBandClock.prepare (index : LifeEndpointIndex edges) : (q : Nat) → LifeBandClock q
  | 0 => .initial
  | mask+1 =>
    let plan := LifeMaskPlan.compile mask
    if plan.rangeCalls*(2*(index.entries.size.log2+1)) ≤ index.entries.size then
      .indexed mask plan rfl
    else .scan mask

/-- The second component counts rank comparisons or, in scan mode,
the number of endpoint predicates evaluated. -/
def LifeBandClock.query (seed : LifeBandSeed) (index : LifeEndpointIndex seed.edges) :
    {q : Nat} → LifeBandClock q → Int → Bool × Nat
  | _, .initial, j =>
    let count := index.rank j
    (Bool.xor seed.background (decide (count.index%2 = 1)),count.comparisons)
  | _, .scan mask, j => (seed.read (mask+1) j,index.entries.size)
  | _, .indexed _ plan _, j => plan.query index j

theorem LifeBandClock.query_exact (seed : LifeBandSeed) (index : LifeEndpointIndex seed.edges)
    (clock : LifeBandClock q) (j : Int) : (clock.query seed index j).1 = seed.read q j := by
  cases clock with
  | initial =>
    rw [seed.read_count]
    simp only [query,index.rank_exact,if_pos rfl]
    apply congrArg (Bool.xor seed.background)
    apply congrArg (fun n : Nat => decide (n%2 = 1))
    apply List.countP_congr
    intro e _
    change decide (e ≤ j) = true ↔ decide (0 ≤ j-e) = true
    simp only [decide_eq_true_eq]
    omega
  | scan => rfl
  | indexed mask plan compiled =>
    simp only [query,compiled,LifeMaskPlan.query_exact,seed.read_count,Nat.succ_ne_zero,if_false,
      Bool.false_xor,readLifeTransition]

theorem LifeBandClock.prepared_work (seed : LifeBandSeed) (index : LifeEndpointIndex seed.edges)
    (q : Nat) (j : Int) :
    ((prepare index q).query seed index j).2 ≤
      if q = 0 then index.entries.size.log2+1 else index.entries.size := by
  cases q with
  | zero => simpa [prepare,query] using index.rank_comparisons j
  | succ mask =>
    simp only [prepare,Nat.succ_ne_zero,if_false]
    split
    · rename_i budget
      exact Nat.le_trans (LifeMaskPlan.query_comparisons index _ j) budget
    · exact Nat.le_refl _

/-- A clocked program with a shared coordinate index and a compiled
reader for the current block clock. -/
structure IndexedLifeBandProgram where
  seed : LifeBandSeed
  endpoints : LifeEndpointIndex seed.edges
  age : Nat
  clock : LifeBandClock (age/2)

def IndexedLifeBandProgram.prepare (program : LifeBandProgram) : IndexedLifeBandProgram :=
  let index := LifeEndpointIndex.prepare program.seed.edges
  ⟨program.seed,index,program.age,LifeBandClock.prepare index (program.age/2)⟩

def IndexedLifeBandProgram.advance (program : IndexedLifeBandProgram) (time : Nat) : IndexedLifeBandProgram :=
  let age := program.age+time
  ⟨program.seed,program.endpoints,age,LifeBandClock.prepare program.endpoints (age/2)⟩

def IndexedLifeBandProgram.decode (program : IndexedLifeBandProgram) : Config :=
  uniformBlockPlane program.age (program.age%2 == 1)
    (fun j => (program.clock.query program.seed program.endpoints j).1)

theorem IndexedLifeBandProgram.decode_exact (program : IndexedLifeBandProgram) :
    program.decode = (LifeBandProgram.mk program.seed program.age).decode := by
  simp only [decode,LifeBandProgram.decode,LifeBandClock.query_exact]

theorem IndexedLifeBandProgram.prepare_exact (program : LifeBandProgram) :
    (prepare program).decode = program.decode := by
  rw [decode_exact]
  rfl

theorem IndexedLifeBandProgram.advance_exact (program : IndexedLifeBandProgram) (time : Nat) :
    (program.advance time).decode = evolve life time program.decode := by
  rw [decode_exact,decode_exact program]
  exact LifeBandProgram.advance_exact ⟨program.seed,program.age⟩ time

end CVLab.PeriodicColumns
