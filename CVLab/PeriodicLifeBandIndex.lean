import CVLab.MonotoneSearch
import CVLab.PeriodicLifeBands

namespace CVLab.PeriodicColumns

/-- Sorted endpoints, including repeated occurrences. An index can be
shared across clocks. The permutation records every original occurrence. -/
structure LifeEndpointIndex (edges : List Int) where
  entries : Array Int
  sorted : entries.toList.Pairwise (· ≤ ·)
  perm : entries.toList.Perm edges

def LifeEndpointIndex.prepare (edges : List Int) : LifeEndpointIndex edges :=
  let sorted := edges.mergeSort (fun a b => decide (a ≤ b))
  ⟨sorted.toArray,by
    simpa using (List.sorted_mergeSort (le := fun a b : Int => decide (a ≤ b))
      (by simp; exact fun _ _ _ => Int.le_trans) (by simp; exact Int.le_total) edges),
    by simpa using (List.mergeSort_perm edges (fun a b => decide (a ≤ b)))⟩

private def LifeEndpointIndex.above (index : LifeEndpointIndex edges) (x : Int) (i : Nat) : Bool :=
  (index.entries[i]?.map fun y => decide (x < y)).getD true

private theorem LifeEndpointIndex.above_at (index : LifeEndpointIndex edges) (x : Int) (i : Nat)
    (within : i < index.entries.size) : index.above x i = decide (x < index.entries[i]) := by
  simp [above,within]

private theorem LifeEndpointIndex.above_mono (index : LifeEndpointIndex edges) (x : Int) (i j : Nat)
    (forward : i ≤ j) (aboveI : index.above x i = true) : index.above x j = true := by
  by_cases jIn : j < index.entries.size
  · by_cases same : i = j
    · rwa [← same]
    · have iIn : i < index.entries.size := by omega
      rw [above_at _ _ _ iIn,decide_eq_true_eq] at aboveI
      rw [above_at _ _ _ jIn,decide_eq_true_eq]
      have order := List.pairwise_iff_getElem.mp index.sorted i j
        (by simpa using iIn) (by simpa using jIn) (by omega)
      exact Int.lt_of_lt_of_le aboveI (by simpa using order)
  · simp [above,Array.getElem?_eq_none (Nat.le_of_not_lt jIn)]

/-- Number of endpoints at or before `x`, with the comparisons actually
made by the search returned alongside it. -/
def LifeEndpointIndex.rank (index : LifeEndpointIndex edges) (x : Int) : MonotoneSearch.Result :=
  MonotoneSearch.search (index.above x) 0 index.entries.size

private theorem count_prefix {α : Type} (xs : List α) (p : α → Bool) (n : Nat) (fits : n ≤ xs.length)
    (left : ∀ i (h : i < xs.length), i < n → p xs[i] = true)
    (right : ∀ i (h : i < xs.length), n ≤ i → p xs[i] = false) : xs.countP p = n := by
  induction xs generalizing n with
  | nil => simp at fits; simp [fits]
  | cons a xs ih =>
    cases n with
    | zero =>
      rw [List.countP_eq_zero]
      intro y member
      obtain ⟨i,bound,rfl⟩ := List.mem_iff_getElem.mp member
      exact Bool.eq_false_iff.mp (right i bound (Nat.zero_le _))
    | succ m =>
      change m+1 ≤ xs.length+1 at fits
      have first : p a = true := left 0 (by simp) (by omega)
      rw [List.countP_cons,first,if_pos rfl,ih m (by omega)]
      · intro i bound earlier
        simpa using left (i+1) (by simpa using bound) (by omega)
      · intro i bound later
        simpa using right (i+1) (by simpa using bound) (by omega)

theorem LifeEndpointIndex.rank_exact (index : LifeEndpointIndex edges) (x : Int) :
    (index.rank x).index = edges.countP (fun e => decide (e ≤ x)) := by
  let p := fun e : Int => decide (e ≤ x)
  have split := MonotoneSearch.search_spec (index.above x) (index.above_mono x)
    0 index.entries.size (Nat.zero_le _)
  change _ ∧ (index.rank x).index ≤ index.entries.size ∧ _ at split
  have counted := count_prefix index.entries.toList p (index.rank x).index (by simpa using split.2.1)
    (fun i bound earlier => by
      have hit := split.2.2.1 i (Nat.zero_le _) earlier
      rw [above_at _ _ _ (by simpa using bound),decide_eq_false_iff_not] at hit
      simp [p,show index.entries[i]'(by simpa using bound) ≤ x by omega])
    (fun i bound later => by
      have hit := split.2.2.2 i later (by simpa using bound)
      rw [above_at _ _ _ (by simpa using bound),decide_eq_true_eq] at hit
      simp [p,show ¬ index.entries[i]'(by simpa using bound) ≤ x by omega])
  rw [← counted,List.countP_eq_length_filter,List.countP_eq_length_filter]
  exact (index.perm.filter p).length_eq

theorem LifeEndpointIndex.rank_comparisons (index : LifeEndpointIndex edges) (x : Int) :
    (index.rank x).comparisons ≤ index.entries.size.log2+1 := by
  apply MonotoneSearch.comparison_bound
  by_cases empty : index.entries.size = 0
  · simp [empty]
  · simpa using (Nat.log2_lt empty).mp (Nat.lt_succ_self _)

/-- Odd multiplicity in an inclusive signed interval, with the number
of comparisons used by the two rank searches. -/
def LifeEndpointIndex.readRange (index : LifeEndpointIndex edges) (lo hi : Int) : Bool × Nat :=
  let before := index.rank (lo-1)
  let through := index.rank hi
  (decide ((through.index-before.index) % 2 = 1),before.comparisons+through.comparisons)

private theorem count_through (edges : List Int) (lo hi : Int) (ordered : lo ≤ hi) :
    edges.countP (fun e => decide (e ≤ hi)) =
      edges.countP (fun e => decide (e ≤ lo-1)) + edges.countP (fun e => decide (lo ≤ e ∧ e ≤ hi)) := by
  induction edges with
  | nil => rfl
  | cons e tail ih =>
    rcases (show e ≤ lo-1 ∨ (lo ≤ e ∧ e ≤ hi) ∨ hi < e by omega) with low | mid | high
    · simp [List.countP_cons,low,show e ≤ hi by omega,show ¬ lo ≤ e by omega,ih]
      omega
    · simp [List.countP_cons,mid,show ¬ e ≤ lo-1 by omega,ih,Nat.add_assoc]
    · simp [List.countP_cons,show ¬ e ≤ hi by omega,show ¬ e ≤ lo-1 by omega,ih]

theorem LifeEndpointIndex.readRange_exact (index : LifeEndpointIndex edges) (lo hi : Int)
    (ordered : lo ≤ hi) :
    (index.readRange lo hi).1 = decide (edges.countP (fun e => decide (lo ≤ e ∧ e ≤ hi)) % 2 = 1) := by
  simp only [readRange,index.rank_exact,count_through edges lo hi ordered,Nat.add_sub_cancel_left]

theorem LifeEndpointIndex.readRange_comparisons (index : LifeEndpointIndex edges) (lo hi : Int) :
    (index.readRange lo hi).2 ≤ 2*(index.entries.size.log2+1) := by
  have before := index.rank_comparisons (lo-1)
  have through := index.rank_comparisons hi
  change (index.rank (lo-1)).comparisons+(index.rank hi).comparisons ≤ _
  omega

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

def LifeMaskPlan.query (index : LifeEndpointIndex edges) : LifeMaskPlan → Int → Bool × Nat
  | .range width, j => index.readRange (j-width) j
  | .shiftXor delta lower, j =>
    let first := lower.query index j
    let second := lower.query index (j-delta)
    (Bool.xor first.1 second.1,first.2+second.2)

theorem LifeMaskPlan.query_comparisons (index : LifeEndpointIndex edges) (plan : LifeMaskPlan) (j : Int) :
    (plan.query index j).2 ≤ plan.rangeCalls * (2*(index.entries.size.log2+1)) := by
  induction plan generalizing j with
  | range width => simpa [query,rangeCalls] using index.readRange_comparisons (j-width) j
  | shiftXor delta lower ih =>
    simpa only [query,rangeCalls,Nat.mul_assoc,Nat.two_mul,Nat.add_mul] using
      Nat.add_le_add (ih j) (ih (j-delta))

/-- The shared plan computes exactly the original parity of the
endpoint contributions, including at negative coordinates. -/
theorem LifeMaskPlan.query_exact (index : LifeEndpointIndex edges) (mask : Nat) (j : Int) :
    ((compile mask).query index j).1 =
      decide (edges.countP (fun e => readLifeBlock mask (j-e)) % 2 = 1) := by
  induction mask using Nat.strongRecOn generalizing j with
  | ind mask ih =>
    rw [compile]
    by_cases flat : mask+1 = 2^(mask+1).log2
    · rw [if_pos flat,query,index.readRange_exact _ _ (by omega)]
      apply congrArg (fun n : Nat => decide (n%2 = 1))
      apply List.countP_congr
      intro e _
      let k := (mask+1).log2
      have width : mask = 2^k-1 := by dsimp [k]; omega
      rw [width,readLifeBlock_all_ones]
      simp only [decide_eq_true_eq]
      omega
    · rw [if_neg flat,query]
      let top := 2^mask.log2
      have nonzero := nonFlat_ne_zero flat
      have lower : mask-top < mask := Nat.sub_lt (Nat.pos_of_ne_zero nonzero) (Nat.two_pow_pos _)
      have split : mask-top+top = mask := Nat.sub_add_cancel (Nat.log2_self_le nonzero)
      change Bool.xor (((compile (mask-top)).query index j).1)
        (((compile (mask-top)).query index (j-top)).1) = _
      rw [ih _ lower,ih _ lower,← countP_parity_xor]
      apply congrArg (fun n : Nat => decide (n%2 = 1))
      apply List.countP_congr
      intro e _
      have expanded := readLifeBlock_add_power (mask-top) mask.log2 (j-e)
      change readLifeBlock (mask-top+top) (j-e) = _ at expanded
      rw [split,show j-e-(top : Int) = j-top-e by omega] at expanded
      rw [expanded]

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
