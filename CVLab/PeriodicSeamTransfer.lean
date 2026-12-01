import CVLab.SeamTransferPermutation

namespace CVLab.ContiguousSeam.CountTransfer

def repeatRows (checks : List CountSpec) : Nat → List CountSpec
  | 0 => []
  | k+1 => checks ++ repeatRows checks k

@[simp] theorem length_repeatRows (checks : List CountSpec) (n : Nat) :
    (repeatRows checks n).length = n*checks.length := by
  induction n with
  | zero => simp [repeatRows]
  | succ n ih => simp [repeatRows,ih,Nat.succ_mul,Nat.add_comm]

theorem scan_repeatRows (checks : List CountSpec) (n : Nat) :
    scan (repeatRows checks n) = power (scan checks) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeatRows,scan_append,ih,power]

private theorem repeatRows_get (checks : List CountSpec) (n i : Nat)
    (positive : 0 < checks.length) (fits : i < (repeatRows checks n).length) :
    (repeatRows checks n)[i] = checks[i%checks.length]'(Nat.mod_lt _ positive) := by
  induction n generalizing i with
  | zero => simp [repeatRows] at fits
  | succ k ih =>
    have all : i < checks.length+(repeatRows checks k).length := by
      simpa only [repeatRows,List.length_append] using fits
    by_cases first : i < checks.length
    · simp [repeatRows,List.getElem_append_left first,Nat.mod_eq_of_lt first]
    · have next : i-checks.length < (repeatRows checks k).length := by omega
      change (checks ++ repeatRows checks k)[i] = _
      rw [List.getElem_append_right (by omega : checks.length ≤ i),ih _ next]
      exact congrArg checks.get (Fin.ext (Nat.mod_eq_sub_mod (by omega : checks.length ≤ i)).symm)

def position (period : Nat) (positive : 0 < period) (y : Int) : Fin period :=
  ⟨(y%(period : Int)).toNat,(Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr
    (Int.emod_lt_of_pos _ (by omega))⟩

def lineCount (line : Int → Bool) (y : Int) : Nat :=
  tripleCount (line y) (line (y+1)) (line (y+2))

def PeriodicLine (period : Nat) (line : Int → Bool) : Prop :=
  ∀ y, line (y+(period : Int)) = line y

def FitsPeriod (checks : List CountSpec) (positive : 0 < checks.length) (line : Int → Bool) : Prop :=
  ∀ y, checks[position checks.length positive y] (lineCount line y) = true

def wrap (period : Nat) (input : Nat → Bool) (y : Int) : Bool :=
  input (y%(period : Int)).toNat

private theorem wrap_period (period : Nat) (input : Nat → Bool) : PeriodicLine period (wrap period input) := by
  intro y
  simp [wrap]

private theorem wrap_in_range (p : Nat) (positive : 0 < p) (input : Nat → Bool)
    (closes : edgeBits input p = edgeBits input 0) (i : Nat) (fits : i < p+2) :
    wrap p input i = input i := by
  have end0 : input p = input 0 := congrArg Prod.fst closes
  have end1 : input (p+1) = input 1 := congrArg Prod.snd closes
  have value : wrap p input i = input (i%p) := by simp [wrap,← Int.ofNat_emod]
  rw [value]
  by_cases early : i < p
  · rw [Nat.mod_eq_of_lt early]
  · have two : i = p ∨ i = p+1 := by omega
    rcases two with rfl | rfl
    · simpa using end0.symm
    · rw [Nat.add_mod_left,end1]
      by_cases small : p = 1
      · rw [small,Nat.mod_one]
        exact (small ▸ end0).symm
      · rw [Nat.mod_eq_of_lt (by omega : 1 < p)]

private theorem wrap_reduce (p : Nat) (positive : 0 < p) (input : Nat → Bool) (y : Int) (n : Nat) :
    wrap p input (y+n) = wrap p input (((position p positive y).val+n : Nat) : Int) := by
  have nonnegative := Int.emod_nonneg y (show (p : Int) ≠ 0 by omega)
  simp only [wrap,position,Fin.val_mk,Int.natCast_add,Int.toNat_of_nonneg nonnegative,Int.emod_add_emod]

theorem wrap_block (checks : List CountSpec) (positive : 0 < checks.length) (input : Nat → Bool)
    (close : edgeBits input checks.length = edgeBits input 0) (allowed : fits checks input) :
    PeriodicLine checks.length (wrap checks.length input) ∧ FitsPeriod checks positive (wrap checks.length input) := by
  let line := wrap checks.length input
  refine ⟨wrap_period checks.length input,?_⟩
  intro y
  let j := position checks.length positive y
  have verified := (fits_iff_rows ..).mp allowed j
  have bits (n : Nat) (near : n ≤ 2) : line (y+(n : Int)) = input (j.val+n) := by
    change wrap checks.length input (y+(n : Int)) = _
    rw [wrap_reduce _ positive]
    exact wrap_in_range _ positive _ close _ (by have bound := j.isLt; omega)
  have h₀ : line y = input j.val := by simpa using bits 0 (by decide)
  have h₁ : line (y+1) = input (j.val+1) := bits 1 (by decide)
  have h₂ : line (y+2) = input (j.val+2) := bits 2 (by decide)
  change checks[j] (lineCount line y) = true
  simpa only [lineCount,h₀,h₁,h₂] using verified

private theorem cyclic_block_sound (checks : List CountSpec) (positive : 0 < checks.length)
    (loop : Cycles (scan checks) 1) : ∃ line, PeriodicLine checks.length line ∧ FitsPeriod checks positive line := by
  obtain ⟨p,edge⟩ := loop
  obtain ⟨input,head,tail,allowed⟩ := (scan_reads ..).mp ((walk_one ..).mp edge)
  exact ⟨wrap checks.length input,wrap_block checks positive input (tail.trans head.symm) allowed⟩

theorem repeated_period_agrees (checks : List CountSpec) (positive : 0 < checks.length)
    (n : Nat) (many : 0 < n) (line : Int → Bool) :
    FitsPeriod (repeatRows checks n) (by simp; exact Nat.mul_pos many positive) line ↔
      FitsPeriod checks positive line := by
  let size := (repeatRows checks n).length
  have big : 0 < size := by simp [size]; exact Nat.mul_pos many positive
  have divides : (checks.length : Int) ∣ (size : Int) := by
    refine ⟨(n : Int),?_⟩
    simp [size,Int.mul_comm]
  have modIndex (y : Int) :
      (position size big y).val % checks.length = (position checks.length positive y).val := by
    apply Int.ofNat_inj.mp
    rw [Int.ofNat_emod]
    simp only [position,Fin.val_mk]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (size : Int) ≠ 0)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (checks.length : Int) ≠ 0)),
      Int.emod_emod_of_dvd _ divides]
  have atRow (y : Int) : (repeatRows checks n)[position size big y] =
      checks[position checks.length positive y] := by
    have f := repeatRows_get checks n (position size big y).val positive (position size big y).isLt
    exact f.trans (congrArg checks.get (Fin.ext (modIndex y)))
  exact ⟨fun prior y => atRow y ▸ prior y,fun prior y => (atRow y).symm ▸ prior y⟩

theorem from_cycle (checks : List CountSpec) (positive : 0 < checks.length) (n : Nat)
    (many : 0 < n) (loop : Cycles (scan checks) n) :
    ∃ line, PeriodicLine (n*checks.length) line ∧ FitsPeriod checks positive line := by
  have repeatPos : 0 < (repeatRows checks n).length := by simp; exact Nat.mul_pos many positive
  have loopExpanded : Cycles (scan (repeatRows checks n)) 1 := by
    obtain ⟨p,yes⟩ := loop
    exact ⟨p,(walk_one ..).mpr (by rwa [scan_repeatRows])⟩
  obtain ⟨line,period,fits⟩ := cyclic_block_sound (repeatRows checks n) repeatPos loopExpanded
  exact ⟨line,by simpa using period,(repeated_period_agrees checks positive n many line).mp fits⟩

private theorem finite_prefix_of_line (checks : List CountSpec) (positive : 0 < checks.length)
    (line : Int → Bool) (fit : FitsPeriod checks positive line) (n : Nat) :
    ∃ start finish, Walk (scan checks) n start finish := by
  let input (i : Nat) := line (i : Int)
  let block := repeatRows checks n
  refine ⟨edgeBits input 0,edgeBits input block.length,?_⟩
  unfold Walk
  rw [← scan_repeatRows]
  apply (scan_reads ..).mpr
  refine ⟨input,rfl,rfl,(fits_iff_rows ..).mpr ?_⟩
  intro j
  have matched := repeatRows_get checks n j.val positive j.isLt
  have same : (position checks.length positive (j.val : Int)).val = j.val%checks.length := by
    simp [position,← Int.ofNat_emod]
  have matchRow : (repeatRows checks n)[j] = checks[position checks.length positive (j.val : Int)] :=
    matched.trans (congrArg checks.get (Fin.ext same.symm))
  rw [matchRow]
  simpa only [lineCount,input,Int.natCast_add,Int.natCast_one] using fit (j.val : Int)

/-- Infinite feasibility is decided by one scan of the period and at
    most three powers of the resulting four-state relation. -/
def periodFeasible (checks : List CountSpec) : Bool :=
  let t := scan checks
  let closed (k : Nat) := searchPair (fun p => read (power t k) p p)
  closed 1 || (closed 2 || closed 3)

theorem periodFeasible_cycles (checks : List CountSpec) :
    periodFeasible checks = true ↔ Cycles (scan checks) 1 ∨ Cycles (scan checks) 2 ∨ Cycles (scan checks) 3 := by
  simp only [periodFeasible,Bool.or_eq_true_iff,searchPair_exact,Cycles]

theorem periodFeasible_exact (checks : List CountSpec) (positive : 0 < checks.length) :
    periodFeasible checks = true ↔ ∃ line, FitsPeriod checks positive line := by
  rw [periodFeasible_cycles]
  constructor
  · intro yes
    rcases yes with loop | loop | loop
    · obtain ⟨line,_,ok⟩ := from_cycle checks positive 1 (by decide) loop
      exact ⟨line,ok⟩
    · obtain ⟨line,_,ok⟩ := from_cycle checks positive 2 (by decide) loop
      exact ⟨line,ok⟩
    · obtain ⟨line,_,ok⟩ := from_cycle checks positive 3 (by decide) loop
      exact ⟨line,ok⟩
  · rintro ⟨line,fit⟩
    obtain ⟨start,finish,path⟩ := finite_prefix_of_line checks positive line fit 4
    exact count_cycle_of_four checks path

theorem period_witness (checks : List CountSpec) (positive : 0 < checks.length)
    (witness : ∃ line, FitsPeriod checks positive line) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 3 ∧ ∃ line, PeriodicLine (k*checks.length) line ∧ FitsPeriod checks positive line := by
  have loops := (periodFeasible_cycles checks).mp ((periodFeasible_exact checks positive).mpr witness)
  rcases loops with loop | loop | loop
  · exact ⟨1,by decide,by decide,from_cycle checks positive 1 (by decide) loop⟩
  · exact ⟨2,by decide,by decide,from_cycle checks positive 2 (by decide) loop⟩
  · exact ⟨3,by decide,by decide,from_cycle checks positive 3 (by decide) loop⟩

private def exactlyOne : List CountSpec := [fun n => n == 1]

/-- Constant count one forces a factor of three in the shortest spatial period. -/
theorem threefold_sharp :
    (∃ line, PeriodicLine 3 line ∧ FitsPeriod exactlyOne (by decide) line) ∧
      (∀ line, FitsPeriod exactlyOne (by decide) line → ¬ PeriodicLine 1 line ∧ ¬ PeriodicLine 2 line) := by
  have three : searchPair (fun p => read (power (scan exactlyOne) 3) p p) = true := by decide +kernel
  refine ⟨from_cycle exactlyOne (by decide) 3 (by decide) ((searchPair_exact ..).mp three),?_⟩
  intro line fits
  have atJ (j : Int) : lineCount line j = 1 := by
    have allowed := fits j
    let only : Fin exactlyOne.length := ⟨0,by decide⟩
    have atOnly : position exactlyOne.length (by decide) j = only := by
      apply Fin.ext
      have bound := (position exactlyOne.length (by decide) j).isLt
      change _ < 1 at bound
      change _ = 0
      omega
    change exactlyOne.get (position exactlyOne.length (by decide) j) (lineCount line j) = true at allowed
    rw [atOnly] at allowed
    exact beq_iff_eq.mp allowed
  have truth : ∀ a b : Bool, tripleCount a b a = 1 → tripleCount b a b ≠ 1 := by decide +kernel
  constructor
  · intro period
    have w := atJ 0
    have same := period 0
    have again := period 1
    change line 1 = line 0 at same
    change line 2 = line 1 at again
    change tripleCount (line 0) (line 1) (line 2) = 1 at w
    rw [again,same] at w
    have no : ∀ a : Bool, tripleCount a a a ≠ 1 := by decide +kernel
    exact no _ w
  · intro period
    have left := atJ 0
    have right := atJ 1
    change tripleCount (line 0) (line 1) (line 2) = 1 at left
    change tripleCount (line 1) (line 2) (line 3) = 1 at right
    have c := period 0
    have d := period 1
    change line 2 = line 0 at c
    change line 3 = line 1 at d
    rw [c] at left
    rw [c,d] at right
    exact truth _ _ left right

end CVLab.ContiguousSeam.CountTransfer
