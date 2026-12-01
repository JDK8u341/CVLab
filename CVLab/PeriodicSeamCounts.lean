import CVLab.PeriodicSeamTransfer

namespace CVLab.ContiguousSeam.CountTransfer

def PeriodicCounts (period : Nat) (line : Int → Bool) : Prop :=
  ∀ y, lineCount line (y+(period : Int)) = lineCount line y

private def difference (line : Int → Bool) (period : Nat) (y : Int) : Int :=
  (bit (line (y+(period : Int))) : Int) - (bit (line y) : Int)

private theorem difference_sum {period : Nat} {line : Int → Bool} (periodic : PeriodicCounts period line) (y : Int) :
    difference line period y + difference line period (y+1) + difference line period (y+2) = 0 := by
  have counts := periodic y
  unfold lineCount tripleCount at counts
  unfold difference
  rw [show y+1+(period : Int) = y+(period : Int)+1 by omega,
      show y+2+(period : Int) = y+(period : Int)+2 by omega]
  omega

private theorem difference_period {period : Nat} {line : Int → Bool} (periodic : PeriodicCounts period line) (y : Int) :
    difference line period (y+3) = difference line period y := by
  have before := difference_sum periodic y
  have after := difference_sum periodic (y+1)
  rw [show y+1+1 = y+2 by omega,show y+1+2 = y+3 by omega] at after
  omega

private theorem repeat_three {α : Type} (value : Int → α)
    (periodic : ∀ y, value (y+3) = value y) (y k : Int) : value (y+3*k) = value y := by
  have forward (n : Nat) (pos : Int) : value (pos+3*(n : Int)) = value pos := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show pos+3*((n+1 : Nat) : Int) = pos+3*(n : Int)+3 by omega,periodic,ih]
  cases k with
  | ofNat n => exact forward n y
  | negSucc n =>
    have previous := forward (n+1) (y-3*((n+1 : Nat) : Int))
    rw [show y-3*((n+1 : Nat) : Int)+3*((n+1 : Nat) : Int) = y by omega] at previous
    change value (y+3*(-((n+1 : Nat) : Int))) = value y
    rw [Int.mul_neg,← Int.sub_eq_add_neg]
    exact previous.symm

private theorem residue_difference {period : Nat} {line : Int → Bool}
    (periodic : PeriodicCounts period line) (y : Int) :
    difference line period y = difference line period (y%3) := by
  have moved := repeat_three _ (difference_period periodic) (y%3) (y/3)
  rw [Int.emod_add_ediv] at moved
  exact moved

private theorem bit_injective (a b : Bool) (same : bit a = bit b) : a = b := by
  cases a <;> cases b <;> simp_all [bit]

/-- If the count period is already divisible by three, boundedness of
    Boolean values rules out any nonzero drift after a shift by that period. -/
theorem exact_count_period_divisible_three {period : Nat} {line : Int → Bool}
    (counts : PeriodicCounts period line) (multiple : period%3 = 0) : PeriodicLine period line := by
  intro y
  have modZero : (period : Int)%3 = 0 := by
    exact (Int.ofNat_emod period 3).symm.trans (congrArg (fun n : Nat => (n : Int)) multiple)
  have unchanged : difference line period (y+(period : Int)) = difference line period y := by
    rw [residue_difference counts (y+(period : Int)),residue_difference counts y]
    congr 1
    omega
  have bound (j : Int) : (bit (line j) : Int) ≤ 1 := by
    generalize line j = b
    cases b <;> decide
  have current := bound y
  have next := bound (y+(period : Int))
  have later := bound (y+(period : Int)+(period : Int))
  unfold difference at unchanged
  apply bit_injective
  omega

/-- Every realization of an exact period of counts repeats after at most
    three copies. This conclusion applies to every line, irrespective of
    which two starting bits were compatible with the counts. -/
theorem exact_count_period_threefold {period : Nat} {line : Int → Bool}
    (counts : PeriodicCounts period line) : PeriodicLine (3*period) line := by
  intro y
  by_cases split : period%3 = 0
  · have p := exact_count_period_divisible_three counts split
    rw [show y+((3*period : Nat) : Int) = ((y+(period : Int))+(period : Int))+(period : Int) by omega,
      p,p,p]
  · have modNonzero : (period : Int)%3 ≠ 0 := by
      intro h
      have cast := (Int.ofNat_emod period 3).trans h
      exact split (by omega)
    have sums := difference_sum counts y
    have atShift (i j : Int) (same : i % 3 = j % 3) :
        difference line period i = difference line period j := by
      rw [residue_difference counts i,residue_difference counts j,same]
    have covers : ((period : Int)%3 = 1) ∨ (period : Int)%3 = 2 := by omega
    have sumMoved : difference line period y + difference line period (y+(period : Int)) +
        difference line period (y+(period : Int)+(period : Int)) = 0 := by
      rcases covers with one | two
      · rw [atShift (y+(period : Int)) (y+1) (by omega),
            atShift (y+(period : Int)+(period : Int)) (y+2) (by omega)]
        exact sums
      · rw [atShift (y+(period : Int)) (y+2) (by omega),
            atShift (y+(period : Int)+(period : Int)) (y+1) (by omega)]
        omega
    unfold difference at sumMoved
    rw [show y+((3*period : Nat) : Int) = ((y+(period : Int))+(period : Int))+(period : Int) by omega]
    apply bit_injective
    omega

end CVLab.ContiguousSeam.CountTransfer
