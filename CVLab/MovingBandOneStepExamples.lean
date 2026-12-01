import CVLab.MovingBandOneStepSeam

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand
namespace OneStepSeam

private def bits (cols : List Nat) : Nat → Bool := fun x => cols.contains x
private def lowerA := bits [0,1,5]
private def lowerB := bits [0,2,5]

private theorem admissible8 (row : Nat → Bool) (h : ∀ x : Fin 8, windowCount 7 row x.val ≤ 2) :
    Admissible 7 row := by
  intro x
  by_cases on : x < 8
  · exact h ⟨x,on⟩
  · rw [windowCount_as_triple]
    simp [tripleReading,tripleCount,bit,on,show ¬ x+1 < 8 by omega,show ¬ x+2 < 8 by omega]

private def evaluate (high : Bool) (a b : Nat → Bool) : Bool :=
  let rule := if high then highLife else life
  (List.finRange 8).all fun x => !rule false (windowCount 7 a x.val+windowCount 7 b x.val)

private theorem evaluate_exact (high : Bool) (a b : Nat → Bool)
    (sparseA : ∀ x : Fin 8, windowCount 7 a x.val ≤ 2)
    (sparseB : ∀ x : Fin 8, windowCount 7 b x.val ≤ 2) :
    let rule := if high then highLife else life
    checkPair rule 0 (windowDonor 7 a) (windowContext 7 b) = evaluate high a b := by
  dsimp only
  have supported : (if high then highLife else life) = life ∨ (if high then highLife else life) = highLife := by
    cases high <;> simp
  apply Bool.eq_iff_iff.mpr
  rw [oneStepRows_compatible _ supported 7 (by decide) a b (admissible8 _ sparseA) (admissible8 _ sparseB)]
  simp only [evaluate,List.all_eq_true,mem_finRange,true_implies,Bool.not_eq_true']

private theorem sparseA : ∀ x : Fin 8, windowCount 7 lowerA x.val ≤ 2 := by decide +kernel
private theorem sparseB : ∀ x : Fin 8, windowCount 7 lowerB x.val ≤ 2 := by decide +kernel
private theorem sparseTest : ∀ (a b x : Fin 8), windowCount 7 (bits [a.val,b.val]) x.val ≤ 2 := by decide +kernel

theorem dense_donors_agree_on_one_or_two_cells (high : Bool) (a b : Fin 8) :
    let rule := if high then highLife else life
    let context := windowContext 7 (bits [a.val,b.val])
    checkPair rule 0 (windowDonor 7 lowerA) context = checkPair rule 0 (windowDonor 7 lowerB) context := by
  dsimp only
  rw [evaluate_exact high _ _ sparseA (sparseTest a b),evaluate_exact high _ _ sparseB (sparseTest a b)]
  revert high a b
  decide +kernel

theorem dense_donors_disagree_on_three_cells (high : Bool) :
    let rule := if high then highLife else life
    let context := windowContext 7 (bits [0,2,4])
    checkPair rule 0 (windowDonor 7 lowerA) context ≠ checkPair rule 0 (windowDonor 7 lowerB) context := by
  dsimp only
  have context : ∀ x : Fin 8, windowCount 7 (bits [0,2,4]) x.val ≤ 2 := by decide +kernel
  rw [evaluate_exact high _ _ sparseA context,evaluate_exact high _ _ sparseB context]
  revert high
  decide +kernel

private def replacementA := bits [0,4,5]
private def replacementB := bits [1,4,5]

/-- Distinct initial rows can admit exactly the same one-step contexts. -/
theorem dense_donors_can_be_replaced (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let a := replacementA
    let b := replacementB
    a 0 ≠ b 0 ∧ ∀ upper, Admissible 7 upper →
      checkPair rule 0 (windowDonor 7 a) (windowContext 7 upper) =
      checkPair rule 0 (windowDonor 7 b) (windowContext 7 upper) := by
  dsimp only
  constructor
  · decide
  · apply (distinguish_iff_equivalent rule supported 7 (by decide) _ _
      (admissible8 _ (by decide +kernel)) (admissible8 _ (by decide +kernel))).mp
    decide +kernel

/-- The upper half occupies two rows. A lower row completes this donor's
    own permanently quiet seam. -/
def twoRowContext : MovingBand 7 := fun y x =>
  (y == -1 && replacementB x.val) || (y == 1 && x.val < 6) || y == 2

/-- Seven stored rows, starting at row -1, suffice for every layer here. -/
private def snapshot (rows : Vector Nat 7) : MovingBand 7 := fun y x =>
  if -1 ≤ y then (rows[(y+1).toNat]?.getD 0).testBit x.val else false

private theorem snapshot_outside (rows : Vector Nat 7) (y : Int) (outside : y < -1 ∨ 5 < y) (x : Fin 8) :
    snapshot rows y x = false := by
  rcases outside with low|high
  · simp [snapshot,show ¬ -1 ≤ y by omega]
  · simp [snapshot,show -1 ≤ y by omega,Vector.getElem?_eq_none (by omega : 7 ≤ (y+1).toNat)]

private def trajectory : Fin 9 → Vector Nat 7
  | ⟨0,_⟩ => #v[50,0,63,255,0,0,0]
  | ⟨1,_⟩ => #v[0,0,0,32,63,0,0]
  | ⟨2,_⟩ => #v[0,0,0,23,31,15,0]
  | ⟨3,_⟩ => #v[0,0,1,8,8,8,3]
  | ⟨4,_⟩ => #v[0,0,0,0,14,2,0]
  | ⟨5,_⟩ => #v[0,0,0,2,3,1,0]
  | ⟨6,_⟩ => #v[0,0,0,1,1,1,0]
  | ⟨7,_⟩ => #v[0,0,0,0,1,0,0]
  | ⟨8,_⟩ => #v[0,0,0,0,0,0,0]

private def scanRow (i : Fin 9) : Int := (i.val : Int)-2

private theorem finite_step : ∀ (high : Bool) (t : Fin 8) (i : Fin 9) (x : Fin 8),
    (snapshot (trajectory t.castSucc)).advance (if high then highLife else life) (scanRow i) x =
      snapshot (trajectory t.succ) (scanRow i) x := by
  decide +kernel

private theorem empty_step (high : Bool) (y : Int) (x : Fin 8) :
    (advance (if high then highLife else life) (fun (_ : Int) (_ : Fin 8) => false)) y x = false := by
  let r := if high then highLife else life
  change r (read (fun (_ : Int) (_ : Fin 8) => false) (x.val+1) y) _ = false
  have blank (j : Nat) (z : Int) : read (fun (_ : Int) (_ : Fin 8) => false) j z = false := by simp [read]
  simp only [verticalCount,sideCount,blank]
  cases high <;> rfl

private theorem step_snapshot (high : Bool) (t : Fin 8) :
    (snapshot (trajectory t.castSucc)).advance (if high then highLife else life) =
      snapshot (trajectory t.succ) := by
  let rule := if high then highLife else life
  funext y x
  by_cases inside : -2 ≤ y ∧ y ≤ 6
  · let i : Fin 9 := ⟨(y+2).toNat,by omega⟩
    have pos : scanRow i = y := by
      change ((y+2).toNat : Int)-2 = y
      omega
    rw [← pos]
    exact finite_step high t i x
  · have outside (j : Int) (low : y-1 ≤ j) (upper : j ≤ y+1) : j < -1 ∨ 5 < j := by omega
    let empty : MovingBand 7 := fun _ _ => false
    have localEq := advance_read_congr rule (snapshot (trajectory t.castSucc)) empty x.val y
      (fun j low upper z => by
        by_cases fit : z < 8
        · simp only [read,dif_pos fit]
          exact snapshot_outside _ _ (outside j low upper) _
        · simp only [read,dif_neg fit])
    simp only [read,dif_pos x.isLt] at localEq
    rw [localEq,snapshot_outside _ y (outside y (by omega) (by omega)) x]
    exact empty_step high y x

private theorem context_initial :
    twoRowContext = snapshot (trajectory 0) := by
  funext y x
  by_cases inside : -2 ≤ y ∧ y ≤ 6
  · let i : Fin 9 := ⟨(y+2).toNat,by omega⟩
    have pos : scanRow i = y := by
      change ((y+2).toNat : Int)-2 = y
      omega
    have check : ∀ (i : Fin 9) (x : Fin 8), twoRowContext (scanRow i) x = snapshot (trajectory 0) (scanRow i) x := by
      decide +kernel
    rw [← pos]
    exact check i x
  · rw [snapshot_outside _ y (by omega) x]
    simp [twoRowContext,show y ≠ -1 by omega,show y ≠ 1 by omega,show y ≠ 2 by omega]

private theorem context_run (high : Bool) (t : Fin 9) :
    twoRowContext.run (if high then highLife else life) t.val = snapshot (trajectory t) := by
  have runs (time : Nat) (inside : time < 9) :
      twoRowContext.run (if high then highLife else life) time = snapshot (trajectory ⟨time,inside⟩) := by
    induction time with
    | zero => exact context_initial
    | succ t prior =>
      rw [run,prior (by omega)]
      exact step_snapshot high ⟨t,by omega⟩
  exact runs t.val t.isLt

private theorem snapshots_quiet (t : Fin 9) : (snapshot (trajectory t)).QuietRow 0 := by
  have blank : ∀ (t : Fin 9) (x : Fin 8), snapshot (trajectory t) 0 x = false := by decide +kernel
  intro x
  by_cases fit : x < 8
  · rw [read,dif_pos fit]
    exact blank t ⟨x,fit⟩
  · exact dif_neg fit

private theorem last_snapshot_empty : snapshot (trajectory 8) = fun _ _ => false := by
  funext y x
  by_cases inside : -2 ≤ y ∧ y ≤ 6
  · let i : Fin 9 := ⟨(y+2).toNat,by omega⟩
    have pos : scanRow i = y := by
      change ((y+2).toNat : Int)-2 = y
      omega
    have blank : ∀ (i : Fin 9) (x : Fin 8), snapshot (trajectory 8) (scanRow i) x = false := by decide +kernel
    rw [← pos]
    exact blank i x
  · exact snapshot_outside _ y (by omega) x

private theorem context_quiet (high : Bool) : twoRowContext.PermanentlyQuiet (if high then highLife else life) 0 := by
  let rule := if high then highLife else life
  intro t
  by_cases early : t < 9
  · rw [context_run high ⟨t,early⟩]
    exact snapshots_quiet ⟨t,early⟩
  · have known : twoRowContext.run rule 8 = fun _ _ => false := (context_run high 8).trans last_snapshot_empty
    have sum : t = 8+(t-8) := by omega
    rw [sum,run_add,known]
    have stays (k : Nat) : run rule (fun (_ : Int) (_ : Fin 8) => false) k = (fun _ _ => false) := by
      induction k with
      | zero => rfl
      | succ k prior =>
        rw [run,prior]
        exact funext fun y => funext (empty_step high y)
    rw [stays]
    intro x
    simp [read]

/-- The same two lower donors can be distinguished by a certified upper
    donor with a two-row upper half. -/
theorem twoRowContext_distinguishes (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    checkPair rule 0 (windowDonor 7 replacementA) twoRowContext = false ∧
      checkPair rule 0 (windowDonor 7 replacementB) twoRowContext = true := by
  have quiet : twoRowContext.checkSeparator rule 0 = true :=
    (checkSeparator_exact rule supported _ _).mpr (by
      rcases supported with rfl|rfl
      · exact context_quiet false
      · exact context_quiet true)
  constructor
  · apply Bool.eq_false_iff.mpr
    intro joined
    have test := ((checkPair_iff_contributions rule supported _ _ _).mp joined).2.2 0 (by decide) ⟨1,by decide⟩
    have birth : rule false ((windowDonor 7 replacementA).contribution (-1) 1 +
        twoRowContext.contribution 1 1) = true := by
      rcases supported with rfl|rfl <;> decide +kernel
    exact Bool.noConfusion (birth.symm.trans test)
  · have lowerQuiet : (windowDonor 7 replacementB).checkSeparator rule 0 = true := by
      have small : ∀ x : Fin 8, windowCount 7 replacementB x.val ≤ 2 := by decide +kernel
      have pair := (oneStepRows_compatible rule supported 7 (by decide) replacementB (fun _ => false)
        (admissible8 _ small) (admissible8 _ (by decide +kernel))).mpr (by
          rcases supported with rfl|rfl <;> decide +kernel)
      exact ((checkPair_iff_contributions rule supported _ _ _).mp pair).1
    have same : stitch 0 (windowDonor 7 replacementB) twoRowContext = twoRowContext := by
      funext y x
      by_cases low : y ≤ 0
      · rw [stitch,if_pos low]
        unfold windowDonor
        change (decide (y = -1) && replacementB x.val) = _
        have first : (y == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        have second : (y == 2) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [twoRowContext,first,second,Bool.false_and,Bool.or_false]
        by_cases atRow : y = -1
        · simp [atRow]
        · simp only [decide_eq_false atRow,beq_eq_false_iff_ne.mpr atRow]
      · exact if_neg low
    simp only [checkPair,same,quiet,lowerQuiet,Bool.true_and]

theorem oneStep_equivalence_strict (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∃ a b : Nat → Bool, Admissible 7 a ∧ Admissible 7 b ∧
      (∀ upper, Admissible 7 upper → checkPair rule 0 (windowDonor 7 a) (windowContext 7 upper) =
        checkPair rule 0 (windowDonor 7 b) (windowContext 7 upper)) ∧
      ¬ SameOutgoing rule 0 (windowDonor 7 a) (windowDonor 7 b) := by
  refine ⟨replacementA,replacementB,
    admissible8 _ (by decide +kernel),admissible8 _ (by decide +kernel),
    (dense_donors_can_be_replaced rule supported).2,?_⟩
  intro equivalent
  unfold SameOutgoing at equivalent
  obtain ⟨reject,accept⟩ := twoRowContext_distinguishes rule supported
  exact Bool.noConfusion (reject.symm.trans ((equivalent twoRowContext).trans accept))

end OneStepSeam
end CVLab.CausalColumnSeam.ExteriorCut.MovingBand
