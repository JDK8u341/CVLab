import CVLab.ShortGapWords

namespace CVLab

def isolatedMiddleOutputRows (width : Nat) : List (Int → Bool) :=
  (gapWords .clear (width-2)).map fun word => finiteRowWord word 1 false

def isolatedMiddleClassCount (width : Nat) : Nat := gapCount .clear (width-2)

private theorem isolatedMiddleWord_eq {a b : List Bool} (length : a.length = b.length)
    (same : finiteRowWord a 1 false = finiteRowWord b 1 false) : a = b := by
  apply List.ext_getElem length
  intro i left right
  have given := congrFun same (1+(i : Int))
  have position : (1+(i : Int)-1).toNat = i := by omega
  have active : (1 : Int) ≤ 1+i := by omega
  simp only [finiteRowWord, if_pos active, position, List.getElem?_eq_getElem left, List.getElem?_eq_getElem right,
    Option.getD_some] at given
  exact given

theorem isolatedMiddleOutputRows_nodup (width : Nat) : (isolatedMiddleOutputRows width).Nodup := by
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j left right before same
  have supported (position : Nat) (valid : position < (gapWords .clear (width-2)).length) :
      ((gapWords .clear (width-2))[position]).length = width-2 :=
    (gapWords_mem _ _ _).mp (List.getElem_mem valid) |>.1
  have equal := isolatedMiddleWord_eq ((supported i left).trans (supported j right).symm) same
  exact (List.pairwise_iff_getElem.mp (gapWords_nodup .clear (width-2)) i j left right before) equal

theorem isolatedMiddleOutputRows_length (width : Nat) :
    (isolatedMiddleOutputRows width).length = isolatedMiddleClassCount width := by
  simp [isolatedMiddleOutputRows, isolatedMiddleClassCount, gapWords_length]

/-- Enumerates all and only the outputs following an isolated time-one middle row. -/
theorem isolatedMiddleOutputRows_mem (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (target : Int → Bool) :
    target ∈ isolatedMiddleOutputRows width ↔ IsolatedMiddleOutput rule width target := by
  rw [isolatedMiddleOutputs_image rule supported width target]
  constructor
  · intro member
    obtain ⟨word,legal,rfl⟩ := List.mem_map.mp member
    have shape := (gapWords_mem _ _ _).mp legal
    refine ⟨?_,(gapWordCheck_iff word 1).mp shape.2⟩
    intro x outside
    rw [finiteRowWord_shifted_origin]
    exact finiteRowWord_supported word (x-1) (by omega)
  · rintro ⟨shape,gaps⟩
    let shifted : Int → Bool := fun x => target (x+1)
    have support : RowSupported (width-2) shifted := by
      intro x outside
      exact shape (x+1) (by omega)
    let word := List.ofFn fun i : Fin (width-2) => shifted i.val
    have atOrigin := finiteRowWord_tabulate (width-2) shifted support
    have equal : finiteRowWord word 1 false = target := by
      funext x
      rw [finiteRowWord_shifted_origin]
      change finiteRowWord (List.ofFn _) 0 false (x-1) = _
      rw [atOrigin]
      simp [shifted, Int.sub_add_cancel]
    have valid : word ∈ gapWords .clear (width-2) := by
      apply (gapWords_mem _ _ _).mpr
      refine ⟨List.length_ofFn, (gapWordCheck_iff word 1).mpr ?_⟩
      rwa [equal]
    exact List.mem_map.mpr ⟨word,valid,equal⟩

theorem quietVisibleOutputRows_mem (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (target : Int → Bool) : target ∈ isolatedMiddleOutputRows width ↔
    QuietVisibleOutput rule width target :=
  (isolatedMiddleOutputRows_mem rule supported width target).trans
    (quietVisibleOutput_iff_isolated rule supported width target).symm

private def middlePreimageOfVisibleWord (visible : List Bool) : List Bool :=
  List.ofFn fun i : Fin (visible.length+2) => expandRow (finiteRowWord visible 1 false) i.val

/-- Test a visible output word, expand it, then synthesize a two-row initial state. -/
def synthIsolatedMiddleOutput (visible : List Bool) : Option ((Int → Bool) × (Int → Bool)) :=
  if gapWordCheck .clear visible then synthIsolatedMiddleRows (middlePreimageOfVisibleWord visible) else none

theorem synthIsolatedMiddleOutput_correct (visible : List Bool) (legal : gapWordCheck .clear visible = true) :
    ∃ lower upper : Int → Bool, synthIsolatedMiddleOutput visible = some (lower,upper) ∧
      (∀ x : Int, x < -1 ∨ (visible.length : Int)+2 < x → lower x = false ∧ upper x = false) ∧
      ∀ (rule : Rule), (rule = life ∨ rule = highLife) →
        step rule (separatedRows lower upper) = isolatedMiddleTarget (middlePreimageOfVisibleWord visible) ∧
        ∀ x : Int, evolve rule 2 (separatedRows lower upper) (x,0) = finiteRowWord visible 1 false x ∧
          evolve rule 2 (separatedRows lower upper) (x,2) = finiteRowWord visible 1 false x := by
  let target := finiteRowWord visible 1 false
  have shape : ErosionOutputSupported (visible.length+2) target := by
    intro x outside
    change finiteRowWord visible 1 false x = false
    rw [finiteRowWord_shifted_origin]
    exact finiteRowWord_supported visible (x-1) (by omega)
  have inversion : erodeRow (expandRow target) = target :=
    (shortGapFree_iff_fixed target).mp ((gapWordCheck_iff visible 1).mp legal)
  have exactWord : finiteRowWord (middlePreimageOfVisibleWord visible) 0 false = expandRow target :=
    finiteRowWord_tabulate _ _ (expandRow_supported shape)
  obtain ⟨lower,upper,compiled,finite,first⟩ :=
    synthIsolatedMiddleRows_correct (middlePreimageOfVisibleWord visible)
  refine ⟨lower,upper,?_,?_,?_⟩
  · simp [synthIsolatedMiddleOutput, legal, compiled]
  · simpa [middlePreimageOfVisibleWord] using finite
  · intro rule supported
    refine ⟨first rule supported,fun x => ?_⟩
    change step rule (step rule (separatedRows lower upper)) (x,0) = _ ∧
      step rule (step rule (separatedRows lower upper)) (x,2) = _
    rw [first rule supported, isolatedMiddle_as_threeRows, exactWord,
      (isolatedMiddle_visible_next rule supported _ x).1, (isolatedMiddle_visible_next rule supported _ x).2, inversion]
    exact ⟨rfl,rfl⟩

def fibonacci : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fibonacci (n+1) + fibonacci n

def gapCountCorrection (n : Nat) : Int :=
  ([(-1 : Int),-1,0,1,1,0][n % 6]?).getD 0

private theorem fibonacci_gap_recurrence (n : Nat) :
    fibonacci (n+8) + fibonacci (n+6) = 2*fibonacci (n+7) + fibonacci (n+4) := by
  have last : fibonacci (n+8) = fibonacci (n+7) + fibonacci (n+6) := rfl
  have before : fibonacci (n+7) = fibonacci (n+6) + fibonacci (n+5) := rfl
  have first : fibonacci (n+6) = fibonacci (n+5) + fibonacci (n+4) := rfl
  omega

private theorem gapCountCorrection_recurrence (n : Nat) :
    gapCountCorrection (n+4) + gapCountCorrection (n+2) =
      2*gapCountCorrection (n+3) + gapCountCorrection n := by
  have periodic : ∀ i : Fin 6,
      gapCountCorrection (i.val+4) + gapCountCorrection (i.val+2) =
        2*gapCountCorrection (i.val+3) + gapCountCorrection i.val := by decide
  have atResidue := periodic ⟨n%6, Nat.mod_lt _ (by decide)⟩
  simpa only [gapCountCorrection, Nat.mod_add_mod, Nat.mod_mod] using atResidue

/-- The number of words is one half of a Fibonacci number, up to a signed correction
    of magnitude one before division. The correction repeats every six lengths. -/
theorem gapCount_closed_form (n : Nat) :
    2*(gapCount .clear n : Int) = (fibonacci (n+4) : Int) + gapCountCorrection n := by
  induction n using Nat.strongRecOn with
  | ind n earlier =>
    by_cases first : n < 4
    · have small : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases small with rfl | rfl | rfl | rfl <;> decide
    · let k := n-4
      have atK : k+4 = n := by dsimp [k]; omega
      have p0 := earlier k (by omega)
      have p1 := earlier (k+1) (by omega)
      have p2 := earlier (k+2) (by omega)
      have p3 := earlier (k+3) (by omega)
      have count := gapCount_clear_recurrence k
      have fibs := fibonacci_gap_recurrence k
      have correction := gapCountCorrection_recurrence k
      rw [← atK]
      change 2*(gapCount .clear (k+4) : Int) = (fibonacci (k+8) : Int) + gapCountCorrection (k+4)
      change 2*(gapCount .clear (k+2) : Int) = (fibonacci (k+6) : Int) + gapCountCorrection (k+2) at p2
      change 2*(gapCount .clear (k+3) : Int) = (fibonacci (k+7) : Int) + gapCountCorrection (k+3) at p3
      omega

theorem isolatedMiddleClassCount_closed_form (width : Nat) :
    2*(isolatedMiddleClassCount width : Int) =
      (fibonacci (width-2+4) : Int) + gapCountCorrection (width-2) :=
  gapCount_closed_form (width-2)

end CVLab
