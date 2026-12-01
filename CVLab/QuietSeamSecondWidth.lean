import CVLab.QuietSeamSecondPeriod

namespace CVLab.CausalColumnSeam.SecondCut

private def unpackOne (word : Fin 128) (i : Nat) : Row := if word.val.testBit i then 1 else 0

private def ready (high : Bool) (rows : Fin 5 → Row) : Bool := clear high (fun _ => false) rows && pulse high (fun _ => false) rows

private theorem oneColumn_words : ∀ (high : Bool) (word : Fin 128),
    ¬ (ready high (streamFrame (unpackOne word) 0) = true ∧
       ready high (streamFrame (unpackOne word) 1) = true ∧ ready high (streamFrame (unpackOne word) 2) = true) := by
  decide +kernel

private theorem oneColumn_three (high : Bool) (rows : Int → Row) (middle : Int)
    (narrow : ∀ j, (rows j).val < 2) :
    ¬ (∀ j, middle-1 ≤ j → j ≤ middle+1 → ready high (window rows j) = true) := by
  intro all
  let value (i : Nat) := (rows (middle+(i : Int)-3)).val == 1
  let word : Fin 128 := ⟨packBits value 0 7,packBits_bound value 7⟩
  have sample (i : Nat) (fits : i < 7) : unpackOne word i = rows (middle+(i : Int)-3) := by
    have bit : word.val.testBit i = value i := by simp [word,testBit_packBits,fits]
    unfold unpackOne
    rw [bit]
    have valid := narrow (middle+(i : Int)-3)
    have possibilities : (rows (middle+(i : Int)-3)).val = 0 ∨ (rows (middle+(i : Int)-3)).val = 1 := by omega
    rcases possibilities with zero | one
    · simp only [value,zero,show ((0 : Nat) == 1) = false by decide,Bool.false_eq_true,if_false]
      exact Fin.ext zero.symm
    · simp only [value,one,beq_self_eq_true,if_true]
      exact Fin.ext one.symm
  have frames (i : Nat) (fits : i ≤ 2) : streamFrame (unpackOne word) i = window rows (middle+(i : Int)-1) := by
    funext j
    have size := j.isLt
    unfold streamFrame window
    rw [sample _ (by omega)]
    simp only [Int.natCast_add]
    congr 1
    omega
  apply oneColumn_words high word
  refine ⟨?_,?_,?_⟩
  · rw [frames 0 (by decide)]
    exact all _ (by omega) (by omega)
  · rw [frames 1 (by decide)]
    exact all _ (by omega) (by omega)
  · rw [frames 2 (by decide)]
    exact all _ (by omega) (by omega)

theorem oneColumn_fails (high : Bool) (tail : Nat) (positive : 0 < tail) (rows : Int → Row)
    (narrow : ∀ j, (rows j).val < 2)
    (quiet : ∀ j, -(tail : Int) ≤ j → j ≤ (tail : Int) → clear high (window (fun _ => false) j) (window rows j) = true) :
    evolve (probeRule high) (2+tail) (seed (fun _ => false) rows) (2+(tail : Int),0) = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  have cleared : ∀ j, (0 : Int)-(tail : Int) ≤ j → j ≤ (0 : Int)+(tail : Int) →
      clear high (window (fun _ => false) j) (window rows j) = true := fun j lo hi => quiet j (by omega) (by omega)
  have lights := (quiet_second_exact high tail (fun _ => false) rows 0 cleared).mp live
  apply oneColumn_three high rows 0 narrow
  intro j lo hi
  exact Bool.and_eq_true_iff.mpr ⟨quiet j (by omega) (by omega),lights j (by omega) (by omega)⟩

def oneColumnSeedRows (j : Int) : Row := if -1 ≤ j ∧ j ≤ 2 then 1 else 0

theorem oneColumn_at_two (high : Bool) :
    clear high (window (fun _ => false) 0) (window oneColumnSeedRows 0) = true ∧
    evolve (probeRule high) 2 (seed (fun _ => false) oneColumnSeedRows) (2,0) = true := by
  have atTwo := cell_exact high (fun _ => false) oneColumnSeedRows 2 0 (by decide)
  change evolve (probeRule high) 2 (seed (fun _ => false) oneColumnSeedRows) (2,0) = _ at atTwo
  rw [atTwo]
  cases high <;> decide +kernel

end CVLab.CausalColumnSeam.SecondCut
