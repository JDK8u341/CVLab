import CVLab.PeriodicGapLayerCertificate

namespace CVLab.PeriodicColumns

/-- Depths are measured from zero at the leading moving line. -/
def ninthCutClock (high : Bool) (d : Nat) : Nat :=
  8 + (if 1 ≤ d then 1 else 0) + (if 3 ≤ d then 1 else 0) + (if 4 ≤ d then 2 else 0) +
    (if high ∧ 6 ≤ d then 1 else 0) + (if 7 ≤ d then (if high then 3 else 1) else 0) +
    (if 8 ≤ d then 1 else 0)

theorem ninthCutClock_monotone (high : Bool) (n m : Nat) (order : n ≤ m) :
    ninthCutClock high n ≤ ninthCutClock high m := by
  have grows (cut inc : Nat) : (if cut ≤ n then inc else 0) ≤ (if cut ≤ m then inc else 0) := by
    split <;> split <;> omega
  cases high
  · simp only [ninthCutClock,Bool.false_eq_true,false_and,if_false,Nat.add_zero]
    have one := grows 1 1
    have three := grows 3 1
    have four := grows 4 2
    have seven := grows 7 1
    have eight := grows 8 1
    omega
  · simp only [ninthCutClock,Bool.true_eq, true_and,if_true]
    have one := grows 1 1
    have three := grows 3 1
    have four := grows 4 2
    have six := grows 6 1
    have seven := grows 7 3
    have eight := grows 8 1
    omega

private theorem ninthClock_positive (high : Bool) (d : Nat) : 2 ≤ ninthCutClock high d := by
  unfold ninthCutClock
  omega

def ninthCutSlab (high : Bool) (d : Nat) : GapLayerSlab :=
  let time := ninthCutClock high d-1
  let radius := 8-d
  ⟨time,time-1,time-1+radius,radius+1,d,by
    have early := ninthClock_positive high d
    omega⟩

def ninthCutCheck (high : Bool) (d : Nat)
    (leftBits rightBits leftBlocks rightBlocks : Nat) : Prop :=
  let slab := ninthCutSlab high d
  gapCount .clear slab.left ≤ leftBlocks*2^leftBits ∧
  gapCount .clear slab.right ≤ rightBlocks*2^rightBits ∧
  ∀ a < leftBlocks, ∀ b < rightBlocks, gapSlabBlock high slab leftBits rightBits a b = 0

theorem ninthCutCheck_read
    (high : Bool) (d : Nat) (leftBits rightBits leftBlocks rightBlocks : Nat)
    (cert : ninthCutCheck high d leftBits rightBits leftBlocks rightBlocks)
    (row : Int → Bool) (origin z x : Int) (hole : row z = false) (lo : z ≤ x) (hi : x ≤ z+(8-d : Nat)) :
    evolve (planarRule high) (ninthCutClock high d) (rowSeed origin row)
      (x,origin-ninthCutClock high d+d) = false := by
  let slab := ninthCutSlab high d
  have early := ninthClock_positive high d
  let j : Fin slab.width := ⟨(x-z).toNat,by dsimp [slab,ninthCutSlab]; omega⟩
  have pos : z-(slab.left : Int)-1 = z-slab.time := by dsimp [slab,ninthCutSlab]; omega
  have exact := gapSlabBlock_sound high slab leftBits rightBits leftBlocks rightBlocks
    cert.1 cert.2.1 cert.2.2 row origin z z hole pos j
  have age : slab.time+1 = ninthCutClock high d := by dsimp [slab,ninthCutSlab]; omega
  have whereAt : z+(j.val : Int) = x := by dsimp [j]; omega
  rw [age,whereAt] at exact
  exact exact

end CVLab.PeriodicColumns
