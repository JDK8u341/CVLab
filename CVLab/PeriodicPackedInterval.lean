import CVLab.PeriodicPackedSixth

namespace CVLab.PeriodicColumns.PackedFifthStrip

private def shift (f : BitVec w → BitVec w) (s : PackedSixth w) : PackedSixth w :=
  ⟨f s.front,f s.second,f s.third,f s.fourth,f s.fifth,f s.sixth⟩

def packedTick (high : Bool) (word : PackedSixth w) : PackedSixth w :=
  PackedSixth.next high (shift (· <<< 1) word) word (shift (· >>> 1) word)

def unpack (word : PackedSixth w) : Vector FifthColumn w :=
  Vector.ofFn fun i => (word.read i.val).outer

private theorem packedTick_exact (high : Bool) (word : PackedSixth w) :
    unpack (packedTick high word) = stepFifthPiece (planarRule high) (unpack word) := by
  have right (i : Nat) (within : i < w) :
      ((shift (· >>> 1) word).read i).outer = readFifthColumn (unpack word) ((i : Int)+1) := by
    by_cases room : i+1 < w
    · simp [shift,PackedSixth.read,BitVec.getLsbD_ushiftRight,readFifthColumn,unpack,
        BitVec.getLsbD_eq_getElem,room,
        show (0 : Int) ≤ (i : Int)+1 by omega,show (i : Int)+1 < w by omega,Nat.add_comm]
    · have away (x : BitVec w) : x.getLsbD (i+1) = false :=
        BitVec.getLsbD_ge _ _ (by omega)
      simp [shift,PackedSixth.read,BitVec.getLsbD_ushiftRight,readFifthColumn,
        show ¬ (0 ≤ (i : Int)+1 ∧ (i : Int)+1 < w) by omega,away,Nat.add_comm]
      rfl
  have left (i : Nat) (within : i < w) :
      ((shift (· <<< 1) word).read i).outer = readFifthColumn (unpack word) ((i : Int)-1) := by
    by_cases zero : i = 0
    · subst i
      simp [shift,PackedSixth.read,BitVec.getLsbD_shiftLeft,readFifthColumn]
      rfl
    · have loc : ((i : Int)-1).toNat = i-1 := by omega
      simp [shift,PackedSixth.read,BitVec.getLsbD_shiftLeft,readFifthColumn,unpack,
        within,show ¬ i < 1 by omega, show 0 ≤ (i : Int)-1 ∧ (i : Int)-1 < w by omega,loc]
  apply Vector.ext
  intro i within
  simp only [unpack,Vector.getElem_ofFn,packedTick,PackedSixth.next_read _ i within,stepFifthPiece]
  change FifthColumn.next (planarRule high) _ _ _ = FifthColumn.next (planarRule high) _ _ _
  rw [left i within,right i within]
  rfl

theorem unpack_iterate (high : Bool) (time : Nat) (word : PackedSixth w) :
    unpack (iterate (packedTick high) time word) =
      iterate (stepFifthPiece (planarRule high)) time (unpack word) := by
  induction time with
  | zero => rfl
  | succ time ih => rw [iterate,iterate,packedTick_exact,ih]

/-- Replay an isolated live interval starting at the low bit of the strip. -/
def packedIntervalReplay (high : Bool) (size width time : Nat) : PackedSixth size :=
  iterate (packedTick high) time ⟨BitVec.ofNat size (2^width-1),0,0,0,0,0⟩

theorem packedIntervalReplay_exact (high : Bool) (a : Int) (size width time : Nat)
    (fit : width ≤ size) (i : Fin size) :
    ((packedIntervalReplay high size width time).read i.val).outer =
      (fifthReplay (planarRule high) (liveInterval a (a+(width : Int)-1)) time).column (a+i.val) := by
  let seed := liveInterval a (a+(width : Int)-1)
  have initial : unpack (⟨BitVec.ofNat size (2^width-1),0,0,0,0,0⟩ : PackedSixth size) =
      (Vector.ofFn fun j : Fin size => seed (a+j.val)).map FifthColumn.seed := by
    apply Vector.ext
    intro j within
    simp only [unpack,PackedSixth.read,Vector.getElem_map,Vector.getElem_ofFn,FifthColumn.seed,
      BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one,decide_eq_true within,Bool.true_and,BitVec.getLsbD_zero]
    have bit : decide (j < width) = seed (a+j) := by
      simp only [seed,liveInterval,decide_eq_decide]
      omega
    rw [bit]
    simp only [show (0 : BitVec size).getLsbD j = false from BitVec.getLsbD_zero]
  have clipped : clipSeed seed a (a+(size : Int)-1) = seed := by
    funext x
    by_cases inside : a ≤ x ∧ x ≤ a+(size : Int)-1
    · simp only [clipSeed,if_pos inside]
    · simp only [clipSeed,if_neg inside]
      exact (decide_eq_false (by omega : ¬ (a ≤ x ∧ x ≤ a+(width : Int)-1))).symm
  have past := congrArg (fun v : Vector FifthColumn size => v[i.val])
    (unpack_iterate high time (⟨BitVec.ofNat size (2^width-1),0,0,0,0,0⟩ : PackedSixth size))
  rw [initial] at past
  simp only [unpack,Vector.getElem_ofFn] at past
  have read := runFifthPiece_exact (planarRule high) (ruleChoice high) seed a size time i
  rw [clipped] at read
  exact past.trans read

end CVLab.PeriodicColumns.PackedFifthStrip
