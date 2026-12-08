import CVLab.PeriodicPackedInterval
import CVLab.PeriodicSixthPiece

namespace CVLab.PeriodicColumns

namespace PackedSixthStrip

open PackedFifthStrip (packedTick)

def unpack (word : PackedSixth w) : Vector SixthColumn w :=
  Vector.ofFn fun i => word.read i.val

private theorem packedTick_exact (high : Bool) (word : PackedSixth w) :
    unpack (packedTick high word) = stepSixthPiece high (unpack word) := by
  apply Vector.ext
  intro i within
  simp only [unpack,Vector.getElem_ofFn,packedTick,PackedSixth.next_read _ i within,stepSixthPiece,stepColumnPiece]
  have right :
      (PackedFifthStrip.shift (· >>> 1) word).read i =
        if fit : 0 ≤ (i : Int)+1 ∧ (i : Int)+1 < w then
          (unpack word)[((i : Int)+1).toNat]'((Int.toNat_lt fit.1).mpr fit.2)
        else SixthColumn.blank := by
    by_cases room : i+1 < w
    · have fit : 0 ≤ (i : Int)+1 ∧ (i : Int)+1 < w := by omega
      simp [PackedSixth.read,PackedFifthStrip.shift,BitVec.getLsbD_ushiftRight,unpack,fit,
        BitVec.getLsbD_eq_getElem,room,Nat.add_comm]
    · have noFit : ¬ (0 ≤ (i : Int)+1 ∧ (i : Int)+1 < w) := by omega
      have away (x : BitVec w) : x.getLsbD (i+1) = false := BitVec.getLsbD_ge _ _ (by omega)
      simp [PackedSixth.read,PackedFifthStrip.shift,BitVec.getLsbD_ushiftRight,noFit,away,Nat.add_comm,
        SixthColumn.blank,FifthColumn.seed]
  have left :
      (PackedFifthStrip.shift (· <<< 1) word).read i =
        if fit : 0 ≤ (i : Int)-1 ∧ (i : Int)-1 < w then
          (unpack word)[((i : Int)-1).toNat]'((Int.toNat_lt fit.1).mpr fit.2)
        else SixthColumn.blank := by
    by_cases zero : i = 0
    · subst i
      simp [PackedSixth.read,PackedFifthStrip.shift,BitVec.getLsbD_shiftLeft,SixthColumn.blank,FifthColumn.seed]
    · have fit : 0 ≤ (i : Int)-1 ∧ (i : Int)-1 < w := by omega
      have loc : ((i : Int)-1).toNat = i-1 := by omega
      simp [PackedSixth.read,PackedFifthStrip.shift,BitVec.getLsbD_shiftLeft,unpack,fit,loc,within,show ¬ i < 1 by omega]
  rw [left,right]
  rfl

private theorem unpack_iterate (high : Bool) (time : Nat) (word : PackedSixth w) :
    unpack (iterate (packedTick high) time word) =
      iterate (stepSixthPiece high) time (unpack word) := by
  induction time with
  | zero => rfl
  | succ n ih => rw [iterate,iterate,packedTick_exact,ih]

private def seedWord (size width pad : Nat) : PackedSixth size :=
  ⟨BitVec.ofNat size (2^width-1) <<< pad,0,0,0,0,0⟩

/-- Use a fixed blank halo around the live interval during warm-up. -/
def paddedReplay (high : Bool) (size width pad time : Nat) : PackedSixth size :=
  iterate (packedTick high) time (seedWord size width pad)

private theorem blank_cone (high : Bool) (row : Int → Bool) (time : Nat) (x : Int)
    (empty : ∀ z, x-(time : Int) ≤ z → z ≤ x+time → row z = false) :
    (sixthReplay (planarRule high) row time).column x = SixthColumn.blank := by
  let rule := planarRule high
  let noneHere : Int → Bool := fun _ => false
  have exactCone : sixthCone rule row time x = sixthCone rule noneHere time x := by
    unfold sixthCone
    apply congrArg (runColumnCone (SixthColumn.next rule) time)
    apply Vector.ext
    intro j within
    simp only [Vector.getElem_ofFn,empty (x-(time : Int)+j) (by omega) (by omega),noneHere]
  have fixed (n : Nat) : sixthReplay rule noneHere n = sixthSeed noneHere := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change sixthTick rule (sixthReplay rule noneHere n) = _
      rw [ih]
      cases high <;> rfl
  rw [← sixthCone_exact,exactCone,sixthCone_exact,fixed]
  rfl

theorem paddedReplay_exact (high : Bool) (a : Int) (size width pad time : Nat)
    (left : 10 ≤ pad) (right : pad+width+10 ≤ size) (i : Fin size) :
    (paddedReplay high size width pad time).read i.val =
      (sixthReplay (planarRule high) (liveInterval (a+pad) (a+pad+width-1)) time).column (a+i.val) := by
  let initial := liveInterval (a+pad) (a+pad+width-1)
  let rule := planarRule high
  have seed : unpack (seedWord size width pad) = cropSixth (sixthSeed initial) a size := by
    apply Vector.ext
    intro j within
    have cell :
        ((BitVec.ofNat size (2^width-1)) <<< pad).getLsbD j = initial (a+j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [initial,liveInterval,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one,
        decide_eq_true within,Bool.true_and,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
        decide_eq_false_iff_not]
      omega
    simp only [unpack,seedWord,PackedSixth.read,cropSixth,cropColumnPiece,Vector.getElem_ofFn,SixthRows.column,
      BitVec.getLsbD_zero,cell,sixthSeed,FifthRows.column,fifthSeed,movingSeed]
    simp only [show (0 : BitVec size).getLsbD j = false from BitVec.getLsbD_zero]
  have guard (z : Int) (outside : z ≤ a-1 ∨ a+size ≤ z) (n : Nat) :
      (sixthReplay rule initial n).column z = SixthColumn.blank := by
    by_cases late : 10 ≤ n
    · exact sixth_hole_column high initial z (decide_eq_false (by omega)) n late
    · exact blank_cone high initial n z (fun _ _ _ => decide_eq_false (by omega))
  have loop := iterateColumnPiece_exact (sixthTick rule) SixthRows.column
    (SixthColumn.next rule) SixthColumn.blank (sixthTick_column rule) (sixthSeed initial) a size
    (fun n => guard (a-1) (Or.inl (by omega)) n) (fun n => guard (a+size) (Or.inr (by omega)) n) time
  have packed := unpack_iterate high time (seedWord size width pad)
  rw [seed] at packed
  simpa only [unpack,Vector.getElem_ofFn,cropColumnPiece] using
    congrArg (fun v : Vector SixthColumn size => v[i.val]) (packed.trans loop)

end PackedSixthStrip

open PackedFifthStrip (packedTick)
open PackedSixthStrip (paddedReplay paddedReplay_exact)

private def marginMask (width age : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (2^(10+width+8-age)-1) &&&
    ~~~(BitVec.ofNat 64 (2^(10+age-8)-1))

private theorem marginMask_read (width age : Nat) (i : Fin 64) (after : 9 ≤ age) :
    (marginMask width age).getLsbD i.val =
      decide (10+age ≤ i.val+8 ∧ age+i.val+1 ≤ 10+width+8) := by
  have bound := i.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [marginMask,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_ofNat,
    decide_eq_true bound,Bool.true_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

private def noLive (word : PackedSixth 64) : Bool :=
  (word.front ||| word.second ||| word.third ||| word.fourth ||| word.fifth ||| word.sixth) == 0#64

private theorem noLive_exact (word : PackedSixth 64) (empty : noLive word = true) :
    word = ⟨0,0,0,0,0,0⟩ := by
  obtain ⟨a,b,c,d,e,f⟩ := word
  have fields : a = 0#64 ∧ b = 0#64 ∧ c = 0#64 ∧ d = 0#64 ∧ e = 0#64 ∧ f = 0#64 := by
    simpa only [noLive,beq_iff_eq,BitVec.or_eq_zero_iff,and_assoc] using empty
  rcases fields with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rfl

private def checkSlices (high : Bool) (width age : Nat) (word : PackedSixth 64) : Nat → Bool
  | 0 => noLive word
  | more+1 =>
    ((word.sixth &&& ~~~(marginMask width age)) == 0) &&
      checkSlices high width (age+1) (packedTick high word) more

private theorem check_support (high : Bool) (width age : Nat) (older : 9 ≤ age) (word : PackedSixth 64)
    (steps : Nat) (valid : checkSlices high width age word steps = true) (delta : Nat)
    (i : Fin 64) (lit : (iterate (packedTick high) delta word).sixth.getLsbD i.val = true) :
    10+age+delta ≤ i.val+8 ∧ age+delta+i.val+1 ≤ 10+width+8 := by
  induction steps generalizing age word delta with
  | zero =>
    rw [noLive_exact _ valid] at lit
    have zero (n : Nat) : iterate (packedTick high) n (⟨0,0,0,0,0,0⟩ : PackedSixth 64) =
        ⟨0,0,0,0,0,0⟩ := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterate,ih]
        cases high <;> rfl
    rw [zero] at lit
    exact False.elim (Bool.false_ne_true ((BitVec.getLsbD_zero (i := i.val)).symm.trans lit))
  | succ steps ih =>
    have both := Bool.and_eq_true_iff.mp valid
    cases delta with
    | zero =>
      have bit := congrArg (fun w : BitVec 64 => w.getLsbD i.val) (beq_iff_eq.mp both.1)
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and,
        marginMask_read _ _ _ older,BitVec.getLsbD_zero] at bit
      change word.sixth.getLsbD i.val = true at lit
      simpa [lit] using bit
    | succ delta =>
      have shifted : iterate (packedTick high) (delta+1) word =
          iterate (packedTick high) delta (packedTick high word) := by
        simpa only [iterate,Nat.add_comm 1 delta] using iterate_split (packedTick high) 1 delta word
      rw [shifted] at lit
      simpa only [Nat.add_right_comm age 1 delta,Nat.add_assoc] using
        ih (age+1) (by omega) (packedTick high word) both.2 delta lit

private def terminalCheck (high : Bool) (width : Nat) : Bool :=
  checkSlices high width 9 (paddedReplay high 64 width 10 9) 19

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem terminal_checked (high : Bool) (width : Fin 43) : terminalCheck high width.val = true := by
  have a : ∀ w : Fin 7, terminalCheck high w.val = true := by revert high; decide +kernel
  have b : ∀ w : Fin 7, terminalCheck high (w.val+7) = true := by revert high; decide +kernel
  have c : ∀ w : Fin 7, terminalCheck high (w.val+14) = true := by revert high; decide +kernel
  have d : ∀ w : Fin 7, terminalCheck high (w.val+21) = true := by revert high; decide +kernel
  have e : ∀ w : Fin 7, terminalCheck high (w.val+28) = true := by revert high; decide +kernel
  have f : ∀ w : Fin 7, terminalCheck high (w.val+35) = true := by revert high; decide +kernel
  have top : terminalCheck high 42 = true := by cases high <;> decide +kernel
  have bound := width.isLt
  by_cases before : width.val < 7
  · exact a ⟨width.val,before⟩
  by_cases before' : width.val < 14
  · simpa only [show width.val-7+7 = width.val by omega] using b ⟨width.val-7,by omega⟩
  by_cases before'' : width.val < 21
  · simpa only [show width.val-14+14 = width.val by omega] using c ⟨width.val-14,by omega⟩
  by_cases before₃ : width.val < 28
  · simpa only [show width.val-21+21 = width.val by omega] using d ⟨width.val-21,by omega⟩
  by_cases before₄ : width.val < 35
  · simpa only [show width.val-28+28 = width.val by omega] using e ⟨width.val-28,by omega⟩
  by_cases before₅ : width.val < 42
  · simpa only [show width.val-35+35 = width.val by omega] using f ⟨width.val-35,by omega⟩
  · rwa [show width.val = 42 by omega]

/-- The terminal certificate verifies the same eight-column margin for
    the sixth line, including all ages after the strip goes dark. -/
theorem sixthTerminal_support (high : Bool) (a : Int) (width t : Nat) (x : Int)
    (bounded : width ≤ 42) (inside : a ≤ x ∧ x < a+width)
    (lit : (sixthReplay (planarRule high) (liveInterval a (a+(width : Int)-1)) t).2 x = true) :
    a+(t : Int)-8 ≤ x ∧ x ≤ a+width-1-t+8 := by
  by_cases early : t < 9
  · omega
  let i : Fin 64 := ⟨10+(x-a).toNat,by omega⟩
  have exactAt := congrArg SixthColumn.sixth
    (paddedReplay_exact high (a-10) 64 width 10 t (by omega) (by omega) i)
  have left : a-10+(10 : Nat) = a := by omega
  have whereAt : a-10+(i.val : Int) = x := by dsimp [i]; omega
  rw [left,whereAt] at exactAt
  have actual : (paddedReplay high 64 width 10 t).sixth.getLsbD i.val = true := exactAt.trans lit
  have valid := terminal_checked high ⟨width,by omega⟩
  have bitAt : (iterate (packedTick high) (t-9) (paddedReplay high 64 width 10 9)).sixth.getLsbD i.val = true := by
    unfold paddedReplay at actual ⊢
    rw [← iterate_split,show 9+(t-9) = t by omega]
    exact actual
  have bound := check_support high width 9 (by decide) _ 19 valid (t-9) i bitAt
  dsimp [i] at bound
  omega

end CVLab.PeriodicColumns
