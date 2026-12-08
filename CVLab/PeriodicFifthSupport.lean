import CVLab.PeriodicFifthMemory
import CVLab.PeriodicPackedSixth

namespace CVLab.PeriodicColumns

private def marginCheck (age : Nat) (columns : Vector FifthColumn width) : Bool :=
  (List.finRange width).all fun i =>
    !columns[i.val].fifth || decide (age ≤ i.val+8 ∧ age+i.val+1 ≤ width+8)

private theorem marginCheck_support (age : Nat) (columns : Vector FifthColumn width)
    (checked : marginCheck age columns = true) (i : Fin width) (lit : columns[i.val].fifth = true) :
    age ≤ i.val+8 ∧ age+i.val+1 ≤ width+8 := by
  have result := List.all_eq_true.mp checked i (mem_finRange i)
  simpa only [lit,Bool.not_true,Bool.false_or,decide_eq_true_eq] using result

/-- Check each time slice once, passing the current finite piece to the next check. -/
private def checkSlices (rule : Rule) (age : Nat) (columns : Vector FifthColumn width) : Nat → Bool
  | 0 => true
  | steps+1 => marginCheck age columns && checkSlices rule (age+1) (stepFifthPiece rule columns) steps

private theorem checkSlices_support (rule : Rule) (age : Nat) (columns : Vector FifthColumn width)
    (steps : Nat) (checked : checkSlices rule age columns steps = true) (delta : Nat) (within : delta < steps)
    (i : Fin width) (lit : (iterate (stepFifthPiece rule) delta columns)[i.val].fifth = true) :
    age+delta ≤ i.val+8 ∧ age+delta+i.val+1 ≤ width+8 := by
  induction steps generalizing age columns delta with
  | zero => omega
  | succ steps ih =>
    have both := Bool.and_eq_true_iff.mp checked
    cases delta with
    | zero => exact marginCheck_support age columns both.1 i lit
    | succ delta =>
      have shifted : iterate (stepFifthPiece rule) (delta+1) columns =
          iterate (stepFifthPiece rule) delta (stepFifthPiece rule columns) := by
        simpa only [iterate, Nat.add_comm 1 delta] using iterate_split (stepFifthPiece rule) 1 delta columns
      rw [shifted] at lit
      simpa only [Nat.add_right_comm age 1 delta, Nat.add_assoc] using
        ih (age+1) (stepFifthPiece rule columns) both.2 delta (by omega) lit

private def PackedSixth.shift (f : BitVec w → BitVec w) (s : PackedSixth w) : PackedSixth w :=
  ⟨f s.front,f s.second,f s.third,f s.fourth,f s.fifth,f s.sixth⟩

private def packedTick (high : Bool) (word : PackedSixth w) : PackedSixth w :=
  PackedSixth.next high (word.shift (· <<< 1)) word (word.shift (· >>> 1))

private def unpack (word : PackedSixth w) : Vector FifthColumn w :=
  Vector.ofFn fun i => (word.read i.val).outer

private theorem packedTick_exact (high : Bool) (word : PackedSixth w) :
    unpack (packedTick high word) = stepFifthPiece (planarRule high) (unpack word) := by
  have right (i : Nat) (within : i < w) :
      ((word.shift (· >>> 1)).read i).outer = readFifthColumn (unpack word) ((i : Int)+1) := by
    by_cases room : i+1 < w
    · simp [PackedSixth.shift,PackedSixth.read,BitVec.getLsbD_ushiftRight,readFifthColumn,unpack,
        BitVec.getLsbD_eq_getElem,room,
        show (0 : Int) ≤ (i : Int)+1 by omega,show (i : Int)+1 < w by omega,Nat.add_comm]
    · have away (x : BitVec w) : x.getLsbD (i+1) = false :=
        BitVec.getLsbD_ge _ _ (by omega)
      simp [PackedSixth.shift,PackedSixth.read,BitVec.getLsbD_ushiftRight,readFifthColumn,
        show ¬ (0 ≤ (i : Int)+1 ∧ (i : Int)+1 < w) by omega,away,Nat.add_comm]
      rfl
  have left (i : Nat) (within : i < w) :
      ((word.shift (· <<< 1)).read i).outer = readFifthColumn (unpack word) ((i : Int)-1) := by
    by_cases zero : i = 0
    · subst i
      simp [PackedSixth.shift,PackedSixth.read,BitVec.getLsbD_shiftLeft,readFifthColumn]
      rfl
    · have loc : ((i : Int)-1).toNat = i-1 := by omega
      simp [PackedSixth.shift,PackedSixth.read,BitVec.getLsbD_shiftLeft,readFifthColumn,unpack,
        within,show ¬ i < 1 by omega, show 0 ≤ (i : Int)-1 ∧ (i : Int)-1 < w by omega,loc]
  apply Vector.ext
  intro i within
  simp only [unpack,Vector.getElem_ofFn,packedTick,PackedSixth.next_read _ i within,stepFifthPiece]
  change FifthColumn.next (planarRule high) _ _ _ = FifthColumn.next (planarRule high) _ _ _
  rw [left i within,right i within]
  rfl

private def packedSeed (width : Nat) : PackedSixth width :=
  ⟨~~~(0 : BitVec width),0,0,0,0,0⟩

private theorem unpack_seed (width : Nat) :
    unpack (packedSeed width) = (Vector.replicate width true).map FifthColumn.seed := by
  apply Vector.ext
  intro i within
  simp [unpack,packedSeed,PackedSixth.read,FifthColumn.seed,BitVec.getLsbD_not,within]

private theorem unpack_iterate (high : Bool) (time : Nat) (word : PackedSixth w) :
    unpack (iterate (packedTick high) time word) =
      iterate (stepFifthPiece (planarRule high)) time (unpack word) := by
  induction time with
  | zero => rfl
  | succ time ih => rw [iterate,iterate,packedTick_exact,ih]

private def marginMask (width age : Nat) : BitVec width :=
  let interiorEnd := width+8-age
  let interiorStart := age-8
  BitVec.ofNat width (2^interiorEnd-1) &&& ~~~(BitVec.ofNat width (2^interiorStart-1))

private theorem marginMask_read (width age : Nat) (i : Fin width) (older : 9 ≤ age) :
    (marginMask width age).getLsbD i.val = decide (age ≤ i.val+8 ∧ age+i.val+1 ≤ width+8) := by
  have bound := i.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [marginMask,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_ofNat,
    decide_eq_true bound,Bool.true_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

private def packedCheck (high : Bool) (age : Nat) (word : PackedSixth width) : Nat → Bool
  | 0 => (word.front ||| word.second ||| word.third ||| word.fourth ||| word.fifth) == 0
  | steps+1 =>
    ((word.fifth &&& ~~~(marginMask width age)) == 0) &&
      packedCheck high (age+1) (packedTick high word) steps

private theorem blank_unpack (word : PackedSixth width) (empty : packedCheck false 0 word 0 = true) :
    unpack word = Vector.replicate width (FifthColumn.seed false) := by
  apply Vector.ext
  intro i within
  have zero := congrArg (fun word : BitVec width => word.getLsbD i)
    (beq_iff_eq.mp empty : (word.front ||| word.second ||| word.third ||| word.fourth ||| word.fifth) = 0)
  dsimp only at zero
  rw [show (0 : BitVec width).getLsbD i = false from BitVec.getLsbD_zero] at zero
  simp only [BitVec.getLsbD_or,Bool.or_eq_false_iff] at zero
  simp only [unpack,Vector.getElem_ofFn,Vector.getElem_replicate,PackedSixth.read,
    zero.1.1.1.1,zero.1.1.1.2,zero.1.1.2,zero.1.2,zero.2,FifthColumn.seed]

private theorem stepBlank (high : Bool) (width : Nat) :
    stepFifthPiece (planarRule high) (Vector.replicate width (FifthColumn.seed false)) =
      Vector.replicate width (FifthColumn.seed false) := by
  have read (j : Int) : readFifthColumn (Vector.replicate width (FifthColumn.seed false)) j =
      FifthColumn.seed false := by
    unfold readFifthColumn
    split
    · simp
    · rfl
  apply Vector.ext
  intro i within
  simp only [stepFifthPiece,Vector.getElem_ofFn,Vector.getElem_replicate,read]
  cases high <;> rfl

private theorem packedCheck_support (high : Bool) (age : Nat) (older : 9 ≤ age) (word : PackedSixth width)
    (steps : Nat) (valid : packedCheck high age word steps = true) (delta : Nat)
    (i : Fin width) (lit : (iterate (packedTick high) delta word).fifth.getLsbD i.val = true) :
    age+delta ≤ i.val+8 ∧ age+delta+i.val+1 ≤ width+8 := by
  induction steps generalizing age word delta with
  | zero =>
    have exact := unpack_iterate high delta word
    rw [blank_unpack word valid] at exact
    have fixed (n : Nat) : iterate (stepFifthPiece (planarRule high)) n
        (Vector.replicate width (FifthColumn.seed false)) = Vector.replicate width (FifthColumn.seed false) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate,ih,stepBlank]
    rw [fixed] at exact
    have bit := congrArg (fun v : Vector FifthColumn width => v[i.val].fifth) exact
    simp only [unpack,Vector.getElem_ofFn,PackedSixth.read,Vector.getElem_replicate,FifthColumn.seed] at bit
    rw [bit] at lit
    contradiction
  | succ steps ih =>
    have both := Bool.and_eq_true_iff.mp valid
    cases delta with
    | zero =>
      have bit := congrArg (fun w : BitVec width => w.getLsbD i.val) (beq_iff_eq.mp both.1)
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and,
        marginMask_read _ _ _ older,BitVec.getLsbD_zero] at bit
      change word.fifth.getLsbD i.val = true at lit
      simpa [lit] using bit
    | succ delta =>
      have shifted : iterate (packedTick high) (delta+1) word =
          iterate (packedTick high) delta (packedTick high word) := by
        simpa only [iterate, Nat.add_comm 1 delta] using iterate_split (packedTick high) 1 delta word
      rw [shifted] at lit
      simpa only [Nat.add_right_comm age 1 delta, Nat.add_assoc] using
        ih (age+1) (by omega) (packedTick high word) both.2 delta lit

private def isolatedCheck (high : Bool) (width : Nat) : Bool :=
  packedCheck high 9 (iterate (packedTick high) 9 (packedSeed width)) 19

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem isolated_checked (high : Bool) (width : Fin 43) : isolatedCheck high width.val = true := by
  have block₁ : ∀ (w : Fin 7), isolatedCheck high (w.val+1) = true := by
    revert high
    decide +kernel
  have block₂ : ∀ (w : Fin 7), isolatedCheck high (w.val+8) = true := by
    revert high
    decide +kernel
  have block₃ : ∀ (w : Fin 7), isolatedCheck high (w.val+15) = true := by
    revert high
    decide +kernel
  have block₄ : ∀ (w : Fin 7), isolatedCheck high (w.val+22) = true := by
    revert high
    decide +kernel
  have block₅ : ∀ (w : Fin 7), isolatedCheck high (w.val+29) = true := by
    revert high
    decide +kernel
  have block₆ : ∀ (w : Fin 7), isolatedCheck high (w.val+36) = true := by
    revert high
    decide +kernel
  have within := width.isLt
  by_cases zero : width.val = 0
  · rw [zero]
    cases high <;> rfl
  by_cases bound : width.val < 8
  · simpa only [show width.val-1+1 = width.val by omega] using block₁ ⟨width.val-1,by omega⟩
  by_cases bound' : width.val < 15
  · simpa only [show width.val-8+8 = width.val by omega] using block₂ ⟨width.val-8,by omega⟩
  by_cases bound'' : width.val < 22
  · simpa only [show width.val-15+15 = width.val by omega] using block₃ ⟨width.val-15,by omega⟩
  by_cases bound''' : width.val < 29
  · simpa only [show width.val-22+22 = width.val by omega] using block₄ ⟨width.val-22,by omega⟩
  by_cases bound₄ : width.val < 36
  · simpa only [show width.val-29+29 = width.val by omega] using block₅ ⟨width.val-29,by omega⟩
  · simpa only [show width.val-36+36 = width.val by omega] using block₆ ⟨width.val-36,by omega⟩

/-- The terminal isolated-run check covers exactly the bounded range used
after removing the wide cycles. -/
theorem fifthTerminal_support (high : Bool) (a : Int) (width t : Nat) (x : Int)
    (bounded : width ≤ 42) (inside : a ≤ x ∧ x < a+width)
    (lit : (fifthReplay (planarRule high) (liveInterval a (a+(width : Int)-1)) t).2 x = true) :
    a+(t : Int)-8 ≤ x ∧ x ≤ a+width-1-t+8 := by
  by_cases early : t < 9
  · omega
  let rule := planarRule high
  let i : Fin width := ⟨(x-a).toNat,by omega⟩
  have coord : a+(i.val : Int) = x := by dsimp [i]; omega
  have seed : clipSeed (fun _ => true) a (a+(width : Int)-1) =
      liveInterval a (a+(width : Int)-1) := by
    funext y
    by_cases inside : a ≤ y ∧ y ≤ a+(width : Int)-1 <;> simp [clipSeed,liveInterval,inside]
  have exactAt := congrArg FifthColumn.fifth (runFifthPiece_exact rule (ruleChoice high)
    (fun _ => true) a width t i)
  have cells : (Vector.ofFn fun _ : Fin width => true) = Vector.replicate width true := by
    ext j
    simp
  rw [cells,seed,coord] at exactAt
  change (runFifthPiece rule (Vector.replicate width true) t)[i.val].fifth = _ at exactAt
  have trajectory (n : Nat) :
      unpack (iterate (packedTick high) n (packedSeed width)) =
        runFifthPiece rule (Vector.replicate width true) n := by
    rw [unpack_iterate,unpack_seed]
    rfl
  have watched := congrArg (fun columns : Vector FifthColumn width => columns[i.val].fifth) (trajectory t)
  simp only [unpack,Vector.getElem_ofFn,PackedSixth.read] at watched
  have packedLit := watched.trans (exactAt.trans lit)
  have checked : isolatedCheck high width = true := isolated_checked high ⟨width,by omega⟩
  have result := packedCheck_support high 9 (by decide) _ 19 checked (t-9) i
    (by rw [← iterate_split,show 9+(t-9) = t by omega]; exact packedLit)
  change 9+(t-9) ≤ i.val+8 ∧ 9+(t-9)+i.val+1 ≤ width+8 at result
  omega

private def pulseCheck (run : FifthRunProgram) (high : Bool) (steps : Nat) : Bool :=
  checkSlices (planarRule high) 9 (run.afterExchange high 3) steps

set_option maxRecDepth 4096 in
private theorem small_pulses_checked (high left right : Bool) :
    pulseCheck ⟨0,5,left,right⟩ high 1 = true ∧ pulseCheck ⟨0,7,left,right⟩ high 3 = true := by
  revert high left right
  decide +kernel

/-- The two widths that can still depend on their boundary pulses at
age nine satisfy the same margin, for every choice of both bits. -/
theorem FifthRunProgram.unsettled_support (run : FifthRunProgram) (high : Bool) (t : Nat) (i : Fin run.width)
    (old : 9 ≤ t) (unsettled : t < fifthPortsSettled run.width) (lit : run.read high t i = true) :
    t ≤ i.val+8 ∧ t+i.val+1 ≤ run.width+8 := by
  have valid : pulseCheck run high (fifthPortsSettled run.width-9) = true := by
    obtain ⟨a,width,left,right⟩ := run
    have casesWidth : width = 5 ∨ width = 7 := by
      simp only [fifthPortsSettled] at unsettled
      repeat' first | omega | split at unsettled
    rcases casesWidth with rfl | rfl
    · exact (small_pulses_checked high left right).1
    · exact (small_pulses_checked high left right).2
  have active : ¬ fifthRunExpiry run.width ≤ t := by
    intro late
    simp [FifthRunProgram.read,late] at lit
  simp only [FifthRunProgram.read,if_neg active,show ¬ t < 6 by omega,if_false] at lit
  have splitTime : run.afterExchange high (t-6) =
      iterate (stepFifthPiece (planarRule high)) (t-9) (run.afterExchange high 3) := by
    unfold FifthRunProgram.afterExchange
    rw [← iterate_split,show 3+(t-9) = t-6 by omega]
  rw [splitTime] at lit
  have result := checkSlices_support (planarRule high) 9 _ _ valid (t-9) (by omega) i lit
  omega

end CVLab.PeriodicColumns
