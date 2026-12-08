import CVLab.FrontFifthAppend

namespace CVLab.FrontFifth.History

open PeriodicColumns

private structure Separated where
  leftLo : Int
  leftHi : Int
  rightLo : Int
  rightHi : Int
  gap : leftHi+1 < rightLo

private def Separated.row (p : Separated) (x : Int) : Bool :=
  liveInterval p.leftLo p.leftHi x || liveInterval p.rightLo p.rightHi x

private def Separated.clipLeft (p : Separated) (bound : Int) : Separated :=
  ⟨max bound p.leftLo,p.leftHi,max bound p.rightLo,p.rightHi,
    Int.lt_of_lt_of_le p.gap (Int.le_max_right ..)⟩

private def Separated.rightRun (p : Separated) (nonempty : p.rightLo ≤ p.rightHi) :
    FrontPair.Run p.row := by
  have gap := p.gap
  refine ⟨p.rightLo,p.rightHi,?_,?_,?_⟩
  · intro z lower upper
    simp only [Separated.row,liveInterval,
      decide_eq_true (show p.rightLo ≤ z ∧ z ≤ p.rightHi from ⟨lower,upper⟩),Bool.or_true]
  · simp only [Separated.row,liveInterval,
      decide_eq_false (by omega : ¬ (p.leftLo ≤ p.rightLo-1 ∧ p.rightLo-1 ≤ p.leftHi)),
      decide_eq_false (by omega : ¬ (p.rightLo ≤ p.rightLo-1 ∧ p.rightLo-1 ≤ p.rightHi))]
    rfl
  · simp only [Separated.row,liveInterval,
      decide_eq_false (by omega : ¬ (p.leftLo ≤ p.rightHi+1 ∧ p.rightHi+1 ≤ p.leftHi)),
      decide_eq_false (by omega : ¬ (p.rightLo ≤ p.rightHi+1 ∧ p.rightHi+1 ≤ p.rightHi))]
    rfl

private def Separated.locate (p : Separated) (x : Int) : FrontStream.Located p.row x := by
  have gap := p.gap
  by_cases left : p.leftLo ≤ x ∧ x ≤ p.leftHi
  · refine .live ⟨p.leftLo,p.leftHi,?_,?_,?_⟩ left
    · intro z lower upper
      simp only [Separated.row,liveInterval,
        decide_eq_true (show p.leftLo ≤ z ∧ z ≤ p.leftHi from ⟨lower,upper⟩),Bool.true_or]
    · simp only [Separated.row,liveInterval,decide_eq_false (by omega : ¬ (p.leftLo ≤ p.leftLo-1 ∧ p.leftLo-1 ≤ p.leftHi)),
        decide_eq_false (by omega : ¬ (p.rightLo ≤ p.leftLo-1 ∧ p.leftLo-1 ≤ p.rightHi))]
      rfl
    · simp only [Separated.row,liveInterval,decide_eq_false (by omega : ¬ (p.leftLo ≤ p.leftHi+1 ∧ p.leftHi+1 ≤ p.leftHi)),
        decide_eq_false (by omega : ¬ (p.rightLo ≤ p.leftHi+1 ∧ p.leftHi+1 ≤ p.rightHi))]
      rfl
  · by_cases right : p.rightLo ≤ x ∧ x ≤ p.rightHi
    · exact .live (p.rightRun (by omega)) right
    · exact .dead (by simp [Separated.row,liveInterval,left,right])

private def Code.earlierBounds (c : Code t) (late : 12 ≤ t) : Int × Int :=
  match c with
  | .inr ⟨_,some (left,right)⟩ => ((left.val : Int)-2*(t : Int),(right.val : Int)-8)
  | _ =>
    let n : Int := (Code.suffix c late).val
    (-n-1,-n-2)

private theorem Code.earlier_gap (c : Code t) (late : 12 ≤ t) :
    (Code.earlierBounds c late).2+1 < -((Code.suffix c late).val : Int) := by
  cases c with
  | inl len => simp [Code.earlierBounds]; omega
  | inr short =>
    obtain ⟨count,run⟩ := short
    cases run with
    | none => simp [Code.earlierBounds]; omega
    | some pair =>
      obtain ⟨left,right⟩ := pair
      have bound := right.isLt
      change (right.val : Int)-8+1 < -(count.val : Int)
      omega

private theorem Code.representative_intervals (c : Code t) (late : 12 ≤ t) (x : Int) :
    Code.representative t c x =
      (liveInterval (Code.earlierBounds c late).1 (Code.earlierBounds c late).2 x ||
        canonical (Code.suffix c late).val x) := by
  cases c with
  | inl len =>
    simp only [Code.earlierBounds,Code.representative,Code.suffix,liveInterval,
      decide_eq_false (show ¬ (-((len.val+7 : Nat) : Int)-1 ≤ x ∧ x ≤ -((len.val+7 : Nat) : Int)-2) by omega),
      Bool.false_or]
  | inr short =>
    obtain ⟨count,run⟩ := short
    cases run with
    | none =>
      simp [Code.earlierBounds,Code.representative,Code.suffix,liveInterval,
        show ¬ (-(count.val : Int)-1 ≤ x ∧ x ≤ -(count.val : Int)-2) by omega]
    | some pair => cases pair; rfl

private def Code.appendParts (c : Code t) (late : 12 ≤ t) (bit : Bool) (n : Nat) : Separated :=
  let older := Code.earlierBounds c late
  let count : Int := (Code.suffix c late).val
  ⟨older.1-n,older.2-n,-count-n,if bit then -1 else -(n : Int)-1,
    by have gap := Code.earlier_gap c late; dsimp [older,count]; omega⟩

private theorem Code.appendParts_exact (c : Code t) (late : 12 ≤ t) (bit : Bool) (n : Nat)
    (x : Int) (past : x < 0) :
    afterSegment (Code.representative t c) (fun _ => bit) n x = (Code.appendParts c late bit n).row x := by
  have shiftLeft : liveInterval (Code.earlierBounds c late).1 (Code.earlierBounds c late).2 ((n : Int)+x) =
      liveInterval ((Code.earlierBounds c late).1-n) ((Code.earlierBounds c late).2-n) x := by
    simp only [liveInterval,decide_eq_decide]
    omega
  by_cases earlier : (n : Int)+x < 0
  · rw [afterSegment,if_pos earlier,Code.representative_intervals,shiftLeft]
    simp only [Code.appendParts,Separated.row,canonical,liveInterval]
    congr 1
    cases bit <;> simp only [Bool.false_eq_true,if_false,if_true,decide_eq_decide] <;> omega
  · have gap := Code.earlier_gap c late
    have leftDark : liveInterval ((Code.earlierBounds c late).1-n) ((Code.earlierBounds c late).2-n) x = false :=
      decide_eq_false (by omega)
    have rightLive : liveInterval (-((Code.suffix c late).val : Int)-n) (-1) x = true := by
      exact decide_eq_true (by omega)
    have rightDark : liveInterval (-((Code.suffix c late).val : Int)-n) (-(n : Int)-1) x = false :=
      decide_eq_false (by omega)
    rw [afterSegment,if_neg earlier]
    cases bit <;> simp [Code.appendParts,Separated.row,leftDark,rightLive,rightDark]

private theorem Code.appendParts_clip (c : Code t) (late : 12 ≤ t) (bit : Bool) (n : Nat) :
    olderView t (afterSegment (Code.representative t c) (fun _ => bit) n) =
      ((Code.appendParts c late bit n).clipLeft (-2*(t : Int))).row := by
  funext x
  let p := Code.appendParts c late bit n
  have rightNeg : p.rightHi < 0 := by
    cases bit <;> simp [p,Code.appendParts] <;> omega
  have leftNeg : p.leftHi < 0 := by
    have gap := p.gap
    have lower : p.rightLo ≤ 0 := by dsimp [p,Code.appendParts]; omega
    omega
  have window : ((-8 : Int)-(↑(2*t-8) : Int) ≤ x ∧ x ≤ (-8 : Int)+(↑(2*t-8) : Int)) ↔
      (-2*(t : Int) ≤ x ∧ x ≤ 2*(t : Int)-16) := by
    omega
  unfold olderView FrontStream.clipped
  change _ = (p.clipLeft (-2*(t : Int))).row x
  by_cases past : x < 0
  · rw [FrontPair.join,if_pos past,Code.appendParts_exact c late bit n x past]
    have within : x ≤ 2*(t : Int)-16 := by omega
    by_cases lower : -2*(t : Int) ≤ x
    · rw [if_pos (window.mpr ⟨lower,within⟩)]
      change p.row x = (p.clipLeft (-2*(t : Int))).row x
      have preserve (lo hi : Int) : liveInterval lo hi x = liveInterval (max (-2*(t : Int)) lo) hi x := by
        simp only [liveInterval,decide_eq_decide]
        omega
      simp only [Separated.clipLeft,Separated.row,preserve p.leftLo p.leftHi,preserve p.rightLo p.rightHi]
    · rw [if_neg (fun h => lower (window.mp h).1)]
      have dead (lo hi : Int) : liveInterval (max (-2*(t : Int)) lo) hi x = false :=
        decide_eq_false (by omega)
      simp [Separated.clipLeft,Separated.row,dead]
  · have futureEq : FrontPair.join (afterSegment (Code.representative t c) (fun _ => bit) n) blankFuture x = false :=
      if_neg past
    have dead (lo hi : Int) (endNeg : hi < 0) : liveInterval lo hi x = false :=
      decide_eq_false (by omega)
    simp [futureEq,Separated.clipLeft,Separated.row,dead _ _ leftNeg,dead _ _ rightNeg]

private def Code.appendWidth (c : Code t) (late : 12 ≤ t) (bit : Bool) (n : Nat) : Nat :=
  if bit then (Code.suffix c late).val+n else 0

private theorem Code.appendFits (c : Code t) (late : 12 ≤ t) (bit : Bool) (n : Nat) (positive : 0 < n) :
    FrontContinuation.Fits (afterSegment (Code.representative t c) (fun _ => bit) n) 0
      (FrontContinuation.jumpLive 0 (Code.appendWidth c late bit n) : FrontContinuation.State (2*t)) := by
  apply FrontContinuation.fits_at_dead
  · rw [Code.appendParts_exact c late bit n _ (by omega)]
    let p := Code.appendParts c late bit n
    have gap := p.gap
    change (liveInterval p.leftLo p.leftHi _ || liveInterval p.rightLo p.rightHi _) = false
    cases bit
    · have endLeft : p.leftHi < -1 := by
        have lo : p.rightLo ≤ -(n : Int) := by dsimp [p,Code.appendParts]; omega
        omega
      have endRight : p.rightHi < -1 := by dsimp [p,Code.appendParts]; omega
      simp only [Code.appendWidth,Bool.false_eq_true,if_false,Int.natCast_zero,Int.sub_zero,Int.zero_sub,liveInterval]
      rw [decide_eq_false (by omega),decide_eq_false (by omega)]
      rfl
    · have start : p.rightLo = -((Code.appendWidth c late true n : Nat) : Int) := by
        simp [p,Code.appendParts,Code.appendWidth]
        omega
      rw [show (0 : Int)-(Code.appendWidth c late true n : Int)-1 = p.rightLo-1 by omega]
      simp only [liveInterval]
      rw [decide_eq_false (by omega),decide_eq_false (by omega)]
      rfl
  · intro z lower upper
    rw [Code.appendParts_exact c late bit n z upper]
    cases bit
    · simp [Code.appendWidth] at lower
      omega
    · simp only [Code.appendWidth,if_true,Int.natCast_add] at lower
      have live : liveInterval (-((Code.suffix c late).val : Int)-n) (-1) z = true :=
        decide_eq_true (by omega)
      simp [Code.appendParts,Separated.row,live]

/-- Append a constant block by shifting two endpoints per interval, finding the
    clipped interval covering the anchor, and updating the capped suffix. -/
def Code.appendBlock (c : Code t) (late : 12 ≤ t) (bit : Bool) (length : Nat) : Code t :=
  if length = 0 then c else
    let row := afterSegment (Code.representative t c) (fun _ => bit) length
    let state := (FrontContinuation.jumpLive 0 (Code.appendWidth c late bit length) : FrontContinuation.State (2*t))
    encodePrepared t (past := row) state (fun _ =>
      Code.appendParts_clip c late bit length ▸
        ((Code.appendParts c late bit length).clipLeft (-2*(t : Int))).locate (-8))

/-- A nonempty block update constructs the same certified endpoints for
    every reader which accepts the common endpoint code. -/
theorem Code.appendBlock_prepared (c : Code t) (late : 12 ≤ t) (bit : Bool) (length : Nat)
    (positive : 0 < length) :
    let row := afterSegment (Code.representative t c) (fun _ => bit) length
    ∃ (state : FrontContinuation.State (2*t))
      (place : Unit → FrontStream.Located (olderView t row) (-8)),
      FrontContinuation.Fits row 0 state ∧ Code.appendBlock c late bit length = encodePrepared t state place := by
  unfold Code.appendBlock
  rw [if_neg (by omega)]
  exact ⟨_,_,Code.appendFits c late bit length positive,rfl⟩

theorem Code.appendBlock_exact (c : Code t) (late : 12 ≤ t) (high bit : Bool) (length : Nat)
    (future : Int → Bool) (offset : Nat) :
    History.decode high t (Code.appendBlock c late bit length) future offset =
      Obs high t ((offset : Int)-t)
        (FrontPair.join (afterSegment (Code.representative t c) (fun _ => bit) length) future) := by
  by_cases zero : length = 0
  · rw [show Code.appendBlock c late bit length = c by simp [Code.appendBlock,zero]]
    subst length
    rw [Code.representative_exact c late high future offset]
    congr 1
    funext x
    by_cases past : x < 0 <;> simp [FrontPair.join,afterSegment,past]
  · obtain ⟨_,place,fits,code⟩ := Code.appendBlock_prepared c late bit length (by omega)
    rw [code]
    exact prepared_exact high late fits place future offset

private theorem Code.appendLive_of_ge (c : Code t) (late : 12 ≤ t) {length : Nat} (positive : 0 < length)
    (kept : 7 ≤ min (2*t) ((Code.suffix c late).val+length)) :
    Code.appendBlock c late true length =
      .inl ⟨min (2*t) ((Code.suffix c late).val+length)-7,by
        have := Nat.min_le_left (2*t) ((Code.suffix c late).val+length)
        omega⟩ := by
  unfold Code.appendBlock
  rw [if_neg (by omega)]
  unfold encodePrepared
  have notShort : ¬ ((FrontContinuation.jumpLive (0 : FrontContinuation.State (2*t))
      (Code.appendWidth c late true length)).val < 7) := by
    simpa only [FrontContinuation.jumpLive,Fin.val_zero,Nat.zero_add,Code.appendWidth,if_true] using
      (Nat.not_lt.mpr kept)
  rw [dif_neg notShort]
  apply congrArg Sum.inl
  apply Fin.ext
  simp [Code.appendWidth,FrontContinuation.jumpLive]

theorem Code.appendBlock_live (c : Code t) (late : 12 ≤ t) {length : Nat} (long : 7 ≤ length) :
    Code.appendBlock c late true length =
      .inl ⟨min (2*t) ((Code.suffix c late).val+length)-7,by
        have := Nat.min_le_left (2*t) ((Code.suffix c late).val+length)
        omega⟩ :=
  Code.appendLive_of_ge c late (by omega) (by omega)

def longIndex (i : Fin (2*t-6)) (length : Nat) : Fin (2*t-6) :=
  ⟨min (2*t-7) (i.val+length),by have := i.isLt; omega⟩

theorem Code.appendLive_long (i : Fin (2*t-6)) (late : 12 ≤ t) (length : Nat) :
    Code.appendBlock (.inl i : Code t) late true length = .inl (longIndex i length) := by
  have bound := i.isLt
  by_cases zero : length = 0
  · subst length
    simp only [Code.appendBlock,if_pos rfl]
    apply congrArg Sum.inl
    apply Fin.ext
    simp only [longIndex]
    omega
  · rw [Code.appendLive_of_ge _ late (by omega) (by
      change 7 ≤ min (2*t) (i.val+7+length)
      omega)]
    apply congrArg Sum.inl
    apply Fin.ext
    change min (2*t) (i.val+7+length)-7 = min (2*t-7) (i.val+length)
    omega

theorem Code.appendDead_long (i : Fin (2*t-6)) (late : 12 ≤ t) :
    Code.appendBlock (.inl i : Code t) late false 1 = firstDeadCode t (2*t-8-i.val) := by
  let c : Code t := .inl i
  let row := afterSegment (Code.representative t c) (fun _ => false) 1
  let p := (Code.appendParts c late false 1).clipLeft (-2*(t : Int))
  have view : olderView t row = p.row := Code.appendParts_clip c late false 1
  have lo : p.rightLo = max (-2*(t : Int)) (-(i.val : Int)-8) := by
    dsimp [p,Code.appendParts,Separated.clipLeft,c,Code.suffix]
    rw [Int.natCast_add]
    omega
  have hi : p.rightHi = -2 := rfl
  have leftHi : p.leftHi = -(i.val : Int)-10 := by
    dsimp [p,Code.appendParts,Separated.clipLeft,c,Code.earlierBounds,Code.suffix]
    rw [Int.natCast_add]
    omega
  have inside : p.rightLo ≤ -8 ∧ -8 ≤ p.rightHi := by omega
  have outside : ¬ (p.leftLo ≤ -8 ∧ -8 ≤ p.leftHi) := by omega
  have offset : (p.rightLo+2*(t : Int)).toNat = 2*t-8-i.val := by omega
  have state : (FrontContinuation.jumpLive 0 (Code.appendWidth c late false 1) :
      FrontContinuation.State (2*t)) = 0 := by
    apply Fin.ext
    simp [FrontContinuation.jumpLive,Code.appendWidth]
  change Code.appendBlock c late false 1 = _
  unfold Code.appendBlock
  rw [if_neg (by decide : ¬ (1 : Nat) = 0),state]
  suffices encodePrepared t (past := row) 0 (fun _ => view ▸ p.locate (-8)) = _ from this
  generalize view = h
  unfold Separated.locate
  simp only [dif_neg outside,dif_pos inside]
  -- The transport changes the certified row, leaving the endpoints intact.
  have contract (q : Int → Bool) (eq : q = p.row)
      (run : FrontPair.Run p.row) (fit : run.lo ≤ -8 ∧ -8 ≤ run.hi)
      (begin : run.lo = p.rightLo) (finish : run.hi = p.rightHi) :
      ∃ right : FrontPair.Run q, ∃ cert : right.lo ≤ -8 ∧ -8 ≤ right.hi,
        (eq ▸ FrontStream.Located.live run fit) = FrontStream.Located.live right cert ∧
          right.lo = p.rightLo ∧ right.hi = p.rightHi := by
    subst q
    exact ⟨run,fit,rfl,begin,finish⟩
  let rightRun := p.rightRun (by omega)
  obtain ⟨run,fit,eq,start,finish⟩ := contract _ h rightRun inside rfl rfl
  calc
    _ = encodePrepared t (past := row) 0 (fun _ => .live run fit) :=
      congrArg (encodePrepared t (past := row) 0) (funext (fun _ => eq))
    _ = _ := by rw [encodePrepared_firstDead t run fit (by omega) (finish.trans hi),start,offset]

theorem Code.appendBlock_dead (c : Code t) (late : 12 ≤ t) {length : Nat} (long : 8 ≤ length) :
    Code.appendBlock c late false length = .inr ⟨0,none⟩ := by
  let row := afterSegment (Code.representative t c) (fun _ => false) length
  have dark : olderView t row (-8) = false := by
    unfold olderView FrontStream.clipped FrontPair.join
    simp [row,afterSegment,show ¬ (length : Int) + (-8) < 0 by omega]
  let state := (FrontContinuation.jumpLive 0 (Code.appendWidth c late false length) : FrontContinuation.State (2*t))
  have collapse (neighbor : FrontStream.Located (olderView t row) (-8)) :
      encodePrepared t (past := row) state (fun _ => neighbor) = .inr ⟨0,none⟩ := by
    cases neighbor with
    | dead _ =>
      have zero : state = 0 := by
        apply Fin.ext
        simp [state,Code.appendWidth,FrontContinuation.jumpLive]
      rw [zero]
      rfl
    | live run inside =>
      rw [run.live (-8) inside.1 inside.2] at dark
      contradiction
  unfold Code.appendBlock
  rw [if_neg (by omega)]
  exact collapse _

end CVLab.FrontFifth.History
