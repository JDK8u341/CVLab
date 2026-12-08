import CVLab.PeriodicTrailInverse

namespace CVLab.PeriodicColumns.TrailPhases

private theorem tickShift (band : MovingRows) (a : Int) :
    movingTick (fun x => band.1 (x-a),fun x => band.2 (x-a)) =
      (fun x => (movingTick band).1 (x-a),fun x => (movingTick band).2 (x-a)) := by
  apply Prod.ext <;> funext x <;>
    simp only [movingTick,rowErode,trailStep,show x-1-a = x-a-1 by omega,show x+1-a = x-a+1 by omega]

private theorem iterateShift (band : MovingRows) (a : Int) (t : Nat) :
    iterate movingTick t (fun x => band.1 (x-a),fun x => band.2 (x-a)) =
      (fun x => (iterate movingTick t band).1 (x-a),fun x => (iterate movingTick t band).2 (x-a)) := by
  induction t with
  | zero => rfl
  | succ n ih => rw [iterate,ih,tickShift,iterate]

private theorem pairedShift (a b : Int) (n : Nat) (x : Int) :
    (iterate movingTick n (pairedInterval a b)).2 x =
      (iterate movingTick n (pairedInterval 0 (b-a))).2 (x-a) := by
  have seed : pairedInterval a b =
      (fun z => (pairedInterval 0 (b-a)).1 (z-a),fun z => (pairedInterval 0 (b-a)).2 (z-a)) := by
    apply Prod.ext <;> funext z <;> simp only [pairedInterval,liveInterval] <;>
      apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq] <;> omega
  rw [seed,iterateShift]

private theorem supportedInterval (a b : Int) : SupportedOn (pairedInterval a b) a b := by
  intro z outside
  have absent : ¬(a ≤ z ∧ z ≤ b) := by omega
  simp [pairedInterval,liveInterval,absent]

private theorem supportedReplay (band : MovingRows) (a b : Int) (fit : SupportedOn band a b) (t : Nat) :
    SupportedOn (iterate movingTick t band) a b := by
  induction t with
  | zero => exact fit
  | succ n ih => exact moving_supported _ _ _ ih

private theorem pairedBlank (a b : Int) (empty : b < a) (t : Nat) :
    iterate movingTick t (pairedInterval a b) = (fun _ => false,fun _ => false) := by
  have absent (x : Int) : ¬(a ≤ x ∧ x ≤ b) := by omega
  induction t with
  | zero =>
    apply Prod.ext <;> funext x <;> simp [pairedInterval,iterate,liveInterval,absent]
  | succ n ih => rw [iterate,ih]; rfl

-- These small tables only concern one terminal interval after the four-step reduction.
private theorem terminalTwo (w x : Fin 8) :
    (iterate movingTick 2 (pairedInterval 0 (w.val : Int))).2 (x.val : Int) =
      liveInterval 1 ((w.val : Int)-1) (x.val : Int) := by decide +revert

private theorem terminalFour (w x : Fin 8) :
    (iterate movingTick 4 (pairedInterval 0 (w.val : Int))).2 (x.val : Int) =
      decide (w.val = 4 ∧ x.val = 2) := by decide +revert

private theorem terminalSix (w x : Fin 8) :
    (iterate movingTick 6 (pairedInterval 0 (w.val : Int))).2 (x.val : Int) = false := by decide +revert

private theorem shortCases (a b x : Int) (short : b < a+8) :
    ((iterate movingTick 2 (pairedInterval a b)).2 x = liveInterval (a+1) (b-1) x) ∧
    ((iterate movingTick 4 (pairedInterval a b)).2 x = decide (b-a = 4 ∧ x = a+2)) ∧
    ((iterate movingTick 6 (pairedInterval a b)).2 x = false) := by
  by_cases empty : b < a
  · have absent : ¬(a+1 ≤ x ∧ x ≤ b-1) := by omega
    have notFour : b-a ≠ 4 := by omega
    simp [pairedBlank a b empty,liveInterval,absent,notFour]
  · by_cases within : a ≤ x ∧ x ≤ b
    · let w : Fin 8 := ⟨(b-a).toNat,by omega⟩
      let i : Fin 8 := ⟨(x-a).toNat,by omega⟩
      have toWidth : (w.val : Int) = b-a := Int.toNat_of_nonneg (by omega)
      have toIndex : (i.val : Int) = x-a := Int.toNat_of_nonneg (by omega)
      have two := terminalTwo w i
      rw [toWidth,toIndex] at two
      have live : liveInterval 1 (b-a-1) (x-a) = liveInterval (a+1) (b-1) x := by
        apply Bool.eq_iff_iff.mpr
        simp only [liveInterval,decide_eq_true_eq]
        omega
      have four := terminalFour w i
      have fourCondition : (w.val = 4 ∧ i.val = 2) ↔ (b-a = 4 ∧ x = a+2) := by omega
      have fourEq : decide (w.val = 4 ∧ i.val = 2) = decide (b-a = 4 ∧ x = a+2) :=
        Bool.eq_iff_iff.mpr (by simpa using fourCondition)
      rw [toWidth,toIndex,fourEq] at four
      have six := terminalSix w i
      rw [toWidth,toIndex] at six
      exact ⟨(pairedShift a b 2 x).trans (two.trans live),(pairedShift a b 4 x).trans four,
        (pairedShift a b 6 x).trans six⟩
    · have outside : x < a ∨ b < x := by omega
      have absent : ¬(a+1 ≤ x ∧ x ≤ b-1) := by omega
      have notFour : ¬(b-a = 4 ∧ x = a+2) := by omega
      have off (t : Nat) := (supportedReplay _ _ _ (supportedInterval a b) t x outside).2
      simp [off,liveInterval,absent,notFour]

private theorem pairedTwo (a b x : Int) :
    (iterate movingTick 2 (pairedInterval a b)).2 x = liveInterval (a+1) (b-1) x := by
  by_cases short : b < a+8
  · exact (shortCases a b x short).1
  · have wide : a+8 ≤ b := by omega
    simp [iterate,movingTick,pairedInterval,trail_from_pair a b wide,trail_after_pair a b wide]

private def thirdFromPair (a b x : Int) : Bool :=
  decide ((a+5 ≤ b ∧ (x = a+1 ∨ x = b-1)) ∨ (b = a+4 ∧ a+1 ≤ x ∧ x ≤ b-1))

private theorem terminalFirst (w x : Fin 8) :
    (iterate movingTick 1 (pairedInterval 0 (w.val : Int))).2 (x.val : Int) =
      decide (0 < w.val ∧ (x.val = 0 ∨ x.val = w.val)) := by decide +revert

private theorem terminalThird (w x : Fin 8) :
    (iterate movingTick 3 (pairedInterval 0 (w.val : Int))).2 (x.val : Int) =
      thirdFromPair 0 (w.val : Int) (x.val : Int) := by decide +revert

private theorem terminalFive (w x : Fin 8) :
    (iterate movingTick 5 (pairedInterval 0 (w.val : Int))).2 (x.val : Int) = false := by decide +revert

private theorem terminalSeven (w x : Fin 8) :
    (iterate movingTick 7 (pairedInterval 0 (w.val : Int))).2 (x.val : Int) = false := by decide +revert

private theorem translateTerminal (read : Int → Int → Int → Bool) (t : Nat)
    (outside : ∀ a b x, x < a ∨ b < x → read a b x = false)
    (shift : ∀ a b x, read a b x = read 0 (b-a) (x-a))
    (checked : ∀ w x : Fin 8, (iterate movingTick t (pairedInterval 0 w.val)).2 x.val = read 0 w.val x.val)
    (a b x : Int) (short : b < a+8) : (iterate movingTick t (pairedInterval a b)).2 x = read a b x := by
  by_cases within : a ≤ x ∧ x ≤ b
  · let w : Fin 8 := ⟨(b-a).toNat,by omega⟩
    let i : Fin 8 := ⟨(x-a).toNat,by omega⟩
    have toWidth : (w.val : Int) = b-a := Int.toNat_of_nonneg (by omega)
    have toIndex : (i.val : Int) = x-a := Int.toNat_of_nonneg (by omega)
    have exactAt := checked w i
    rw [toWidth,toIndex] at exactAt
    rw [pairedShift,shift]
    exact exactAt
  · have off : x < a ∨ b < x := by omega
    rw [(supportedReplay _ _ _ (supportedInterval a b) t x off).2,outside a b x off]

private def firstFromPair (a b x : Int) : Bool := decide (a < b ∧ (x = a ∨ x = b))

private theorem pairedFirst (a b x : Int) :
    (iterate movingTick 1 (pairedInterval a b)).2 x = firstFromPair a b x := by
  by_cases short : b < a+8
  · apply translateTerminal firstFromPair 1 _ _ _ a b x short
    · intro a b x off
      exact decide_eq_false (by omega)
    · intro a b x
      apply Bool.eq_iff_iff.mpr
      simp only [firstFromPair,decide_eq_true_eq]
      omega
    · intro w x
      have same : (0 < (w.val : Int) ∧ ((x.val : Int) = 0 ∨ (x.val : Int) = w.val)) ↔
          (0 < w.val ∧ (x.val = 0 ∨ x.val = w.val)) := by omega
      rw [terminalFirst]
      exact Bool.eq_iff_iff.mpr (by simp only [firstFromPair,decide_eq_true_eq]; exact same.symm)
  · have wide : a+8 ≤ b := by omega
    simp only [iterate,movingTick,pairedInterval,trail_from_pair a b wide]
    apply Bool.eq_iff_iff.mpr
    simp only [firstFromPair,endpointPair,decide_eq_true_eq]
    omega

private theorem pairedThird (a b x : Int) :
    (iterate movingTick 3 (pairedInterval a b)).2 x = thirdFromPair a b x := by
  by_cases short : b < a+8
  · apply translateTerminal thirdFromPair 3 _ _ terminalThird a b x short
    · intro a b x off
      exact decide_eq_false (by omega)
    · intro a b x
      apply Bool.eq_iff_iff.mpr
      simp only [thirdFromPair,decide_eq_true_eq]
      omega
  · have wide : a+8 ≤ b := by omega
    have left : a+1+1 = a+2 := by omega
    have right : b-1-1 = b-2 := by omega
    simp only [iterate,movingTick,pairedInterval,erode_interval,left,right,trail_from_pair a b wide,
      trail_after_pair a b wide,trail_after_thick a b wide]
    apply Bool.eq_iff_iff.mpr
    simp only [thirdFromPair,endpointPair,decide_eq_true_eq]
    omega

theorem readRun_three (lo hi x : Int) (k : Nat) :
    readRun lo hi (4*k+3) x = liveInterval (lo+4*(k : Int)+2) (hi-4*(k : Int)-2) x := by
  let width := (hi-1-(lo+1)).toNat/8
  let rounds := min k width
  let a := lo+1+4*(rounds : Int)
  let b := hi-1-4*(rounds : Int)
  have age : (4*k+3-1)/4 = k := by omega
  have nonzero : 4*k+3 ≠ 0 := by omega
  simp only [readRun,if_neg nonzero,age]
  change (if 8 ≤ 4*k+3-(1+4*rounds) then false else (iterate movingTick (4*k+3-(1+4*rounds))
    (pairedInterval a b)).2 x) = _
  by_cases enough : k ≤ width
  · have completed : rounds = k := Nat.min_eq_left enough
    have rest : 4*k+3-(1+4*rounds) = 2 := by omega
    rw [rest,if_neg (by decide : ¬8 ≤ 2),pairedTwo]
    congr 1 <;> dsimp [a,b] <;> omega
  · have atLast : rounds = width := Nat.min_eq_right (by omega)
    have cut : b < a+8 := by dsimp [a,b,width] at *; omega
    have blank : liveInterval (lo+4*(k : Int)+2) (hi-4*(k : Int)-2) x = false := by
      unfold liveInterval
      apply decide_eq_false
      dsimp [width] at *
      omega
    rw [blank]
    by_cases one : k = rounds+1
    · have rest : 4*k+3-(1+4*rounds) = 6 := by omega
      rw [rest,if_neg (by decide : ¬8 ≤ 6)]
      exact (shortCases a b x cut).2.2
    · rw [if_pos (by omega)]

/-- The odd phase after a complete four-tick block has one terminal exception. -/
theorem readRun_one (lo hi x : Int) (k : Nat) :
    readRun lo hi (4*k+1) x = (liveInterval (lo+4*(k : Int)+1) (hi-4*(k : Int)-1) x ||
      decide (0 < k ∧ x = lo+4*(k : Int)-1 ∧ x = hi-4*(k : Int)+1)) := by
  let width := (hi-1-(lo+1)).toNat/8
  let rounds := min k width
  let a := lo+1+4*(rounds : Int)
  let b := hi-1-4*(rounds : Int)
  have age : (4*k+1-1)/4 = k := by omega
  have nonzero : 4*k+1 ≠ 0 := by omega
  simp only [readRun,if_neg nonzero,age]
  change (if 8 ≤ 4*k+1-(1+4*rounds) then false else (iterate movingTick (4*k+1-(1+4*rounds))
    (pairedInterval a b)).2 x) = _
  by_cases enough : k ≤ width
  · have completed : rounds = k := Nat.min_eq_left enough
    have rest : 4*k+1-(1+4*rounds) = 0 := by omega
    have noException : ¬(0 < k ∧ x = lo+4*(k : Int)-1 ∧ x = hi-4*(k : Int)+1) := by
      dsimp [width] at enough
      omega
    have leftEq : a = lo+4*(k : Int)+1 := by dsimp [a]; omega
    have rightEq : b = hi-4*(k : Int)-1 := by dsimp [b]; omega
    simp [rest,iterate,pairedInterval,leftEq,rightEq,noException]
  · have atLast : rounds = width := Nat.min_eq_right (by omega)
    have cut : b < a+8 := by dsimp [a,b,width] at *; omega
    have blank : liveInterval (lo+4*(k : Int)+1) (hi-4*(k : Int)-1) x = false := by
      unfold liveInterval
      apply decide_eq_false
      dsimp [width] at *
      omega
    rw [blank,Bool.false_or]
    by_cases one : k = rounds+1
    · have rest : 4*k+1-(1+4*rounds) = 4 := by omega
      rw [rest,if_neg (by decide : ¬8 ≤ 4),(shortCases a b x cut).2.1]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      dsimp only [a,b]
      omega
    · rw [if_pos (by omega)]
      symm
      apply decide_eq_false
      dsimp [width] at *
      omega

private theorem readRun_two (lo hi x : Int) (k : Nat) :
    readRun lo hi (4*k+2) x = decide (lo+4*(k : Int)+2 ≤ hi-4*(k : Int)-1 ∧
      (x = lo+4*(k : Int)+1 ∨ x = hi-4*(k : Int)-1)) := by
  let width := (hi-1-(lo+1)).toNat/8
  let rounds := min k width
  let a := lo+1+4*(rounds : Int)
  let b := hi-1-4*(rounds : Int)
  have age : (4*k+2-1)/4 = k := by omega
  have nonzero : 4*k+2 ≠ 0 := by omega
  simp only [readRun,if_neg nonzero,age]
  change (if 8 ≤ 4*k+2-(1+4*rounds) then false else (iterate movingTick (4*k+2-(1+4*rounds))
    (pairedInterval a b)).2 x) = _
  by_cases enough : k ≤ width
  · have completed : rounds = k := Nat.min_eq_left enough
    have rest : 4*k+2-(1+4*rounds) = 1 := by omega
    rw [rest,if_neg (by decide : ¬8 ≤ 1),pairedFirst]
    apply Bool.eq_iff_iff.mpr
    simp only [firstFromPair,decide_eq_true_eq]
    dsimp only [a,b]
    omega
  · have atLast : rounds = width := Nat.min_eq_right (by omega)
    have cut : b < a+8 := by dsimp [a,b,width] at *; omega
    have blank : ¬(lo+4*(k : Int)+2 ≤ hi-4*(k : Int)-1 ∧
        (x = lo+4*(k : Int)+1 ∨ x = hi-4*(k : Int)-1)) := by dsimp [width] at *; omega
    rw [decide_eq_false blank]
    by_cases one : k = rounds+1
    · have rest : 4*k+2-(1+4*rounds) = 5 := by omega
      rw [rest,if_neg (by decide : ¬8 ≤ 5)]
      exact translateTerminal (fun _ _ _ => false) 5 (by intros; rfl) (by intros; rfl) terminalFive a b x cut
    · rw [if_pos (by omega)]

private theorem readRun_four (lo hi x : Int) (k : Nat) :
    readRun lo hi (4*k+4) x = thirdFromPair (lo+4*(k : Int)+1) (hi-4*(k : Int)-1) x := by
  let width := (hi-1-(lo+1)).toNat/8
  let rounds := min k width
  let a := lo+1+4*(rounds : Int)
  let b := hi-1-4*(rounds : Int)
  have age : (4*k+4-1)/4 = k := by omega
  have nonzero : 4*k+4 ≠ 0 := by omega
  simp only [readRun,if_neg nonzero,age]
  change (if 8 ≤ 4*k+4-(1+4*rounds) then false else (iterate movingTick (4*k+4-(1+4*rounds))
    (pairedInterval a b)).2 x) = _
  by_cases enough : k ≤ width
  · have completed : rounds = k := Nat.min_eq_left enough
    have rest : 4*k+4-(1+4*rounds) = 3 := by omega
    rw [rest,if_neg (by decide : ¬8 ≤ 3),pairedThird]
    congr 1 <;> dsimp [a,b] <;> omega
  · have atLast : rounds = width := Nat.min_eq_right (by omega)
    have cut : b < a+8 := by dsimp [a,b,width] at *; omega
    have blank : thirdFromPair (lo+4*(k : Int)+1) (hi-4*(k : Int)-1) x = false := by
      unfold thirdFromPair
      apply decide_eq_false
      dsimp [width] at *
      omega
    rw [blank]
    by_cases one : k = rounds+1
    · have rest : 4*k+4-(1+4*rounds) = 7 := by omega
      rw [rest,if_neg (by decide : ¬8 ≤ 7)]
      exact translateTerminal (fun _ _ _ => false) 7 (by intros; rfl) (by intros; rfl) terminalSeven a b x cut
    · rw [if_pos (by omega)]

theorem readDistances_one (l r k : Nat) (x : Int) (lp : 0 < l) (rp : 0 < r) :
    readTrailDistances l r (4*k+1) x =
      decide ((4*k+1 < l ∧ 4*k+1 < r) ∨ (0 < k ∧ l = 4*k ∧ r = 4*k)) := by
  have lPos : (l : Int) ≠ 0 := by omega
  have rPos : (r : Int) ≠ 0 := by omega
  simp only [readTrailDistances,lPos,rPos,or_false,if_false,readRun_one]
  apply Bool.eq_iff_iff.mpr
  simp only [liveInterval,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem readDistances_two (l r k : Nat) (x : Int) (lp : 0 < l) (rp : 0 < r) :
    readTrailDistances l r (4*k+2) x =
      decide ((l = 4*k+2 ∧ 4*k+2 < r) ∨ (r = 4*k+2 ∧ 4*k+2 < l)) := by
  have lPos : (l : Int) ≠ 0 := by omega
  have rPos : (r : Int) ≠ 0 := by omega
  simp only [readTrailDistances,lPos,rPos,or_false,if_false,readRun_two]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem readDistances_three (l r k : Nat) (x : Int) (lp : 0 < l) (rp : 0 < r) :
    readTrailDistances l r (4*k+3) x = decide (4*k+2 < l ∧ 4*k+2 < r) := by
  have lPos : (l : Int) ≠ 0 := by omega
  have rPos : (r : Int) ≠ 0 := by omega
  simp only [readTrailDistances,lPos,rPos,or_false,if_false,readRun_three]
  apply Bool.eq_iff_iff.mpr
  simp only [liveInterval,decide_eq_true_eq]
  omega

theorem readDistances_four (l r k : Nat) (x : Int) (lp : 0 < l) (rp : 0 < r) :
    readTrailDistances l r (4*k+4) x =
      decide ((l = 4*k+3 ∧ 4*k+4 < r) ∨ (r = 4*k+3 ∧ 4*k+4 < l) ∨ (l = 4*k+4 ∧ r = 4*k+4)) := by
  have lPos : (l : Int) ≠ 0 := by omega
  have rPos : (r : Int) ≠ 0 := by omega
  simp only [readTrailDistances,lPos,rPos,or_false,if_false,readRun_four]
  apply Bool.eq_iff_iff.mpr
  simp only [thirdFromPair,decide_eq_true_eq]
  omega

theorem leadingRun (row : Row p) (x : Int) (l r : Fin (p+1)) (lp : 0 < l.val) (rp : 0 < r.val)
    (matched : (TrailInverse.Branch.run l r lp rp).Matches row x) (radius : Nat) :
    leadingRow row radius x = decide (radius < l.val ∧ radius < r.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [leadingRow_iff,decide_eq_true_eq]
  obtain ⟨leftDead,rightDead,inside⟩ := matched
  constructor
  · intro live
    constructor
    · apply Nat.lt_of_not_ge
      intro hit
      have h := live (x-l.val) (by omega) (by omega)
      rw [leftDead] at h
      contradiction
    · apply Nat.lt_of_not_ge
      intro hit
      have h := live (x+r.val) (by omega) (by omega)
      rw [rightDead] at h
      contradiction
  · rintro ⟨left,right⟩ z lo hi
    exact inside z (by omega) (by omega)

theorem leadingFull (row : Row p) (all : ∀ i, row i = true) (t : Nat) (x : Int) :
    leadingRow row t x = true := (leadingRow_iff ..).mpr (fun z _ _ => all (residue p z))

theorem leadingHole (row : Row p) (x : Int) (t : Nat) (hole : row (residue p x) = false) :
    leadingRow row t x = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  have center := (leadingRow_iff ..).mp live x (by omega) (by omega)
  rw [hole] at center
  contradiction

theorem trailingRow_three (row : Row p) (k : Nat) (x : Int) :
    trailingRow row (fun _ => false) (4*k+3) x = leadingRow row (4*k+2) x := by
  obtain ⟨branch,matched⟩ := TrailInverse.Branch.exists_matches row x
  let q : FrontInverse.Reading := ⟨x,4*k+3,false,false⟩
  have read := branch.read_exact q row matched
  change branch.read q = trailingRow row (fun _ => false) (4*k+3) x at read
  rw [← read]
  cases branch with
  | uniform =>
    rw [leadingFull row matched]
    have parity : (4*k+3)%2 = 1 := by omega
    simp [TrailInverse.Branch.read,q,parity]
  | hole => exact (leadingHole row x _ matched).symm
  | run l r lp rp =>
    rw [leadingRun row x l r lp rp matched]
    have lPos : (l.val : Int) ≠ 0 := by omega
    have rPos : (r.val : Int) ≠ 0 := by omega
    simp only [TrailInverse.Branch.read,q,readTrailDistances,lPos,rPos,or_false,if_false,readRun_three]
    apply Bool.eq_iff_iff.mpr
    simp only [liveInterval,decide_eq_true_eq]
    omega

/-- The terminal exception is the live run bounded by holes exactly `4*k` away. -/
def terminalOne (row : Row p) (k : Nat) (x : Int) : Bool :=
  decide (0 < k) && leadingRow row (4*k-1) x && !row (residue p (x-(4*k : Nat))) &&
    !row (residue p (x+(4*k : Nat)))

private theorem terminalOne_run (row : Row p) (x : Int) (l r : Fin (p+1)) (lp : 0 < l.val) (rp : 0 < r.val)
    (matched : (TrailInverse.Branch.run l r lp rp).Matches row x) (k : Nat) :
    terminalOne row k x = decide (0 < k ∧ l.val = 4*k ∧ r.val = 4*k) := by
  apply Bool.eq_iff_iff.mpr
  simp only [terminalOne,leadingRun row x l r lp rp matched,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  obtain ⟨leftDead,rightDead,inside⟩ := matched
  constructor
  · rintro ⟨⟨⟨positive,nearL,nearR⟩,atL⟩,atR⟩
    refine ⟨positive,?_ ,?_⟩
    · by_cases equal : l.val = 4*k
      · exact equal
      · have h := inside (x-(4*k : Nat)) (by omega) (by omega)
        rw [atL] at h
        contradiction
    · by_cases equal : r.val = 4*k
      · exact equal
      · have h := inside (x+(4*k : Nat)) (by omega) (by omega)
        rw [atR] at h
        contradiction
  · rintro ⟨positive,left,right⟩
    refine ⟨⟨⟨positive,by omega,by omega⟩,?_⟩,?_⟩
    · simpa only [left] using leftDead
    · simpa only [right] using rightDead

theorem trailingRow_one (row : Row p) (k : Nat) (x : Int) :
    trailingRow row (fun _ => false) (4*k+1) x = (leadingRow row (4*k+1) x || terminalOne row k x) := by
  obtain ⟨branch,matched⟩ := TrailInverse.Branch.exists_matches row x
  let q : FrontInverse.Reading := ⟨x,4*k+1,false,false⟩
  have read := branch.read_exact q row matched
  change branch.read q = trailingRow row (fun _ => false) (4*k+1) x at read
  rw [← read]
  cases branch with
  | uniform =>
    rw [leadingFull row matched]
    have parity : (4*k+1)%2 = 1 := by omega
    simp [TrailInverse.Branch.read,q,parity]
  | hole => simp [TrailInverse.Branch.read,terminalOne,leadingHole row x _ matched]
  | run l r lp rp =>
    rw [leadingRun row x l r lp rp matched,terminalOne_run row x l r lp rp matched]
    have lPos : (l.val : Int) ≠ 0 := by omega
    have rPos : (r.val : Int) ≠ 0 := by omega
    simp only [TrailInverse.Branch.read,q,readTrailDistances,lPos,rPos,or_false,if_false,readRun_one]
    apply Bool.eq_iff_iff.mpr
    simp only [liveInterval,Bool.or_eq_true,decide_eq_true_eq]
    omega

theorem terminalOne_tooWide (row : Row p) (k : Nat) (x : Int) (wide : p+1 < 8*k) : terminalOne row k x = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [terminalOne,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hit
  have covers : p+1 ≤ 2*(4*k-1)+1 := by omega
  have all := List.all_eq_true.mp hit.1.1.2
  have left := all (residue p (x-(4*k : Nat))) (intervalResidues_full _ _ _ covers _)
  rw [hit.1.2] at left
  contradiction

theorem terminalOne_excludesFront (row : Row p) (k : Nat) (x : Int) (exception : terminalOne row k x = true) :
    leadingRow row (4*k+1) x = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  simp only [terminalOne,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at exception
  have atLeft := (leadingRow_iff ..).mp live (x-(4*k : Nat)) (by omega) (by omega)
  rw [exception.1.2] at atLeft
  contradiction

private theorem leadingSaturated (row : Row p) (x : Int) : leadingRow row p x = true ↔ ∀ i, row i = true := by
  rw [leadingRow,List.all_eq_true]
  exact ⟨fun all i => all i (intervalResidues_full p _ _ (by omega) i),fun all i _ => all i⟩

/-- After this sufficient time bound, only the uniform seed can contribute to the second line. -/
theorem trailingRow_late (row : Row p) (t : Nat) (late : p+9 ≤ t) (x : Int) :
    trailingRow row (fun _ => false) t x = ((t%2 == 1) && leadingRow row p x) := by
  obtain ⟨branch,matched⟩ := TrailInverse.Branch.exists_matches row x
  let q : FrontInverse.Reading := ⟨x,t,false,false⟩
  have read := branch.read_exact q row matched
  change branch.read q = trailingRow row (fun _ => false) t x at read
  rw [← read]
  cases branch with
  | uniform => simp [TrailInverse.Branch.read,q,leadingFull row matched]
  | hole => simp [TrailInverse.Branch.read,leadingHole row x _ matched]
  | run l r lp rp =>
    have leftBound := l.isLt
    have rightBound := r.isLt
    have lPos : (l.val : Int) ≠ 0 := by omega
    have rPos : (r.val : Int) ≠ 0 := by omega
    have notZero : t ≠ 0 := by omega
    have notFull : leadingRow row p x = false := by
      apply Bool.eq_false_iff.mpr
      intro all
      have atLeft := (leadingSaturated row x).mp all (residue p (x-l.val))
      rw [matched.1] at atLeft
      contradiction
    simp only [TrailInverse.Branch.read,q,readTrailDistances,lPos,rPos,or_false,if_false,readRun,if_neg notZero,
      notFull,Bool.and_false]
    let a : Int := x-l.val+1+1
    let b : Int := x+r.val-1-1
    let cycles := min ((t-1)/4) ((b-a).toNat/8)
    have upper : cycles ≤ (b-a).toNat/8 := Nat.min_le_right ..
    have over : 8 ≤ t-(1+4*cycles) := by dsimp [a,b] at *; omega
    exact if_pos over

/-- A checked reduction for readings whose branches can be eliminated entirely. -/
inductive Reduction where
  | constant (live : Bool)
  | front (age : Nat)

def Reduction.read (reduction : Reduction) (row : Row p) (x : Int) : Bool :=
  match reduction with
  | .constant live => live
  | .front age => leadingRow row age x

def reduce (p age : Nat) : Option Reduction :=
  if age = 0 then some (.constant false)
  else if age % 4 = 3 then some (.front (age-1))
  else if age = 1 ∨ (age%4 = 1 ∧ p+1 < 2*(age-1)) then some (.front age)
  else if p+9 ≤ age then
    if age%2 = 1 then some (.front p) else some (.constant false)
  else none

theorem reduce_exact (row : Row p) (x : Int) (age : Nat) (reduced : Reduction)
    (found : reduce p age = some reduced) : reduced.read row x = trailingRow row (fun _ => false) age x := by
  unfold reduce at found
  split at found
  · next zero => cases Option.some.inj found; simp [Reduction.read,zero,trailingRow]
  · split at found
    · next phase =>
      cases Option.some.inj found
      have t : age = 4*(age/4)+3 := by omega
      have r : age-1 = 4*(age/4)+2 := by omega
      dsimp only [Reduction.read]
      rw [r]
      exact (trailingRow_three row (age/4) x).symm.trans (congrArg (fun n => trailingRow row (fun _ => false) n x) t.symm)
    · split at found
      · next supported =>
        cases Option.some.inj found
        rcases supported with first | ⟨phase,wide⟩
        · subst age
          simpa [terminalOne] using (trailingRow_one row 0 x).symm
        · let k := age/4
          have t : age = 4*k+1 := by dsimp [k]; omega
          have bound : p+1 < 8*k := by omega
          change leadingRow row age x = trailingRow row (fun _ => false) age x
          rw [t,trailingRow_one,terminalOne_tooWide row k x bound,Bool.or_false]
      · split at found
        · next late =>
          split at found
          · next odd => cases Option.some.inj found; simp [Reduction.read,trailingRow_late row age late x,odd]
          · next notOdd => cases Option.some.inj found; simp [Reduction.read,trailingRow_late row age late x,notOdd]
        · contradiction

open FrontInverse (Reading Fits zeroCount)

private def Reduction.require (reduced : Reduction) (q : Reading) : List Reading :=
  match reduced with
  | .constant live => if live == q.live then [] else [⟨q.column,0,false,false⟩,⟨q.column,0,true,false⟩]
  | .front age => [{q with age := age}]

private theorem Reduction.require_exact (reduced : Reduction) (q : Reading) (row : Row p) :
    Fits (reduced.require q) row ↔ reduced.read row q.column = q.live := by
  cases reduced with
  | front age => simp [Reduction.require,Reduction.read,Fits]
  | constant value =>
    unfold Reduction.require Reduction.read
    by_cases same : value = q.live
    · simp [same,Fits]
    · simp only [beq_eq_false_iff_ne.mpr same,Bool.false_eq_true,if_false,same,iff_false]
      intro fits
      have dead := fits ⟨q.column,0,false,false⟩ (by simp)
      have alive := fits ⟨q.column,0,true,false⟩ (by simp)
      exact Bool.noConfusion (alive.symm.trans dead)

/-- The error identifies an age outside the automatic fragment. An inconsistent supported
reading instead contributes ordinary contradictory constraints to the solver. -/
def lower (p : Nat) : List Reading → Except Reading (List Reading)
  | [] => .ok []
  | q::rest =>
    match reduce p q.age with
    | none => .error q
    | some reduced => (lower p rest).map (reduced.require q ++ ·)

private theorem fitsAppend (left right : List Reading) (row : Row p) :
    Fits (left++right) row ↔ Fits left row ∧ Fits right row := by
  simp only [Fits,List.mem_append,or_imp,forall_and]

theorem lower_exact (back : List Reading) (row : Row p) (lowered : List Reading)
    (found : lower p back = .ok lowered) : Fits lowered row ↔ TrailInverse.TrailFits back row := by
  induction back generalizing lowered with
  | nil =>
    cases Except.ok.inj found
    simp [Fits,TrailInverse.TrailFits]
  | cons q rest ih =>
    unfold lower at found
    cases done : reduce p q.age with
    | none => simp [done] at found
    | some reduction =>
      cases tail : lower p rest with
      | error problem => simp [done,tail,Except.map] at found
      | ok requests =>
        have joined : reduction.require q ++ requests = lowered := by simpa [done,tail,Except.map] using found
        rw [← joined,fitsAppend,Reduction.require_exact,reduce_exact row _ _ reduction done,ih requests tail]
        simp only [TrailInverse.TrailFits,List.forall_mem_cons]

theorem lower_supported (p : Nat) (back : List Reading) :
    (∃ lowered, lower p back = .ok lowered) ↔ ∀ q ∈ back, (reduce p q.age).isSome = true := by
  induction back with
  | nil => simp [lower]
  | cons q rest ih =>
    cases supported : reduce p q.age with
    | none => simp [lower,supported]
    | some reduction =>
      cases tail : lower p rest with
      | error problem =>
        have noTail : ¬∀ r ∈ rest, (reduce p r.age).isSome = true := by
          rw [← ih]
          simp [tail]
        simp [lower,supported,tail,Except.map,noTail]
      | ok requests =>
        have all := ih.mp ⟨requests,tail⟩
        simp [lower,supported,tail,Except.map,all]
        exact all

theorem lower_size (p : Nat) (back lowered : List Reading) (found : lower p back = .ok lowered) :
    lowered.length ≤ 2*back.length := by
  induction back generalizing lowered with
  | nil => cases Except.ok.inj found; simp
  | cons q rest ih =>
    unfold lower at found
    cases done : reduce p q.age with
    | none => simp [done] at found
    | some reduction =>
      cases tail : lower p rest with
      | error problem => simp [done,tail,Except.map] at found
      | ok requests =>
        have joined : reduction.require q ++ requests = lowered := by simpa [done,tail,Except.map] using found
        have width : (reduction.require q).length ≤ 2 := by
          cases reduction with
          | front age => simp [Reduction.require]
          | constant bit =>
            by_cases same : bit = q.live <;> simp [Reduction.require,same]
        rw [← joined,List.length_append,List.length_cons]
        have restBound := ih requests tail
        omega

/-- Jointly minimize dead residues, without branch annotations, on the supported fragment. -/
def compile (p : Nat) (origin : Int) (front back : List Reading) : Except Reading (Option (FrontProgram p)) :=
  (lower p back).map fun requests => FrontInverse.compileMinDoubling p origin (front++requests)

private theorem compileMin_agrees (p : Nat) (origin : Int) (requests : List Reading) :
    FrontInverse.compileMinDoubling p origin requests = FrontInverse.compileMin p origin requests := by
  rw [FrontInverse.compileMinDoubling_exact,FrontInverse.compileMinGraph_exact,FrontInverse.compileMinJump_exact]

theorem compile_complete (p : Nat) (origin : Int) (front back : List Reading)
    (supported : ∀ q ∈ back, (reduce p q.age).isSome = true) :
    (∃ program, compile p origin front back = .ok (some program)) ↔
      ∃ row : Row p, Fits front row ∧ TrailInverse.TrailFits back row := by
  obtain ⟨requirements,lowered⟩ := (lower_supported p back).mpr supported
  have existsRow : (FrontInverse.compileMin p origin (front++requirements)).isSome = true ↔
      ∃ row : Row p, Fits front row ∧ TrailInverse.TrailFits back row := by
    simp only [FrontInverse.compileMin,Option.isSome_map',FrontInverse.solveMin_complete,
      fitsAppend,lower_exact back _ requirements lowered]
  rw [← existsRow,Option.isSome_iff_exists]
  simp [compile,lowered,Except.map,compileMin_agrees]

theorem compile_lowered (p : Nat) (origin : Int) (front back : List Reading)
    (supported : ∀ q ∈ back, (reduce p q.age).isSome = true) :
    ∃ result, compile p origin front back = .ok result := by
  obtain ⟨requirements,lowered⟩ := (lower_supported p back).mpr supported
  exact ⟨FrontInverse.compileMinDoubling p origin (front++requirements),by simp [compile,lowered,Except.map]⟩

theorem compile_optimal {origin : Int} {front back : List Reading} {program : FrontProgram p}
    (found : compile p origin front back = .ok (some program)) :
    program.origin = origin ∧ program.time = 0 ∧ Fits front program.row.alive ∧
      TrailInverse.TrailFits back program.row.alive ∧
      ∀ row : Row p, Fits front row → TrailInverse.TrailFits back row → zeroCount program.row.alive ≤ zeroCount row := by
  cases lowered : lower p back with
  | error problem => simp [compile,lowered,Except.map] at found
  | ok requirements =>
    have compiled : FrontInverse.compileMin p origin (front++requirements) = some program := by
      simpa [compile,lowered,Except.map,compileMin_agrees] using found
    unfold FrontInverse.compileMin at compiled
    obtain ⟨points,solved,rfl⟩ := Option.map_eq_some'.mp compiled
    have exactRow (row : Row p) := (fitsAppend front requirements row).trans (and_congr_right fun _ => lower_exact back row requirements lowered)
    obtain ⟨frontFit,backFit⟩ := (exactRow _).mp (FrontInverse.solveMin_sound solved)
    refine ⟨rfl,rfl,frontFit,backFit,fun row outer trail => ?_⟩
    rw [FrontInverse.solveMin_count solved]
    exact FrontInverse.solveMin_optimal solved row ((exactRow row).mpr ⟨outer,trail⟩)

theorem compile_physical (rule : Rule) (supported : rule = life ∨ rule = highLife) {origin : Int}
    {front back : List Reading} {program : FrontProgram p} (found : compile p origin front back = .ok (some program)) :
    FrontInverse.Holds rule origin front program.initial ∧ ∀ q ∈ back,
      evolve rule q.age program.initial (TrailInverse.trailSite origin q) = q.live := by
  obtain ⟨atOrigin,_,frontFit,backFit,_⟩ := compile_optimal found
  rw [show program.initial = rowSeed origin (fun x => program.row.alive (residue p x)) from by
    unfold FrontProgram.initial; rw [atOrigin]]
  exact ⟨(FrontInverse.fits_physical rule supported origin _ _).mp frontFit,
    (TrailInverse.trailFits_physical rule supported origin _ _).mp backFit⟩

end CVLab.PeriodicColumns.TrailPhases
