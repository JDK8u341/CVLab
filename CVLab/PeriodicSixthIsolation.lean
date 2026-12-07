import CVLab.PeriodicSixthPiece
import CVLab.PeriodicRunBoundary

namespace CVLab.PeriodicColumns

/-- In a run of at least twenty cells, all six interior rows forget
the exterior by generation ten. The original holes must stay present. -/
theorem sixth_run_forget (high : Bool) (row other : Int → Bool) (lo hi : Int) (wide : lo+19 ≤ hi)
    (live : ∀ x, lo ≤ x → x ≤ hi → row x = true)
    (liveOther : ∀ x, lo ≤ x → x ≤ hi → other x = true)
    (left : row (lo-1) = false) (rightHole : row (hi+1) = false)
    (leftOther : other (lo-1) = false) (rightOther : other (hi+1) = false)
    (t : Nat) (late : 10 ≤ t) (x : Int) (lower : lo ≤ x) (upper : x ≤ hi) :
    (sixthReplay (planarRule high) row t).column x =
      (sixthReplay (planarRule high) other t).column x := by
  let width := (hi-lo+1).toNat
  have endEq : lo+(width : Int) = hi+1 := by dsimp [width]; omega
  let i : Fin width := ⟨(x-lo).toNat,by dsimp [width]; omega⟩
  have whereAt : lo+(i.val : Int) = x := by dsimp [i]; omega
  have sync : prepareSixth high row lo width = prepareSixth high other lo width := by
    rw [prepareSixth_exact,prepareSixth_exact]
    apply Vector.ext
    intro j fits
    simp only [cropSixth,cropColumnPiece,Vector.getElem_ofFn]
    exact liveRun_cut_congr (sixthTick (planarRule high)) SixthRows.column (SixthColumn.next (planarRule high))
      sixthSeed (fun b => ⟨FifthColumn.seed b,false⟩) (sixthTick_column (planarRule high)) (fun _ _ => rfl)
      10 (by decide) (sixthEdgeAfterTen_exact high) row other lo hi (by omega) live liveOther
      left rightHole leftOther rightOther (lo+j) (by omega) (by omega)
  have a := replaySixthPiece_exact high row lo width (t-10) left (endEq ▸ rightHole)
  have b := replaySixthPiece_exact high other lo width (t-10) leftOther (endEq ▸ rightOther)
  have same := a.symm.trans (Eq.trans (congrArg (iterate (stepSixthPiece high) (t-10)) sync) b)
  have read := congrArg (fun v : Vector SixthColumn width => v[i.val]) same
  simpa only [cropSixth,cropColumnPiece,Vector.getElem_ofFn,whereAt,show 10+(t-10) = t by omega] using read

theorem sixth_run_isolate (high : Bool) (row : Int → Bool) (lo hi : Int) (wide : lo+19 ≤ hi)
    (live : ∀ x, lo ≤ x → x ≤ hi → row x = true)
    (left : row (lo-1) = false) (right : row (hi+1) = false) (t : Nat) (late : 10 ≤ t)
    (x : Int) (lower : lo ≤ x) (upper : x ≤ hi) :
    (sixthReplay (planarRule high) row t).column x =
      (sixthReplay (planarRule high) (liveInterval lo hi) t).column x :=
  sixth_run_forget high row (liveInterval lo hi) lo hi wide live
    (fun _ l r => decide_eq_true ⟨l,r⟩) left right
    (decide_eq_false (by omega)) (decide_eq_false (by omega)) t late x lower upper

/-- Once the two preceding lines and both current guards are empty,
a clipped line erodes to zero in at most half its width rounded up. -/
theorem clippedInner_expired (high : Bool) (d e f : Nat → Int → Bool) (a : Int) (width base t : Nat)
    (step : ∀ n z, f (n+1) z = innerStep (planarRule high) (d n) (e n) (f n) z)
    (upper : ∀ n, base ≤ n → ∀ z, a-1 ≤ z → z ≤ a+width → d n z = false ∧ e n z = false)
    (guards : ∀ n, base ≤ n → f n (a-1) = false ∧ f n (a+width) = false)
    (late : base+(width+1)/2 ≤ t) (x : Int) (lo : a ≤ x) (hi : x < a+width) : f t x = false := by
  let b := a+(width : Int)-1
  let r := (width+1)/2
  let rule := planarRule high
  let signal := fun k => clipSeed (f k) a b
  have rightEdge : b+1 = a+(width : Int) := by dsimp [b]; omega
  have tick (age : Nat) (past : base ≤ age) : signal (age+1) = rowErode (signal age) := by
    have clipped (z : Int) (l : a-1 ≤ z) (u : z ≤ b+1) : signal age z = f age z := by
      by_cases here : a ≤ z ∧ z ≤ b
      · simp [signal,clipSeed,here]
      · have atGuard := guards age past
        have whereHole : z = a-1 ∨ z = b+1 := by omega
        have hole : f age z = false := by
          rcases whereHole with rfl | rfl
          · exact atGuard.1
          · simpa only [rightEdge] using atGuard.2
        simp [signal,clipSeed,here,hole]
    funext z
    by_cases here : a ≤ z ∧ z ≤ b
    · have value : signal (age+1) z = innerStep rule (d age) (e age) (f age) z := by
        simp only [signal,clipSeed,if_pos here,step,rule]
      have upperClear (y : Int) (l : a-1 ≤ y) (u : y ≤ b+1) := upper age past y l (by omega)
      obtain ⟨dL,eL⟩ := upperClear (z-1) (by omega) (by omega)
      obtain ⟨d0,e0⟩ := upperClear z (by omega) (by omega)
      obtain ⟨dR,eR⟩ := upperClear (z+1) (by omega) (by omega)
      rw [value,rowErode,clipped (z-1) (by omega) (by omega),clipped z (by omega) (by omega),
        clipped (z+1) (by omega) (by omega)]
      simp only [innerStep,innerCount,dL,d0,dR,eL,e0,eR]
      cases high <;> cases f age (z-1) <;>
        cases f age z <;> cases f age (z+1) <;> decide
    · have old : signal age z = false := by simp [signal,clipSeed,here]
      simp [signal,clipSeed,here,rowErode,old]
  have future (n : Nat) : signal (base+n) = iterate rowErode n (signal base) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [show base+(n+1) = base+n+1 by omega,tick _ (by omega),ih,iterate]
  have full : base+r ≤ t := late
  have elapsed : r ≤ t-base := by omega
  have clock : base+(t-base) = t := by omega
  have unset : signal t x = false := by
    rw [← clock,future]
    apply Bool.eq_false_iff.mpr
    intro all
    rw [iterate_rowErode] at all
    have near : x-r < a ∨ b < x+r := by dsimp [b,r]; omega
    rcases near with before | after
    · have contradiction := all (x-r) (by omega) (by omega)
      simp [signal,clipSeed,show ¬ a ≤ x-r by omega] at contradiction
    · have contradiction := all (x+r) (by omega) (by omega)
      simp [signal,clipSeed,show ¬ x+r ≤ b by omega] at contradiction
  simpa [signal,clipSeed,lo,show x ≤ b by dsimp [b]; omega] using unset

/-- Once the fourth and fifth rows are empty in the run, the sixth
erodes at speed one on both sides. -/
def sixthRunExpiry (width : Nat) : Nat :=
  max 10 (fifthRunExpiry width)+(width+1)/2

theorem sixth_run_expired (high : Bool) (row : Int → Bool) (a : Int) (width t : Nat)
    (live : ∀ x, a ≤ x → x < a+width → row x = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (late : sixthRunExpiry width ≤ t) (x : Int) (lo : a ≤ x) (hi : x < a+width) :
    (sixthReplay (planarRule high) row t).2 x = false := by
  let rule := planarRule high
  let base := max 10 (fifthRunExpiry width)
  refine clippedInner_expired high (fun n => (fourthReplay rule row n).2)
    (fun n => (fifthReplay rule row n).2) (fun n => (sixthReplay rule row n).2)
    a width base t ?_ ?_ ?_ late x lo hi
  · intro age z
    change innerStep rule (sixthReplay rule row age).1.1.2 (sixthReplay rule row age).1.2
      (sixthReplay rule row age).2 z = _
    rw [sixth_prefix,fifth_prefix]
  · intro age past z l u
    have fifthLate : fifthRunExpiry width ≤ age := Nat.le_trans (Nat.le_max_right ..) past
    have fourthLate : 4*((width+1)/2) ≤ age := by
      dsimp [fifthRunExpiry] at fifthLate
      have bounded := Nat.le_max_right 6 (4*((width+1)/2))
      omega
    by_cases here : a ≤ z ∧ z < a+width
    · have b : a+(width : Int)-1+1 = a+width := by omega
      exact ⟨(fourth_isolate rule (ruleChoice high) row a (a+width-1) age z
          (fun y ylo yhi => live y ylo (by omega)) left (by simpa only [b] using right) here.1 (by omega)).trans
          (congrFun (liveInterval_inner_empty rule (ruleChoice high) a width age fourthLate).2 z),
        fifthRun_expired row high a width age live left right fifthLate z here.1 here.2⟩
    · have atGuard : z = a-1 ∨ z = a+width := by omega
      have hole : row z = false := by rcases atGuard with rfl | rfl <;> assumption
      have ten : 10 ≤ age := Nat.le_trans (Nat.le_max_left ..) past
      exact ⟨fourth_dead rule (ruleChoice high) row z hole age,
        (fifth_hole_trace high row z hole age).trans (if_neg (by omega))⟩
  · intro age past
    have ten : 10 ≤ age := Nat.le_trans (Nat.le_max_left ..) past
    exact ⟨sixth_hole_after_nine high row (a-1) left age ten,
      sixth_hole_after_nine high row (a+width) right age ten⟩

end CVLab.PeriodicColumns
