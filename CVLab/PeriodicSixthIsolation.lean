import CVLab.PeriodicSixthPiece

namespace CVLab.PeriodicColumns

private def edgeStart (right : Bool) (lo hi : Int) : Int := if right then hi-9 else lo

private def edgeSeedAt (right : Bool) (lo hi : Int) (d : Int) : Int :=
  if right then hi+10-d else lo-10+d

private theorem edge_coordinate (right : Bool) (lo hi : Int) (j : Fin 30) :
    edgeStart right lo hi-10+j.val =
      edgeSeedAt right lo hi ((if right then 29-j.val else j.val : Nat) : Int) := by
  have bound := j.isLt
  cases right <;> simp [edgeStart,edgeSeedAt] <;> omega

private theorem edge_sample (right : Bool) (row : Int → Bool) (lo hi : Int) (wide : lo+19 ≤ hi)
    (live : ∀ x, lo ≤ x → x ≤ hi → row x = true)
    (left : row (lo-1) = false) (rightHole : row (hi+1) = false) :
    ∃ word : BitVec 9,
      (Vector.ofFn fun i : Fin 30 => SixthColumn.mk
        (FifthColumn.seed (row (edgeStart right lo hi-10+i.val))) false) =
      Vector.ofFn (fun i => ⟨FifthColumn.seed (sixthEdgeSeed right word i),false⟩) := by
  let sample := fun d => row (edgeSeedAt right lo hi d)
  refine ⟨sampleWord sample 0 9,?_⟩
  apply Vector.ext
  intro j fits
  let i : Fin 30 := ⟨j,fits⟩
  simp only [Vector.getElem_ofFn,SixthColumn.mk.injEq,FifthColumn.seed,FifthColumn.mk.injEq,and_true]
  change row (edgeStart right lo hi-10+i.val) = sixthEdgeSeed right (sampleWord sample 0 9) i
  rw [edge_coordinate]
  let d := if right then 29-i.val else i.val
  change sample d = if d < 9 then (sampleWord sample 0 9).getLsbD d else decide (10 ≤ d)
  have bound : d < 30 := by
    have fit := i.isLt
    dsimp only [d]
    split <;> omega
  by_cases external : d < 9
  · rw [if_pos external,sampleWord_bit _ _ ⟨d,external⟩]
    simp
  · rw [if_neg external]
    by_cases interior : 10 ≤ d
    · rw [decide_eq_true interior]
      apply live <;> cases right <;> simp [edgeSeedAt] <;> omega
    · rw [decide_eq_false interior,show d = 9 by omega]
      cases right
      · simpa [sample,edgeSeedAt,show lo-10+9 = lo-1 by omega] using left
      · simpa [sample,edgeSeedAt,show hi+10-9 = hi+1 by omega] using rightHole

private theorem edge_at_ten (high right : Bool) (row other : Int → Bool) (lo hi : Int) (wide : lo+19 ≤ hi)
    (live : ∀ x, lo ≤ x → x ≤ hi → row x = true)
    (liveOther : ∀ x, lo ≤ x → x ≤ hi → other x = true)
    (left : row (lo-1) = false) (rightHole : row (hi+1) = false)
    (leftOther : other (lo-1) = false) (rightOther : other (hi+1) = false) :
    cropSixth (sixthReplay (planarRule high) row 10) (edgeStart right lo hi) 10 =
      cropSixth (sixthReplay (planarRule high) other 10) (edgeStart right lo hi) 10 := by
  obtain ⟨word, sample⟩ := edge_sample right row lo hi wide live left rightHole
  obtain ⟨word', sample'⟩ := edge_sample right other lo hi wide liveOther leftOther rightOther
  rw [← prepareSixth_exact,← prepareSixth_exact]
  unfold prepareSixth
  rw [sample, sample']
  exact (sixthEdgeAfterTen_exact high right word).trans (sixthEdgeAfterTen_exact high right word').symm

private theorem all_at_ten (high : Bool) (row other : Int → Bool) (lo hi : Int) (wide : lo+19 ≤ hi)
    (live : ∀ x, lo ≤ x → x ≤ hi → row x = true)
    (liveOther : ∀ x, lo ≤ x → x ≤ hi → other x = true)
    (left : row (lo-1) = false) (rightHole : row (hi+1) = false)
    (leftOther : other (lo-1) = false) (rightOther : other (hi+1) = false)
    (x : Int) (lower : lo ≤ x) (upper : x ≤ hi) :
    (sixthReplay (planarRule high) row 10).column x =
      (sixthReplay (planarRule high) other 10).column x := by
  have aroundEdge (right : Bool) (lo' : edgeStart right lo hi ≤ x)
      (hi' : x < edgeStart right lo hi+10) :
      (sixthReplay (planarRule high) row 10).column x =
        (sixthReplay (planarRule high) other 10).column x := by
    let start := edgeStart right lo hi
    have eq := edge_at_ten high right row other lo hi wide live liveOther left rightHole leftOther rightOther
    let j : Fin 10 := ⟨(x-start).toNat,by dsimp [start]; omega⟩
    have pos : start+(j.val : Int) = x := by dsimp [j,start]; omega
    have same := congrArg (fun v : Vector SixthColumn 10 => v[j.val]) eq
    simpa only [cropSixth,cropColumnPiece,Vector.getElem_ofFn,show edgeStart right lo hi = start from rfl,pos] using same
  by_cases atLeft : x < lo+10
  · exact aroundEdge false lower atLeft
  · by_cases atRight : hi-10 < x
    · exact aroundEdge true (by change hi-9 ≤ x; omega) (by change x < hi-9+10; omega)
    · rw [← sixthCone_exact,← sixthCone_exact]
      unfold sixthCone
      apply congrArg (runColumnCone (SixthColumn.next (planarRule high)) 10)
      apply Vector.ext
      intro i fits
      have l : lo ≤ x-10+(i : Int) := by omega
      have r : x-10+(i : Int) ≤ hi := by omega
      simpa only [Vector.getElem_ofFn] using
        congrArg (fun bit => SixthColumn.mk (FifthColumn.seed bit) false)
          ((live (x-10+(i : Int)) l r).trans (liveOther (x-10+(i : Int)) l r).symm)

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
    exact all_at_ten high row other lo hi wide live liveOther left rightHole leftOther rightOther
      (lo+j) (by omega) (by omega)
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

/-- Once the fourth and fifth rows are empty in the run, the sixth
erodes at speed one on both sides. -/
def sixthRunExpiry (width : Nat) : Nat :=
  max 10 (fifthRunExpiry width)+(width+1)/2

theorem sixth_run_expired (high : Bool) (row : Int → Bool) (a : Int) (width t : Nat)
    (live : ∀ x, a ≤ x → x < a+width → row x = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (late : sixthRunExpiry width ≤ t) (x : Int) (lo : a ≤ x) (hi : x < a+width) :
    (sixthReplay (planarRule high) row t).2 x = false := by
  let b := a+(width : Int)-1
  let r := (width+1)/2
  let base := max 10 (fifthRunExpiry width)
  let rule := planarRule high
  let signal := fun k => clipSeed (sixthReplay rule row k).2 a b
  have rightEdge : b+1 = a+(width : Int) := by dsimp [b]; omega
  have endHole : row (b+1) = false := by rwa [rightEdge]
  have enough : 4*r ≤ base := by
    have cap : fifthRunExpiry width ≤ base := Nat.le_max_right ..
    unfold fifthRunExpiry at cap
    have floor : 4*r ≤ max 6 (4*r) := Nat.le_max_right ..
    change max 6 (4*r)+r ≤ base at cap
    omega
  have tick (age : Nat) (past : base ≤ age) : signal (age+1) = rowErode (signal age) := by
    have ten : 10 ≤ age := Nat.le_trans (Nat.le_max_left ..) past
    have fifthLate : fifthRunExpiry width ≤ age := Nat.le_trans (Nat.le_max_right ..) past
    have fourthLate : 4*r ≤ age := by omega
    have fourth := (liveInterval_inner_empty rule (ruleChoice high) a width age fourthLate).2
    have upperClear (z : Int) (l : a-1 ≤ z) (u : z ≤ b+1) :
        (fourthReplay rule row age).2 z = false ∧ (fifthReplay rule row age).2 z = false := by
      by_cases here : a ≤ z ∧ z ≤ b
      · exact ⟨(fourth_isolate rule (ruleChoice high) row a b age z
            (fun y ylo yhi => live y ylo (by dsimp [b] at yhi; omega)) left endHole here.1 here.2).trans
            (congrFun fourth z),
          fifthRun_expired row high a width age live left right fifthLate z here.1 (by dsimp [b] at here; omega)⟩
      · have whereHole : z = a-1 ∨ z = b+1 := by omega
        have hole : row z = false := by rcases whereHole with rfl | rfl <;> assumption
        exact ⟨fourth_dead rule (ruleChoice high) row z hole age,
          (fifth_hole_trace high row z hole age).trans (if_neg (by omega))⟩
    have clipped (z : Int) (l : a-1 ≤ z) (u : z ≤ b+1) :
        signal age z = (sixthReplay rule row age).2 z := by
      by_cases here : a ≤ z ∧ z ≤ b
      · simp [signal,clipSeed,here]
      · have whereHole : z = a-1 ∨ z = b+1 := by omega
        have hole : row z = false := by rcases whereHole with rfl | rfl <;> assumption
        exact (show signal age z = false by simp [signal,clipSeed,here]).trans
          (sixth_hole_after_nine high row z hole age ten).symm
    funext z
    by_cases here : a ≤ z ∧ z ≤ b
    · have value : signal (age+1) z =
          innerStep rule (fourthReplay rule row age).2 (fifthReplay rule row age).2
            (sixthReplay rule row age).2 z := by
        unfold signal clipSeed
        rw [if_pos here]
        change innerStep rule (sixthReplay rule row age).1.1.2 (sixthReplay rule row age).1.2
          (sixthReplay rule row age).2 z = _
        rw [sixth_prefix,fifth_prefix]
      obtain ⟨dL,eL⟩ := upperClear (z-1) (by omega) (by omega)
      obtain ⟨d0,e0⟩ := upperClear z (by omega) (by omega)
      obtain ⟨dR,eR⟩ := upperClear (z+1) (by omega) (by omega)
      rw [value,rowErode,clipped (z-1) (by omega) (by omega),clipped z (by omega) (by omega),
        clipped (z+1) (by omega) (by omega)]
      simp only [innerStep,innerCount,dL,d0,dR,eL,e0,eR]
      cases high <;> cases (sixthReplay rule row age).2 (z-1) <;>
        cases (sixthReplay rule row age).2 z <;> cases (sixthReplay rule row age).2 (z+1) <;> decide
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

end CVLab.PeriodicColumns
