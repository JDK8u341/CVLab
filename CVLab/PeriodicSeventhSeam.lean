import CVLab.PeriodicSixthSeam
import CVLab.Certificates.SeventhNeighbors

namespace CVLab.PeriodicColumns

theorem seventh_first (high : Bool) (row : Int → Bool) :
    seventhReplay (planarRule high) row 1 =
      ((((((rowErode row,rowErode row),rowErode row),fun _ => false),fun _ => false),fun _ => false),
        fun _ => false) := by
  let rule := planarRule high
  apply Prod.ext
  · exact (seventh_prefix rule row 1).trans (Prod.ext
      ((sixth_prefix rule row 1).trans (Prod.ext
        ((fifth_prefix rule row 1).trans (fourth_first rule (ruleChoice high) row))
        (fifth_first rule (ruleChoice high) row))) (by cases high <;> rfl))
  · cases high <;> rfl

private theorem seventhAfterOne_exact (high : Bool) (row : Int → Bool) (t : Nat) (x : Int) :
    runColumnCone (SeventhColumn.next (planarRule high)) t
      (Vector.ofFn fun i => ⟨SixthColumn.eroded (rowErode row (x-t+i.val)),false⟩) =
      (seventhReplay (planarRule high) row (t+1)).column x := by
  let rule := planarRule high
  have first := seventh_first high row
  have step := runColumnCone_exact (seventhTick rule) SeventhRows.column (SeventhColumn.next rule)
    (seventhTick_column rule) t (seventhReplay rule row 1) x
  rw [first] at step
  change _ = (iterate (seventhTick rule) (t+1) (seventhSeed row)).column x
  rw [show t+1 = 1+t by omega,iterate_split]
  change _ = (iterate (seventhTick rule) t (seventhReplay rule row 1)).column x
  rw [first]
  exact step

private theorem gap_sample (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (t l r : Nat) (x : Int) (shape : l+3+r = 2*t+1)
    (place : z-(l : Int)-1 = x-t) :
    checkSeventhGap high t l r shape (sampleWord (rowErode row) (z-l-1) l)
        (sampleWord (rowErode row) (z+2) r) =
      (seventhReplay (planarRule high) row (t+1)).column x := by
  unfold checkSeventhGap erodedGapSeventh
  rw [erodedGapColumns_exact row z hole]
  have input : ((Vector.ofFn (fun (i : Fin (l+3+r)) => SixthColumn.eroded
        (rowErode row (z-l-1+i.val)))).map (fun c => SeventhColumn.mk c false)).cast shape =
      Vector.ofFn (fun i : Fin (2*t+1) => SeventhColumn.mk
        (SixthColumn.eroded (rowErode row (x-t+i.val))) false) := by
    apply Vector.ext
    intro i fits
    simp only [Vector.getElem_cast,Vector.getElem_map,Vector.getElem_ofFn]
    exact congrArg (fun p => SeventhColumn.mk (SixthColumn.eroded (rowErode row (p+i))) false) place
  rw [input]
  exact seventhAfterOne_exact high row t x

private theorem late_of_shift {p : Nat → Prop} {start t : Nat}
    (known : ∀ n, p (n+start)) (late : start ≤ t) : p t := by
  have clock : t-start+start = t := by omega
  exact clock ▸ known (t-start)

private theorem inner_right_zero (high : Bool) (d e f : Int → Bool) (x : Int)
    (dL : d (x-1) = false) (dM : d x = false) (dR : d (x+1) = false)
    (eL : e (x-1) = false) (eM : e x = false)
    (fL : f (x-1) = false) (fM : f x = false) :
    innerStep (planarRule high) d e f x = false := by
  simp only [innerStep,innerCount,dL,dM,dR,eL,eM,fL,fM]
  cases high <;> cases e (x+1) <;> cases f (x+1) <;> decide

private theorem right_zero_induct (high : Bool) (d e f : Nat → Int → Bool) (x : Int) (base : Nat)
    (update : ∀ age, f (age+1) x = innerStep (planarRule high) (d age) (e age) (f age) x)
    (front : ∀ age, base ≤ age → ∀ y, x-1 ≤ y → y ≤ x+1 → d age y = false)
    (middle : ∀ age, base ≤ age → e age (x-1) = false ∧ e age x = false)
    (back : ∀ age, base ≤ age → f age (x-1) = false)
    (initial : f base x = false) (age : Nat) (late : base ≤ age) : f age x = false := by
  apply late_of_shift (p := fun age => f age x = false) _ late
  intro n
  induction n with
  | zero => simpa only [Nat.zero_add] using initial
  | succ n ih =>
    have next : n+1+base = n+base+1 := by omega
    rw [next,update]
    obtain ⟨eL,eM⟩ := middle (n+base) (by omega)
    exact inner_right_zero high _ _ _ x (front _ (by omega) _ (by omega) (by omega))
      (front _ (by omega) _ (by omega) (by omega)) (front _ (by omega) _ (by omega) (by omega))
      eL eM (back _ (by omega)) ih

private theorem second_right_after_five (high : Bool) (row : Int → Bool) (z : Int)
    (hole : row z = false) (age : Nat) (late : 5 ≤ age) (y : Int)
    (lo : z-2 ≤ y) (hi : y ≤ z+3) : (movingReplay row age).2 y = false := by
  by_cases near : y ≤ z+2
  · exact late_of_shift (p := fun t => (movingReplay row t).2 y = false)
      (fun n => trail_drop_two row z hole n y lo near) (by omega : 3 ≤ age)
  have pos : y = z+3 := by omega
  subst y
  apply late_of_shift (p := fun t => (movingReplay row t).2 (z+3) = false) _ late
  intro t
  induction t with
  | zero =>
    have eq := gap_sample high row z hole 4 0 6 (z+3) rfl (by omega)
    have read := congrArg (fun c : SeventhColumn => c.outer.outer.second) eq
    simp only [second_at_five_gap_check] at read
    simpa only [SeventhRows.column,SixthRows.column,FifthRows.column,seventh_prefix,sixth_prefix,
      fifth_prefix,fourth_prefix,innerReplay_pair] using read.symm
  | succ n ih =>
    let a := (movingReplay row (n+5)).1
    let b := (movingReplay row (n+5)).2
    have update (k : Nat) : (movingReplay row (k+1)).2 (z+3) =
        trailStep (movingReplay row k).1 (movingReplay row k).2 (z+3) := rfl
    rw [show n+1+5 = n+5+1 by omega,update]
    change trailStep a b (z+3) = false
    have aL : a (z+3-1) = false := moving_front_dead row (n+5) (z+3-1) z hole (by omega) (by omega)
    have aM : a (z+3) = false := moving_front_dead row (n+5) (z+3) z hole (by omega) (by omega)
    have aR : a (z+3+1) = false := moving_front_dead row (n+5) (z+3+1) z hole (by omega) (by omega)
    have bL : b (z+3-1) = false := trail_drop_two row z hole (n+2) (z+3-1) (by omega) (by omega)
    rw [trailStep,aL,aM,aR,bL,show b (z+3) = false from ih]
    cases b (z+3+1) <;> decide

private theorem third_right_after_seven (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (age : Nat) (late : 7 ≤ age) (y : Int) (lo : z-1 ≤ y) (hi : y ≤ z+3) :
    (innerReplay (planarRule high) row age).2 y = false := by
  let rule := planarRule high
  have close (t : Nat) (old : 5 ≤ t) (x : Int) (l : z-1 ≤ x) (u : x ≤ z+2) :
      (innerReplay rule row t).2 x = false := by
    by_cases near : x ≤ z+1
    · exact late_of_shift (p := fun age => (innerReplay rule row age).2 x = false)
        (fun n => inner_drop_one rule (ruleChoice high) row z hole n x l near) (by omega : 3 ≤ t)
    · rw [show x = z+2 by omega]
      exact late_of_shift (p := fun age => (innerReplay rule row age).2 (z+2) = false)
        (third_right_after_five high row z hole) old
  by_cases near : y ≤ z+2
  · exact close age (by omega) y lo near
  rw [show y = z+3 by omega]
  apply right_zero_induct high (fun t => (movingReplay row t).1) (fun t => (movingReplay row t).2)
    (fun t => (innerReplay rule row t).2) (z+3) 7 _ _ _ _ _ age late
  · intro t
    change innerStep rule (innerReplay rule row t).1.1 (innerReplay rule row t).1.2
      (innerReplay rule row t).2 (z+3) = _
    rw [innerReplay_pair]
  · intro t l x lower upper
    exact moving_front_dead row t x z hole (by omega) (by omega)
  · intro t l
    exact ⟨second_right_after_five high row z hole t (by omega) _ (by omega) (by omega),
      second_right_after_five high row z hole t (by omega) _ (by omega) (by omega)⟩
  · intro t l
    exact close t (by omega) _ (by omega) (by omega)
  · have read := congrArg (fun c : SeventhColumn => c.outer.outer.third)
      (gap_sample high row z hole 6 2 8 (z+3) rfl (by omega))
    simp only [third_at_seven_gap_check] at read
    simpa only [SeventhRows.column,SixthRows.column,FifthRows.column,seventh_prefix,sixth_prefix,
      fifth_prefix,fourth_prefix] using read.symm

private theorem fourth_right_after_seven (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (age : Nat) (late : 7 ≤ age) (y : Int) (lo : z-1 ≤ y) (hi : y ≤ z+2) :
    (fourthReplay (planarRule high) row age).2 y = false := by
  let rule := planarRule high
  have close (t : Nat) (old : 5 ≤ t) (x : Int) (l : z-1 ≤ x) (u : x ≤ z+1) :
      (fourthReplay rule row t).2 x = false :=
    late_of_shift (p := fun age => (fourthReplay rule row age).2 x = false)
      (fun n => fourth_near_after_five high row z hole n x l u) old
  by_cases near : y ≤ z+1
  · exact close age (by omega) y lo near
  rw [show y = z+2 by omega]
  apply right_zero_induct high (fun t => (movingReplay row t).2) (fun t => (innerReplay rule row t).2)
    (fun t => (fourthReplay rule row t).2) (z+2) 7 _ _ _ _ _ age late
  · intro t
    change innerStep rule (fourthReplay rule row t).1.1.2 (fourthReplay rule row t).1.2
      (fourthReplay rule row t).2 (z+2) = _
    rw [fourth_prefix,innerReplay_pair]
  · intro t l x lower upper
    exact second_right_after_five high row z hole t (by omega) _ (by omega) (by omega)
  · intro t l
    exact ⟨third_right_after_seven high row z hole t l _ (by omega) (by omega),
      third_right_after_seven high row z hole t l _ (by omega) (by omega)⟩
  · intro t l
    exact close t (by omega) _ (by omega) (by omega)
  · have read := congrArg (fun c : SeventhColumn => c.outer.outer.fourth)
      (gap_sample high row z hole 6 3 7 (z+2) rfl (by omega))
    simp only [fourth_at_seven_gap_check] at read
    simpa only [SeventhRows.column,SixthRows.column,FifthRows.column,seventh_prefix,sixth_prefix,
      fifth_prefix] using read.symm

private theorem fifth_right_after_nine (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (age : Nat) (late : 9 ≤ age) :
    (fifthReplay (planarRule high) row age).2 (z+2) = false := by
  let rule := planarRule high
  apply right_zero_induct high (fun t => (innerReplay rule row t).2) (fun t => (fourthReplay rule row t).2)
    (fun t => (fifthReplay rule row t).2) (z+2) 9 _ _ _ _ _ age late
  · intro t
    change innerStep rule (fifthReplay rule row t).1.1.2 (fifthReplay rule row t).1.2
      (fifthReplay rule row t).2 (z+2) = _
    rw [fifth_prefix,fourth_prefix]
  · intro t l x lower upper
    exact third_right_after_seven high row z hole t (by omega) _ (by omega) (by omega)
  · intro t l
    exact ⟨fourth_right_after_seven high row z hole t (by omega) _ (by omega) (by omega),
      fourth_right_after_seven high row z hole t (by omega) _ (by omega) (by omega)⟩
  · intro t l
    exact late_of_shift (p := fun age => (fifthReplay rule row age).2 (z+2-1) = false)
      (fun n => fifth_near_after_six high row z hole n (z+2-1) (by omega) (by omega)) (by omega : 7 ≤ t)
  · have read := congrArg (fun c : SeventhColumn => c.outer.outer.fifth)
      (gap_sample high row z hole 8 5 9 (z+2) rfl (by omega))
    simp only [fifth_at_nine_gap_check] at read
    simpa only [SeventhRows.column,SixthRows.column,FifthRows.column,seventh_prefix,sixth_prefix] using read.symm

/-- The upper rows needed by the seventh-line separator cease feeding it
at age ten in Life and age eleven in HighLife. -/
def seventhErosionStart (high : Bool) : Nat := if high then 11 else 10

private theorem sixth_right_after_start (high : Bool) (row : Int → Bool) (z : Int)
    (hole : row z = false) (age : Nat) (late : seventhErosionStart high ≤ age) :
    (sixthReplay (planarRule high) row age).2 (z+1) = false := by
  let rule := planarRule high
  have bound : 10 ≤ seventhErosionStart high := by cases high <;> decide
  apply right_zero_induct high (fun t => (fourthReplay rule row t).2) (fun t => (fifthReplay rule row t).2)
    (fun t => (sixthReplay rule row t).2) (z+1) (seventhErosionStart high) _ _ _ _ _ age late
  · intro t
    change innerStep rule (sixthReplay rule row t).1.1.2 (sixthReplay rule row t).1.2
      (sixthReplay rule row t).2 (z+1) = _
    rw [sixth_prefix,fifth_prefix]
  · intro t l x lower upper
    exact fourth_right_after_seven high row z hole t (by omega) _ (by omega) (by omega)
  · intro t l
    refine ⟨?_,?_⟩
    · exact late_of_shift (p := fun age => (fifthReplay rule row age).2 (z+1-1) = false)
        (fun n => fifth_near_after_six high row z hole n (z+1-1) (by omega) (by omega)) (by omega : 7 ≤ t)
    · exact late_of_shift (p := fun age => (fifthReplay rule row age).2 (z+1) = false)
        (fun n => fifth_near_after_six high row z hole n (z+1) (by omega) (by omega)) (by omega : 7 ≤ t)
  · intro t l
    rw [show z+1-1 = z by omega]
    exact sixth_hole_after_nine high row z hole t (by omega)
  · cases high
    · have read := congrArg (fun c : SeventhColumn => c.outer.sixth)
        (gap_sample false row z hole 9 7 9 (z+1) rfl (by omega))
      simp only [sixth_at_ten_gap_check] at read
      simpa only [SeventhRows.column,SixthRows.column,seventh_prefix,seventhErosionStart,if_false,
        Bool.false_eq_true] using read.symm
    · have read := congrArg (fun c : SeventhColumn => c.outer.sixth)
        (gap_sample true row z hole 10 8 10 (z+1) rfl (by omega))
      simp only [sixth_at_eleven_gap_check] at read
      simpa only [SeventhRows.column,SixthRows.column,seventh_prefix,seventhErosionStart,if_true] using read.symm

theorem sixth_near_after_start (high : Bool) (row : Int → Bool) (z : Int)
    (hole : row z = false) (age : Nat) (late : seventhErosionStart high ≤ age)
    (x : Int) (lo : z-1 ≤ x) (hi : x ≤ z+1) : (sixthReplay (planarRule high) row age).2 x = false := by
  rcases (show x = z-1 ∨ x = z ∨ x = z+1 by omega) with atLeft | atHole | atRight
  · subst x
    let mirror := fun y => row (-y)
    have h : mirror (-z) = false := by simpa [mirror] using hole
    rw [sixth_exact _ (ruleChoice high) _ 0,row_flip]
    change evolve (planarRule high) age (rowSeed 0 mirror) (-(z-1),0-(age : Int)+5) = false
    rw [show -(z-1) = -z+1 by omega,← sixth_exact _ (ruleChoice high)]
    exact sixth_right_after_start high mirror (-z) h age late
  · have bound : 10 ≤ seventhErosionStart high := by cases high <;> decide
    exact atHole.symm ▸ sixth_hole_after_nine high row z hole age (by omega)
  · exact atRight.symm ▸ sixth_right_after_start high row z hole age late

theorem seventh_hole_erodes (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (age : Nat) (late : seventhErosionStart high ≤ age) :
    (seventhReplay (planarRule high) row (age+1)).2 z =
      rowErode (seventhReplay (planarRule high) row age).2 z := by
  let rule := planarRule high
  let e := (fifthReplay rule row age).2
  let f := (sixthReplay rule row age).2
  let g := (seventhReplay rule row age).2
  change innerStep rule (seventhReplay rule row age).1.1.2
    (seventhReplay rule row age).1.2 g z = rowErode g z
  rw [seventh_prefix,sixth_prefix]
  change innerStep rule e f g z = rowErode g z
  have bound : 7 ≤ seventhErosionStart high := by cases high <;> decide
  have E (y : Int) (l : z-1 ≤ y) (u : y ≤ z+1) : e y = false :=
    late_of_shift (p := fun t => (fifthReplay rule row t).2 y = false)
      (fun n => fifth_near_after_six high row z hole n y l u) (by omega : 7 ≤ age)
  have F (y : Int) (l : z-1 ≤ y) (u : y ≤ z+1) : f y = false :=
    sixth_near_after_start high row z hole age late y l u
  rw [innerStep,innerCount,rowErode,E (z-1) (by omega) (by omega),E z (by omega) (by omega),
    E (z+1) (by omega) (by omega),F (z-1) (by omega) (by omega),F z (by omega) (by omega),
    F (z+1) (by omega) (by omega)]
  cases high <;> cases g (z-1) <;> cases g z <;> cases g (z+1) <;> decide

private theorem seventh_at_start (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false) :
    (seventhReplay (planarRule high) row (seventhErosionStart high)).2 z = false := by
  cases high
  · have read := congrArg SeventhColumn.seventh (gap_sample false row z hole 9 8 8 z rfl (by omega))
    simp only [seventh_at_ten_gap_check] at read
    simpa only [SeventhRows.column,seventhErosionStart,Bool.false_eq_true,if_false] using read.symm
  · have read := congrArg SeventhColumn.seventh (gap_sample true row z hole 10 9 9 z rfl (by omega))
    simp only [seventh_at_eleven_gap_check] at read
    simpa only [SeventhRows.column,seventhErosionStart,if_true] using read.symm

private theorem seventh_at_nine_life (row : Int → Bool) (z : Int) (hole : row z = false) :
    (seventhReplay (planarRule false) row 9).2 z = false := by
  have valid (q : Int) :
      (rowErode row (q-1) && !(rowErode row q) && rowErode row (q+1)) = false := by
    cases left : rowErode row (q-1) <;> cases right : rowErode row (q+1) <;> simp [left,right]
    exact erode_fill row q left right
  have word (start : Int) :
      let w := sampleWord (rowErode row) start 7
      (w.getLsbD 2 && !(w.getLsbD 3) && w.getLsbD 4) = false := by
    dsimp only
    rw [sampleWord_bit _ _ (⟨2,by decide⟩ : Fin 7),sampleWord_bit _ _ (⟨3,by decide⟩ : Fin 7),
      sampleWord_bit _ _ (⟨4,by decide⟩ : Fin 7)]
    simpa only [show start+3-1 = start+2 by omega,show start+3+1 = start+4 by omega] using valid (start+3)
  have read := congrArg SeventhColumn.seventh (gap_sample false row z hole 8 7 7 z rfl (by omega))
  simp only [seventh_at_nine_life_gap_check _ _ (word _) (word _)] at read
  simpa only [SeventhRows.column] using read.symm

/-- The earliest universal blank clock of the seventh moving line. -/
def seventhHoleSettled (high : Bool) : Nat := if high then 11 else 9

theorem seventh_hole_settled (high : Bool) (row : Int → Bool) (z : Int) (hole : row z = false)
    (age : Nat) (late : seventhHoleSettled high ≤ age) :
    (seventhReplay (planarRule high) row age).2 z = false := by
  by_cases ready : seventhErosionStart high ≤ age
  · apply late_of_shift (p := fun t => (seventhReplay (planarRule high) row t).2 z = false) _ ready
    intro n
    induction n with
    | zero => simpa only [Nat.zero_add] using seventh_at_start high row z hole
    | succ n ih =>
      rw [show n+1+seventhErosionStart high = n+seventhErosionStart high+1 by omega,
        seventh_hole_erodes high row z hole _ (by omega),rowErode,ih,Bool.and_false,Bool.false_and]
  · cases high
    · have a : age = 9 := by
        change 9 ≤ age at late
        change ¬10 ≤ age at ready
        omega
      subst age
      exact seventh_at_nine_life row z hole
    · exact False.elim (ready late)

/-- The last possible live clock is achieved in both rules. -/
theorem seventh_hole_settled_sharp (high : Bool) :
    ∃ row : Int → Bool, row 0 = false ∧
      (seventhReplay (planarRule high) row (seventhHoleSettled high-1)).2 0 = true := by
  let row := if high then fun x => liveInterval (-10) (-6) x ||
      liveInterval (-4) (-1) x || liveInterval 1 5 x
    else liveInterval 1 7
  let age := seventhHoleSettled high-1
  refine ⟨row, ?_, ?_⟩
  · cases high <;> rfl
  · have out := congrArg SeventhColumn.seventh (seventhCone_exact (planarRule high) row age 0)
    change _ = (seventhReplay (planarRule high) row age).2 0 at out
    rw [← out]
    cases high <;> decide +kernel

/-- Both neighbors of a seed hole have ceased contributing on the
seventh line by these clocks. -/
def seventhNeighborsSettled (high : Bool) : Nat := if high then 13 else 11

private theorem seventh_right_after_neighbors (high : Bool) (row : Int → Bool)
    (z : Int) (hole : row z = false) (age : Nat) (late : seventhNeighborsSettled high ≤ age) :
    (seventhReplay (planarRule high) row age).2 (z+1) = false := by
  let rule := planarRule high
  have mature : seventhErosionStart high ≤ seventhNeighborsSettled high := by cases high <;> decide
  have settled : seventhHoleSettled high ≤ seventhNeighborsSettled high := by cases high <;> decide
  have nine : 9 ≤ seventhNeighborsSettled high := by cases high <;> decide
  apply right_zero_induct high (fun t => (fifthReplay rule row t).2) (fun t => (sixthReplay rule row t).2)
    (fun t => (seventhReplay rule row t).2) (z+1) (seventhNeighborsSettled high) _ _ _ _ _ age late
  · intro t
    change innerStep rule (seventhReplay rule row t).1.1.2 (seventhReplay rule row t).1.2
      (seventhReplay rule row t).2 (z+1) = _
    rw [seventh_prefix,sixth_prefix]
  · intro t past x lo hi
    by_cases close : x ≤ z+1
    · exact late_of_shift (p := fun n => (fifthReplay rule row n).2 x = false)
        (fun n => fifth_near_after_six high row z hole n x (by omega) close) (by omega : 7 ≤ t)
    · have position : x = z+2 := by omega
      exact position.symm ▸ fifth_right_after_nine high row z hole t (by omega)
  · intro t past
    exact ⟨sixth_near_after_start high row z hole t (Nat.le_trans mature past) _ (by omega) (by omega),
      sixth_near_after_start high row z hole t (Nat.le_trans mature past) _ (by omega) (by omega)⟩
  · intro t past
    rw [show z+1-1 = z by omega]
    exact seventh_hole_settled high row z hole t (Nat.le_trans settled past)
  · cases high
    · have sample := congrArg SeventhColumn.seventh (gap_sample false row z hole 10 8 10 (z+1) rfl (by omega))
      simp only [seventh_right_at_eleven_check] at sample
      simpa only [SeventhRows.column,seventhNeighborsSettled,Bool.false_eq_true,if_false] using sample.symm
    · have sample := congrArg SeventhColumn.seventh (gap_sample true row z hole 12 10 12 (z+1) rfl (by omega))
      simp only [seventh_right_at_thirteen_check] at sample
      simpa only [SeventhRows.column,seventhNeighborsSettled,if_true] using sample.symm

theorem seventh_near_after_neighbors (high : Bool) (row : Int → Bool) (z : Int)
    (hole : row z = false) (age : Nat) (late : seventhNeighborsSettled high ≤ age)
    (x : Int) (lo : z-1 ≤ x) (hi : x ≤ z+1) : (seventhReplay (planarRule high) row age).2 x = false := by
  rcases (show x = z-1 ∨ x = z ∨ x = z+1 by omega) with atLeft | atHole | atRight
  · subst x
    let mirror := fun y => row (-y)
    have h : mirror (-z) = false := by simpa [mirror] using hole
    rw [seventh_exact _ (ruleChoice high) _ 0,row_flip]
    change evolve (planarRule high) age (rowSeed 0 mirror) (-(z-1),0-(age : Int)+6) = false
    rw [show -(z-1) = -z+1 by omega,← seventh_exact _ (ruleChoice high)]
    exact seventh_right_after_neighbors high mirror (-z) h age late
  · have bound : seventhHoleSettled high ≤ seventhNeighborsSettled high := by cases high <;> decide
    exact atHole.symm ▸ seventh_hole_settled high row z hole age (Nat.le_trans bound late)
  · exact atRight.symm ▸ seventh_right_after_neighbors high row z hole age late

end CVLab.PeriodicColumns
