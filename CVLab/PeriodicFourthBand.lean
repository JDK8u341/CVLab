import CVLab.PeriodicThirdRuns

namespace CVLab.PeriodicColumns

abbrev FourthRows := InnerRows × (Int → Bool)

def fourthTick (rule : Rule) (band : FourthRows) : FourthRows :=
  (innerTick rule band.1,innerStep rule band.1.1.2 band.1.2 band.2)

def fourthReplay (rule : Rule) (row : Int → Bool) (t : Nat) : FourthRows :=
  iterate (fourthTick rule) t ((movingSeed row,fun _ => false),fun _ => false)

theorem fourth_prefix (rule : Rule) (row : Int → Bool) (t : Nat) :
    (fourthReplay rule row t).1 = innerReplay rule row t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change innerTick rule (fourthReplay rule row t).1 = innerTick rule (innerReplay rule row t)
    rw [ih]

theorem fourth_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (fourthReplay rule row t).2 x = evolve rule t (rowSeed origin row) (x,origin-t+3) := by
  induction t generalizing x with
  | zero =>
    have different : origin+3 ≠ origin := by omega
    simp [fourthReplay,iterate,evolve,rowSeed,beq_eq_false_iff_ne.mpr different]
  | succ t ih =>
    change innerStep rule (fourthReplay rule row t).1.1.2
      (fourthReplay rule row t).1.2 (fourthReplay rule row t).2 x = _
    rw [fourth_prefix,innerReplay_pair,funext (moving_trail_seed rule supported row origin t),
      funext (innerReplay_exact rule supported row origin t),funext ih]
    have edge : origin-((t+1 : Nat) : Int)+3 = origin-t+2 := by omega
    rw [edge,evolve,← innerStep_planar]
    rw [show origin-(t : Int)+2-1 = origin-t+1 by omega,
      show origin-(t : Int)+2+1 = origin-t+3 by omega]

theorem fourth_above (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (fourthReplay rule row t).2 x = evolve rule t (rowSeed origin row) (x,origin+t-3) := by
  rw [rowSeed_evolve_reflect rule origin _ t (x,origin+t-3)]
  change _ = evolve rule t (rowSeed (-origin) _) (x,-(origin+(t : Int)-3))
  rw [show -(origin+(t : Int)-3) = -origin-(t : Int)+3 by omega]
  exact fourth_exact rule supported row (-origin) t x

theorem fourth_first (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) :
    fourthReplay rule row 1 =
      (((rowErode row,rowErode row),rowErode row),fun _ => false) := by
  refine Prod.ext ?_ ?_
  · rw [fourth_prefix,inner_first rule supported]
  · rcases supported with rfl | rfl <;> rfl

theorem fourth_full (rule : Rule) (supported : rule = life ∨ rule = highLife) (t : Nat) :
    (fourthReplay rule (fun _ => true) t).2 = fun _ => false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change innerStep rule (fourthReplay rule (fun _ => true) t).1.1.2
      (fourthReplay rule (fun _ => true) t).1.2 (fourthReplay rule (fun _ => true) t).2 = _
    rw [fourth_prefix,inner_full rule supported,ih]
    by_cases odd : t%2 = 1
    · rcases supported with rfl | rfl <;> simp only [odd] <;> rfl
    · have even : t%2 = 0 := by omega
      rcases supported with rfl | rfl <;> simp only [even] <;> rfl

private theorem pair_one (row : Int → Bool) :
    movingReplay row 1 = (rowErode row,rowErode row) := by
  change (rowErode row,trailStep row (fun _ => false)) = _
  rw [blankBack_trailStep]

private theorem bit_bound (b : Bool) : bit b ≤ 1 := by cases b <;> decide

private theorem bit_exclusive (a b : Bool) (separate : a = true → b = false) :
    bit a + bit b ≤ 1 := by cases a <;> cases b <;> simp_all [bit]

private theorem small_birth (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (count : Nat) (small : count ≤ 2) : rule false count = false := by
  have no₃ : count ≠ 3 := by omega
  have no₆ : count ≠ 6 := by omega
  rcases supported with rfl | rfl <;> simp [life,highLife,beq_eq_false_iff_ne.mpr no₃,beq_eq_false_iff_ne.mpr no₆]

private theorem first_pair_exclusive (row : Int → Bool) (x : Int) :
    (movingReplay row 2).1 x = true → (movingReplay row 2).2 x = false := by
  let f := rowErode row
  change (movingTick (movingReplay row 1)).1 x = true → (movingTick (movingReplay row 1)).2 x = false
  rw [pair_one]
  change rowErode f x = true → trailStep f f x = false
  simp only [rowErode,trailStep]
  cases f (x-1) <;> cases f x <;> cases f (x+1) <;> decide

private theorem trail_inner_exclusive (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (x : Int) :
    (movingReplay row 2).2 x = true → (innerReplay rule row 2).2 x = false := by
  let f := rowErode row
  change (movingTick (movingReplay row 1)).2 x = true →
    (innerTick rule (innerReplay rule row 1)).2 x = false
  rw [pair_one,inner_first rule supported]
  change trailStep f f x = true → innerStep rule f f f x = false
  rcases supported with rfl | rfl <;> simp only [trailStep,innerStep,innerCount] <;>
    cases f (x-1) <;> cases f x <;> cases f (x+1) <;> decide

/-- At age three the empty margin on the second row extends to two
cells on either side of a seed hole. -/
theorem trail_drop_two (row : Int → Bool) (z : Int) (hole : row z = false)
    (t : Nat) (x : Int) (lo : z-2 ≤ x) (hi : x ≤ z+2) :
    (movingReplay row (t+3)).2 x = false := by
  by_cases near : z-1 ≤ x ∧ x ≤ z+1
  · exact (moving_near_dead row z hole (t+2) x near.1 near.2).2
  have front (u : Nat) (pos : 2 ≤ u) : (movingReplay row u).1 x = false :=
    moving_front_dead row u x z hole (by omega) (by omega)
  induction t with
  | zero =>
    let a := (movingReplay row 2).1
    let b := (movingReplay row 2).2
    have a0 := front 2 (by omega)
    have upper (far : Int) : bit (a far) + bit (b far) ≤ 1 :=
      bit_exclusive _ _ (first_pair_exclusive row far)
    change trailStep a b x = false
    rcases (show x = z-2 ∨ x = z+2 by omega) with edge | edge
    · obtain ⟨l,r⟩ := moving_near_dead row z hole 1 (x+1) (by omega) (by omega)
      change a (x+1) = false at l
      change b (x+1) = false at r
      have bound := upper (x-1)
      have middle := bit_bound (b x)
      rw [trailStep,show a x = false from a0,l,r]
      apply small_birth life (.inl rfl)
      change bit (a (x-1)) + 0 + bit (b (x-1)) + bit (b x) + 0 ≤ 2
      omega
    · obtain ⟨l,r⟩ := moving_near_dead row z hole 1 (x-1) (by omega) (by omega)
      change a (x-1) = false at l
      change b (x-1) = false at r
      have bound := upper (x+1)
      have middle := bit_bound (b x)
      unfold trailStep
      rw [show a x = false from a0, l, r]
      apply small_birth life (.inl rfl)
      change 0 + bit (a (x+1)) + 0 + bit (b x) + bit (b (x+1)) ≤ 2
      omega
  | succ t ih =>
    let a := (movingReplay row (t+3)).1
    let b := (movingReplay row (t+3)).2
    change trailStep a b x = false
    have a0 : a x = false := front (t+3) (by omega)
    have b0 : b x = false := ih
    rcases (show x = z-2 ∨ x = z+2 by omega) with edge | edge
    · obtain ⟨l,r⟩ := moving_near_dead row z hole (t+2) (x+1) (by omega) (by omega)
      change a (x+1) = false at l
      change b (x+1) = false at r
      rw [trailStep,a0,b0,l,r]
      apply small_birth life (.inl rfl)
      have f := bit_bound (a (x-1))
      have g := bit_bound (b (x-1))
      change bit (a (x-1)) + 0 + bit (b (x-1)) + 0 + 0 ≤ 2
      omega
    · obtain ⟨l,r⟩ := moving_near_dead row z hole (t+2) (x-1) (by omega) (by omega)
      change a (x-1) = false at l
      change b (x-1) = false at r
      rw [trailStep,a0,b0,l,r]
      apply small_birth life (.inl rfl)
      have f := bit_bound (a (x+1))
      have g := bit_bound (b (x+1))
      change 0 + bit (a (x+1)) + 0 + 0 + bit (b (x+1)) ≤ 2
      omega

/-- The third row's immediate neighbors of a seed hole are empty from
age three onwards. The age-two overlap exclusion starts the invariant. -/
theorem inner_drop_one (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (z : Int) (hole : row z = false)
    (t : Nat) (x : Int) (lo : z-1 ≤ x) (hi : x ≤ z+1) :
    (innerReplay rule row (t+3)).2 x = false := by
  by_cases same : x = z
  · subst x
    exact inner_dead rule supported row z hole (t+3)
  have aZero (u : Nat) (pos : 2 ≤ u) (y : Int) (lower : z-2 ≤ y) (upper : y ≤ z+2) :
      (movingReplay row u).1 y = false :=
    moving_front_dead row u y z hole (by omega) (by omega)
  induction t with
  | zero =>
    let a := (movingReplay row 2).1
    let b := (movingReplay row 2).2
    let c := (innerReplay rule row 2).2
    change innerStep rule (innerReplay rule row 2).1.1 (innerReplay rule row 2).1.2 c x = false
    rw [innerReplay_pair]
    have aL : a (x-1) = false := aZero 2 (by omega) (x-1) (by omega) (by omega)
    have a0 : a x = false := aZero 2 (by omega) x (by omega) (by omega)
    have aR : a (x+1) = false := aZero 2 (by omega) (x+1) (by omega) (by omega)
    have b0 : b x = false := (moving_near_dead row z hole 1 x lo hi).2
    have bz : b z = false := (moving_dead row z hole 2).2
    have cz : c z = false := inner_dead rule supported row z hole 2
    have upper (y : Int) : bit (b y) + bit (c y) ≤ 1 :=
      bit_exclusive _ _ (trail_inner_exclusive rule supported row y)
    change innerStep rule a b c x = false
    unfold innerStep innerCount
    rw [aL,a0,aR,b0]
    apply small_birth rule supported
    have middle := bit_bound (c x)
    rcases (show x+1 = z ∨ x-1 = z by omega) with edge | edge
    · rw [edge,bz,cz]
      have far := upper (x-1)
      change 0 + 0 + 0 + bit (b (x-1)) + 0 + bit (c (x-1)) + bit (c x) + 0 ≤ 2
      omega
    · rw [edge,bz,cz]
      have far := upper (x+1)
      change 0 + 0 + 0 + 0 + bit (b (x+1)) + 0 + bit (c x) + bit (c (x+1)) ≤ 2
      omega
  | succ t ih =>
    let a := (movingReplay row (t+3)).1
    let b := (movingReplay row (t+3)).2
    let c := (innerReplay rule row (t+3)).2
    change innerStep rule (innerReplay rule row (t+3)).1.1 (innerReplay rule row (t+3)).1.2 c x = false
    rw [innerReplay_pair]
    have aL : a (x-1) = false := aZero (t+3) (by omega) (x-1) (by omega) (by omega)
    have a0 : a x = false := aZero (t+3) (by omega) x (by omega) (by omega)
    have aR : a (x+1) = false := aZero (t+3) (by omega) (x+1) (by omega) (by omega)
    have bL : b (x-1) = false := trail_drop_two row z hole t (x-1) (by omega) (by omega)
    have b0 : b x = false := trail_drop_two row z hole t x (by omega) (by omega)
    have bR : b (x+1) = false := trail_drop_two row z hole t (x+1) (by omega) (by omega)
    change innerStep rule a b c x = false
    unfold innerStep innerCount
    rw [aL,a0,aR,bL,b0,bR,show c x = false from ih]
    apply small_birth rule supported
    have left := bit_bound (c (x-1))
    have right := bit_bound (c (x+1))
    change 0 + 0 + 0 + 0 + 0 + bit (c (x-1)) + 0 + bit (c (x+1)) ≤ 2
    omega

private theorem fourth_two_near (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (z : Int) (hole : row z = false) (x : Int) (lo : z-1 ≤ x) (hi : x ≤ z+1) :
    (fourthReplay rule row 2).2 x = false := by
  let f := rowErode row
  change (fourthTick rule (fourthReplay rule row 1)).2 x = false
  rw [fourth_first rule supported]
  change innerStep rule f f (fun _ => false) x = false
  have empty (y : Int) (lower : z-1 ≤ y) (upper : y ≤ z+1) : f y = false :=
    moving_front_dead row 1 y z hole (by omega) (by omega)
  unfold innerStep innerCount
  rw [empty x lo hi]
  apply small_birth rule supported
  rcases (show x+1 = z ∨ x-1 = z ∨ x = z by omega) with edge | edge | edge
  · have far := bit_bound (f (x-1))
    rw [edge,empty z (by omega) (by omega)]
    change bit (f (x-1)) + 0 + 0 + bit (f (x-1)) + 0 + 0 + 0 + 0 ≤ 2
    omega
  · have far := bit_bound (f (x+1))
    rw [edge,empty z (by omega) (by omega)]
    change 0 + 0 + bit (f (x+1)) + 0 + bit (f (x+1)) + 0 + 0 + 0 ≤ 2
    omega
  · subst x
    rw [empty (z-1) (by omega) (by omega),empty (z+1) (by omega) (by omega)]
    simp [bit]

/-- The fourth line preserves each original separating hole. -/
theorem fourth_dead (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (z : Int) (hole : row z = false) (t : Nat) :
    (fourthReplay rule row t).2 z = false := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ ∃ n, t = n+3 by
    by_cases small : t < 3
    · omega
    · exact .inr (.inr (.inr ⟨t-3,by omega⟩))) with rfl | rfl | rfl | ⟨n,rfl⟩
  · rfl
  · rw [fourth_first rule supported]
  · exact fourth_two_near rule supported row z hole z (by omega) (by omega)
  · induction n with
    | zero =>
      let b := (movingReplay row 2).2
      let c := (innerReplay rule row 2).2
      let d := (fourthReplay rule row 2).2
      change innerStep rule (fourthReplay rule row 2).1.1.2 (fourthReplay rule row 2).1.2 d z = false
      rw [fourth_prefix,innerReplay_pair]
      have bL : b (z-1) = false := (moving_near_dead row z hole 1 _ (by omega) (by omega)).2
      have b0 : b z = false := (moving_dead row z hole 2).2
      have bR : b (z+1) = false := (moving_near_dead row z hole 1 _ (by omega) (by omega)).2
      have c0 : c z = false := inner_dead rule supported row z hole 2
      have dL : d (z-1) = false := fourth_two_near rule supported row z hole _ (by omega) (by omega)
      have d0 : d z = false := fourth_two_near rule supported row z hole _ (by omega) (by omega)
      have dR : d (z+1) = false := fourth_two_near rule supported row z hole _ (by omega) (by omega)
      change innerStep rule b c d z = false
      unfold innerStep innerCount
      rw [bL,b0,bR,c0,dL,d0,dR]
      apply small_birth rule supported
      have left := bit_bound (c (z-1))
      have right := bit_bound (c (z+1))
      change 0 + 0 + 0 + bit (c (z-1)) + bit (c (z+1)) + 0 + 0 + 0 ≤ 2
      omega
    | succ n ih =>
      let b := (movingReplay row (n+3)).2
      let c := (innerReplay rule row (n+3)).2
      let d := (fourthReplay rule row (n+3)).2
      change innerStep rule (fourthReplay rule row (n+3)).1.1.2 (fourthReplay rule row (n+3)).1.2 d z = false
      rw [fourth_prefix,innerReplay_pair]
      have bL : b (z-1) = false := (moving_near_dead row z hole (n+2) _ (by omega) (by omega)).2
      have b0 : b z = false := (moving_dead row z hole (n+3)).2
      have bR : b (z+1) = false := (moving_near_dead row z hole (n+2) _ (by omega) (by omega)).2
      have cL : c (z-1) = false := inner_drop_one rule supported row z hole n _ (by omega) (by omega)
      have c0 : c z = false := inner_dead rule supported row z hole (n+3)
      have cR : c (z+1) = false := inner_drop_one rule supported row z hole n _ (by omega) (by omega)
      change innerStep rule b c d z = false
      unfold innerStep innerCount
      rw [bL,b0,bR,cL,c0,cR,show d z = false from ih]
      apply small_birth rule supported
      have left := bit_bound (d (z-1))
      have right := bit_bound (d (z+1))
      change 0 + 0 + 0 + 0 + 0 + bit (d (z-1)) + 0 + bit (d (z+1)) ≤ 2
      omega

theorem fourth_isolate (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (a b : Int) (t : Nat) (x : Int)
    (live : ∀ z, a ≤ z → z ≤ b → row z = true)
    (left : row (a-1) = false) (right : row (b+1) = false)
    (lo : a ≤ x) (hi : x ≤ b) :
    (fourthReplay rule row t).2 x = (fourthReplay rule (liveInterval a b) t).2 x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    let run := liveInterval a b
    have agrees (z : Int) (l : a-1 ≤ z) (r : z ≤ b+1) :
        (movingReplay row t).2 z = (movingReplay run t).2 z ∧
        (innerReplay rule row t).2 z = (innerReplay rule run t).2 z ∧
        (fourthReplay rule row t).2 z = (fourthReplay rule run t).2 z := by
      by_cases within : a ≤ z ∧ z ≤ b
      · exact ⟨(moving_isolate row a b live left right t z within.1 within.2).2,
          inner_isolate rule supported row a b live left right t z within.1 within.2,
          ih z within.1 within.2⟩
      · have edge : z = a-1 ∨ z = b+1 := by omega
        have dead : row z = false := by rcases edge with rfl | rfl <;> assumption
        have noRun : run z = false := by simp [run,liveInterval,within]
        exact ⟨(moving_dead row z dead t).2.trans (moving_dead run z noRun t).2.symm,
          (inner_dead rule supported row z dead t).trans (inner_dead rule supported run z noRun t).symm,
          (fourth_dead rule supported row z dead t).trans (fourth_dead rule supported run z noRun t).symm⟩
    obtain ⟨bL,cL,dL⟩ := agrees (x-1) (by omega) (by omega)
    obtain ⟨b0,c0,d0⟩ := agrees x (by omega) (by omega)
    obtain ⟨bR,cR,dR⟩ := agrees (x+1) (by omega) (by omega)
    change innerStep rule (fourthReplay rule row t).1.1.2 (fourthReplay rule row t).1.2
      (fourthReplay rule row t).2 x = innerStep rule (fourthReplay rule run t).1.1.2
        (fourthReplay rule run t).1.2 (fourthReplay rule run t).2 x
    simp only [fourth_prefix,innerReplay_pair,innerStep,innerCount,bL,b0,bR,cL,c0,cR,dL,d0,dR]

end CVLab.PeriodicColumns
