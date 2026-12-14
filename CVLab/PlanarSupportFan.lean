import CVLab.PlanarSupport

namespace CVLab.PlanarSupport

/-! Within a target's backward square, two integer normals per octant are
complete for *all* the half-plane tests with the iterated two-tick budget.
This does not assert completeness for deciding whether the target is live. -/

/-- An offset, measured relative to the output location. -/
def Inside (t : Nat) (x y : Int) : Prop :=
  -(t : Int) ≤ x ∧ x ≤ t ∧ -(t : Int) ≤ y ∧ y ≤ t

/-- A support test passes if at least one initial live cell in the
    backward square lies on the non-rejected side of the line. -/
def Pass (t : Nat) (seed : Int → Int → Prop) (p q : Int) : Prop :=
  ∃ x y, seed x y ∧ Inside t x y ∧ p*x+q*y ≤ budget p q t

/-- One octant, with both boundary rays. A different witness is allowed
    for each direction. -/
def Octant (t : Nat) (seed : Int → Int → Prop) : Prop :=
  ∀ p q : Int, 0 ≤ p → p ≤ q → Pass t seed p q

/-- The second test's normal. At t=1 the first test suffices on its own. -/
def diagonal (t : Nat) : Point :=
  if t%2 = 0 then (1,1) else if t = 1 then (1,2)
  else (3*((t/2 : Nat) : Int),3*((t/2 : Nat) : Int)+1)

theorem shallow_budget (p q : Int) (t : Nat) (pos : 0 ≤ p) (low : 2*p ≤ q) :
    budget p q t = (q-p)*(t : Int) := by
  have first : one p q = q-p := by unfold one; omega
  have pair : two p q = (q-p)+(q-p) := by unfold two; omega
  unfold budget
  rw [pair,first,Int.mul_add,Int.mul_comm _ (q-p),Int.mul_comm _ (q-p),← Int.mul_add,← Int.mul_add]
  congr 1
  omega

theorem middle_budget (p q : Int) (t : Nat) (mid : q ≤ 2*p) (hi : 3*p ≤ 2*q) :
    budget p q t = p*(t : Int) := by
  have first : one p q = p := by unfold one; omega
  have pair : two p q = p+p := by unfold two; omega
  unfold budget
  rw [pair,first,Int.mul_add,Int.mul_comm _ p,Int.mul_comm _ p,← Int.mul_add,← Int.mul_add]
  congr 1
  omega

theorem steep_budget (p q : Int) (t : Nat) (pos : 0 ≤ p) (hi : 2*q ≤ 3*p) :
    budget p q t = (2*q-p)*((t/2 : Nat) : Int)+p*((t%2 : Nat) : Int) := by
  have first : one p q = p := by unfold one; omega
  have pair : two p q = 2*q-p := by unfold two; omega
  unfold budget
  rw [pair,first,Int.mul_comm _ (2*q-p),Int.mul_comm _ p]

theorem slope_test (t : Nat) (x y : Int) :
    1*x+2*y ≤ budget 1 2 t ↔ x+2*y ≤ (t : Int) := by
  rw [shallow_budget _ _ _ (by decide) (by decide),show (2-1 : Int) = 1 by decide,
      Int.one_mul,Int.one_mul]

private theorem small_slope (t : Nat) (x y p q : Int) (pos : 0 ≤ p) (low : 2*p ≤ q)
    (fit : Inside t x y) (test : x+2*y ≤ (t : Int)) :
    p*x+q*y ≤ budget p q t := by
  rw [shallow_budget p q t pos low,Int.sub_mul]
  have one := Int.mul_le_mul_of_nonneg_left test (show 0 ≤ q by omega)
  have two := Int.mul_le_mul_of_nonneg_left fit.1 (show 0 ≤ q-2*p by omega)
  rw [Int.mul_add,Int.mul_left_comm q 2] at one
  simp only [Int.mul_neg,Int.sub_mul,Int.mul_assoc] at two
  omega

private theorem medium_slope (t : Nat) (x y p q : Int) (ord : p ≤ q)
    (mid : q ≤ 2*p) (hi : 3*p ≤ 2*q ∨ t ≤ 1) (fit : Inside t x y)
    (test : x+2*y ≤ (t : Int)) : p*x+q*y ≤ budget p q t := by
  have same : budget p q t = p*(t : Int) := by
    rcases hi with small | early
    · exact middle_budget p q t mid small
    · have first : one p q = p := by unfold one; omega
      rw [budget,first,show t/2 = 0 by omega,show t%2 = t by omega,Int.ofNat_zero,
        Int.zero_mul,Int.zero_add,Int.mul_comm]
  rw [same]
  have one := Int.mul_le_mul_of_nonneg_left test (show 0 ≤ q by omega)
  have two := Int.mul_le_mul_of_nonneg_left fit.2.1 (show 0 ≤ 2*p-q by omega)
  rw [Int.mul_add,Int.mul_left_comm q 2] at one
  simp only [Int.sub_mul,Int.mul_assoc] at two
  omega

/-- Integral geometry of the second test, odd ages. Compared with
    x+y ≤ k+1, only the single tip (-k,2k+1) must be excluded. -/
theorem odd_test (t : Nat) (odd : t%2 = 1) (late : 3 ≤ t) (x y : Int)
    (fit : Inside t x y) :
    (diagonal t).1*x+(diagonal t).2*y ≤ budget (diagonal t).1 (diagonal t).2 t ↔
      let k : Int := ((t/2 : Nat) : Int)
      x+y ≤ k+1 ∧ (x+y = k+1 → y ≤ 2*k) := by
  let k : Int := ((t/2 : Nat) : Int)
  have h : (t : Int) = 2*k+1 := by unfold k; omega
  have positive : 1 ≤ k := by omega
  have key : diagonal t = (3*k,3*k+1) := by simp [diagonal,odd,show t ≠ 1 by omega,k]
  rw [key]
  change 3*k*x+(3*k+1)*y ≤ budget (3*k) (3*k+1) t ↔ x+y ≤ k+1 ∧ _
  rw [steep_budget _ _ _ (by omega) (by omega),odd,Int.ofNat_one,Int.mul_one,
    show 2*(3*k+1)-3*k = 3*k+2 by omega,Int.add_mul,Int.one_mul,Int.add_mul]
  change 3*k*x+(3*k*y+y) ≤ 3*k*k+2*k+3*k ↔ x+y ≤ k+1 ∧ (x+y = k+1 → y ≤ 2*k)
  have top := fit.2.1
  have side := fit.2.2.2
  constructor
  · intro passes
    constructor
    · apply Int.le_of_not_gt
      intro far
      have conflict := Int.mul_le_mul_of_nonneg_left (show k+1+1 ≤ x+y by omega)
        (show 0 ≤ 3*k by omega)
      simp only [Int.mul_add,Int.mul_one] at conflict
      omega
    · intro edge
      have same := congrArg (fun v => 3*k*v) edge
      simp only [Int.mul_add,Int.mul_one] at same
      omega
  · rintro ⟨front,tip⟩
    by_cases edge : x+y = k+1
    · have same := congrArg (fun v => 3*k*v) edge
      simp only [Int.mul_add,Int.mul_one] at same
      have := tip edge
      omega
    · have behind := Int.mul_le_mul_of_nonneg_left (show x+y ≤ k by omega) (show 0 ≤ 3*k by omega)
      rw [Int.mul_add] at behind
      omega

theorem even_test (t : Nat) (even : t%2 = 0) (x y : Int) :
    (diagonal t).1*x+(diagonal t).2*y ≤ budget (diagonal t).1 (diagonal t).2 t ↔
      x+y ≤ ((t/2 : Nat) : Int) := by
  have key : diagonal t = (1,1) := by simp [diagonal,even]
  rw [key]
  change 1*x+1*y ≤ budget 1 1 t ↔ _
  rw [steep_budget _ _ _ (by decide) (by decide),even,show (2*1-1 : Int) = 1 by decide]
  simp

private theorem large_slope (t : Nat) (x y p q : Int) (late : 2 ≤ t) (pos : 0 ≤ p)
    (ord : p ≤ q) (hi : 2*q ≤ 3*p) (fit : Inside t x y)
    (test : (diagonal t).1*x+(diagonal t).2*y ≤ budget (diagonal t).1 (diagonal t).2 t) :
    p*x+q*y ≤ budget p q t := by
  let k : Int := ((t/2 : Nat) : Int)
  have side := fit.2.2.2
  have base (h : x+y ≤ k) : p*x+p*y ≤ p*k := by
    simpa only [Int.mul_add] using Int.mul_le_mul_of_nonneg_left h pos
  have rim (h : y ≤ 2*k) : q*y-p*y ≤ 2*(q*k)-2*(p*k) := by
    have e := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ q-p by omega)
    rw [Int.mul_left_comm (q-p) 2,Int.sub_mul,Int.sub_mul,Int.mul_sub] at e
    exact e
  rw [steep_budget _ _ _ pos hi,Int.sub_mul,Int.mul_assoc]
  by_cases even : t%2 = 0
  · have front := base ((even_test t even x y).mp test)
    have top := rim (by unfold k; omega)
    rw [even,Int.ofNat_zero,Int.mul_zero]
    change p*x+q*y ≤ 2*(q*k)-p*k+0
    omega
  · have odd : t%2 = 1 := by omega
    obtain ⟨front,tip⟩ := (odd_test t odd (by omega) x y fit).mp test
    rw [odd,Int.ofNat_one,Int.mul_one]
    change p*x+q*y ≤ 2*(q*k)-p*k+p
    by_cases edge : x+y = k+1
    · have top := rim (tip edge)
      have same := congrArg (fun v => p*v) edge
      simp only [Int.mul_add,Int.mul_one] at same
      omega
    · have back := base (by unfold k at *; omega)
      have top := Int.mul_le_mul_of_nonneg_left (show y ≤ 2*k+1 by unfold k; omega)
        (show 0 ≤ q-p by omega)
      rw [Int.mul_add,Int.mul_left_comm (q-p) 2,Int.sub_mul,Int.sub_mul,
        Int.mul_sub,Int.mul_one] at top
      omega

/-- All integer normals in one octant reduce to two pass/fail tests.
    No regularity or finiteness of the initial configuration is assumed. -/
theorem octant_iff (t : Nat) (seed : Int → Int → Prop) :
    Octant t seed ↔ Pass t seed 1 2 ∧ Pass t seed (diagonal t).1 (diagonal t).2 := by
  constructor
  · intro every
    refine ⟨every 1 2 (by decide) (by decide),every _ _ ?_ ?_⟩ <;>
      unfold diagonal <;> split <;> first | decide | split <;> simp <;> omega
  · rintro ⟨slope,diag⟩ p q pos ord
    obtain ⟨x,y,lit,fit,test⟩ := slope
    have low := (slope_test t x y).mp test
    by_cases small : 2*p ≤ q
    · exact ⟨x,y,lit,fit,small_slope t x y p q pos small fit low⟩
    by_cases middle : 3*p ≤ 2*q ∨ t ≤ 1
    · exact ⟨x,y,lit,fit,medium_slope t x y p q ord (by omega) middle fit low⟩
    obtain ⟨a,b,active,close,near⟩ := diag
    exact ⟨a,b,active,close,large_slope t a b p q (by omega) pos ord (by omega) close near⟩

theorem required_octant (r : Rule) (supported : r = life ∨ r = highLife)
    (X : Config) (t : Nat) (x y : Int) (lit : evolve r t X (x,y) = true) :
    Octant t (fun i j => X (x+i,y+j) = true) := by
  intro p q pos ord
  obtain ⟨⟨a,b⟩,near,live,fit⟩ := required r supported p q pos ord X t x y lit
  refine ⟨a-x,b-y,?_,?_,fit⟩
  · simpa only [show x+(a-x) = a by omega,show y+(b-y) = b by omega] using live
  · unfold Inside; omega

/-- In one octant and at odd ages ≥ 3 the largest coefficient 3k+1 is
    optimal even against a whole family of smaller normals. The two-point
    seed passes *every* normal with q ≤ 3k, but it fails the second test. -/
theorem odd_height_sharp (k : Nat) (positive : 0 < k) :
    ∃ seed : Int → Int → Prop,
      (∀ p q : Int, 0 ≤ p → p ≤ q → q ≤ 3*(k : Int) → Pass (2*k+1) seed p q) ∧
      ¬ Octant (2*k+1) seed := by
  let n : Int := k
  let t := 2*k+1
  have odd : t%2 = 1 := by unfold t; omega
  have late : 3 ≤ t := by unfold t; omega
  have half : ((t/2 : Nat) : Int) = n := by unfold t n; omega
  have size : (t : Int) = 2*n+1 := by unfold t n; omega
  have left : Inside t (-n) (2*n+1) := by unfold Inside; omega
  have right : Inside t (2*n+1) (1-n) := by unfold Inside; omega
  let seed := fun x y : Int => x = -n ∧ y = 2*n+1 ∨ x = 2*n+1 ∧ y = 1-n
  refine ⟨seed,?_,?_⟩
  · intro p q pos ord upper
    by_cases same : p = q
    · subst q
      refine ⟨-n,2*n+1,Or.inl ⟨rfl,rfl⟩,left,?_⟩
      change p*(-n)+p*(2*n+1) ≤ budget p p t
      rw [steep_budget _ _ _ pos (by omega),odd,half,Int.ofNat_one,Int.mul_one,
        show 2*p-p = p by omega,Int.mul_add,Int.mul_one,Int.mul_neg,Int.mul_left_comm p 2]
      omega
    refine ⟨2*n+1,1-n,Or.inr ⟨rfl,rfl⟩,right,?_⟩
    have slope : 2*n+1+2*(1-n) ≤ (t : Int) := by omega
    change p*(2*n+1)+q*(1-n) ≤ budget p q t
    by_cases low : 2*p ≤ q
    · exact small_slope t _ _ p q pos low right slope
    by_cases mid : 3*p ≤ 2*q
    · exact medium_slope t _ _ p q ord (by omega) (.inl mid) right slope
    have room := Int.mul_le_mul_of_nonneg_right (show 1 ≤ q-p by omega) (show 0 ≤ n by omega)
    rw [Int.one_mul,Int.sub_mul] at room
    rw [steep_budget _ _ _ pos (by omega),odd,half,Int.ofNat_one,Int.mul_one,
      Int.mul_add,Int.mul_one,Int.mul_left_comm p 2,Int.mul_sub,Int.mul_one,Int.sub_mul,
      Int.mul_assoc]
    change q ≤ 3*n at upper
    omega
  · intro all
    obtain ⟨x,y,live,near,hit⟩ := ((octant_iff t seed).mp all).2
    have tip := (odd_test t odd late x y near).mp hit
    dsimp only at tip
    rw [half] at tip
    unfold seed at live
    rcases live with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/-- At t ≥ 2 one existential offset test cannot replace the two in
    an octant. This also rules out arbitrary predicates on *one* witness:
    two singleton sets fail, but their union passes. -/
theorem two_needed (t : Nat) (late : 2 ≤ t) :
    ∃ a b : Int → Int → Prop, ¬ Octant t a ∧ ¬ Octant t b ∧
      Octant t (fun x y => a x y ∨ b x y) := by
  let k : Int := ((t/2 : Nat) : Int)
  let u := (t : Int)-2*k-1
  let a := fun x y : Int => x = t ∧ y = 0
  let b := fun x y : Int => x = u ∧ y = k+1
  have left : Inside t (t : Int) 0 := by unfold Inside; omega
  have right : Inside t u (k+1) := by unfold Inside u k; omega
  refine ⟨a,b,?_,?_,(octant_iff ..).mpr ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨x,y,⟨rfl,rfl⟩,near,hit⟩ := ((octant_iff ..).mp h).2
    by_cases e : t%2 = 0
    · have := (even_test t e _ _).mp hit
      omega
    · have := (odd_test t (by omega) (by omega) _ _ near).mp hit
      omega
  · intro h
    obtain ⟨x,y,⟨rfl,rfl⟩,_,hit⟩ := ((octant_iff ..).mp h).1
    have := (slope_test ..).mp hit
    unfold u at this
    omega
  · exact ⟨t,0,Or.inl ⟨rfl,rfl⟩,left,(slope_test ..).mpr (by omega)⟩
  · refine ⟨u,k+1,Or.inr ⟨rfl,rfl⟩,right,?_⟩
    by_cases e : t%2 = 0
    · apply (even_test t e _ _).mpr
      unfold u k
      omega
    · apply (odd_test t (by omega) (by omega) _ _ right).mpr
      unfold u k
      omega

end CVLab.PlanarSupport
