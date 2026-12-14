import CVLab.Locality

namespace CVLab.PlanarSupport

/-- An initial support condition, not an assumption that a half-plane is full.
    The configuration may be infinite. The coefficients need not be primitive. -/
def Above (p q a : Int) (X : Config) : Prop :=
  ∀ x y : Int, X (x,y) = true → a ≤ p*x+q*y

/-- No birth from fewer than three neighbors. Survival is unconstrained. -/
def Sparse (r : Rule) : Prop := ∀ n, n < 3 → r false n = false

/-- Used for the two-step improvement near the diagonal. -/
def Crowded (r : Rule) : Prop := ∀ n, 4 ≤ n → n ≤ 5 → r true n = false

def one (p q : Int) := max p (q-p)

def two (p q : Int) := min (2*one p q) (2*q-p)

def budget (p q : Int) (t : Nat) : Int :=
  ((t/2 : Nat) : Int)*two p q + ((t%2 : Nat) : Int)*one p q

theorem sparse (r : Rule) (supported : r = life ∨ r = highLife) : Sparse r := by
  intro n h
  rcases supported with rfl|rfl <;> simp [highLife,life] <;> omega

theorem crowded (r : Rule) (supported : r = life ∨ r = highLife) : Crowded r := by
  intro n h _
  rcases supported with rfl|rfl <;> simp [highLife,life] <;> omega

private theorem count (X : Config) (x y : Int) : neighborCount X (x,y) =
    bit (X (x-1,y-1)) + bit (X (x,y-1)) + bit (X (x+1,y-1)) +
    bit (X (x-1,y)) + bit (X (x+1,y)) +
    bit (X (x-1,y+1)) + bit (X (x,y+1)) + bit (X (x+1,y+1)) := by
  rw [neighborCount,← List.countP_eq_length_filter]
  simp only [moore,add,Prod.fst,Prod.snd,List.countP_cons,List.countP_nil,
    Int.add_zero,Int.add_neg_eq_sub,bit]
  omega

private theorem dark {p q a : Int} {X : Config} (h : Above p q a X)
    (x y : Int) (far : p*x+q*y < a) : X (x,y) = false := by
  apply Bool.eq_false_iff.mpr
  intro lit
  have := h x y lit
  omega

/-- Beyond the q-p barrier, the only possible parents are E, N and NE.
    Thus all three are forced for a birth. The inequalities include
    p=0 and p=q, where distinct offsets can have equal potential. -/
private theorem forced (r : Rule) (small : Sparse r) (p q : Int) (nonneg : 0 ≤ p)
    (ordered : p ≤ q) (a : Int) (X : Config) (h : Above p q a X)
    (x y : Int) (far : p*x+q*y+(q-p) < a) (lit : step r X (x,y) = true) :
    X (x+1,y) = true ∧ X (x,y+1) = true ∧ X (x+1,y+1) = true := by
  have center := dark h x y (by omega)
  have need : 3 ≤ neighborCount X (x,y) := by
    apply Nat.le_of_not_lt
    intro low
    rw [step,center,small _ low] at lit
    contradiction
  rw [count,dark h (x-1) (y-1) (by simp only [Int.mul_sub,Int.mul_one]; omega),
    dark h x (y-1) (by simp only [Int.mul_sub,Int.mul_one]; omega),
    dark h (x+1) (y-1) (by simp only [Int.mul_add,Int.mul_sub,Int.mul_one]; omega),
    dark h (x-1) y (by simp only [Int.mul_sub,Int.mul_one]; omega),
    dark h (x-1) (y+1) (by simp only [Int.mul_add,Int.mul_sub,Int.mul_one]; omega)] at need
  cases east : X (x+1,y) <;> cases north : X (x,y+1) <;> cases both : X (x+1,y+1) <;>
    simp [east,north,both,bit] at need ⊢

/-- One tick. The value is the third largest of the eight neighbor
    potentials, counting ties. This requires no survival hypothesis. -/
theorem first (r : Rule) (small : Sparse r) (p q : Int) (nonneg : 0 ≤ p)
    (ordered : p ≤ q) (a : Int) (X : Config) (h : Above p q a X) :
    Above p q (a-one p q) (step r X) := by
  intro x y lit
  apply Int.le_of_not_gt
  unfold one
  intro far
  have east := (forced r small p q nonneg ordered a X h x y (by omega) lit).1
  have := h _ _ east
  rw [Int.mul_add,Int.mul_one] at this
  omega

/-- Two ticks. The potential 2q-p uses a different obstruction: both
    forced axial births would overcrowd the forced diagonal survivor. -/
theorem second (r : Rule) (small : Sparse r) (dense : Crowded r) (p q : Int)
    (nonneg : 0 ≤ p) (ordered : p ≤ q) (a : Int) (X : Config) (h : Above p q a X) :
    Above p q (a-two p q) (step r (step r X)) := by
  intro x y lit
  have advance := first r small p q nonneg ordered a X h
  have twice := first r small p q nonneg ordered _ _ advance x y lit
  have sharper : a-(2*q-p) ≤ p*x+q*y := by
    apply Int.le_of_not_gt
    intro far
    have one_le : one p q ≤ q := by unfold one; omega
    obtain ⟨east,north,corner⟩ := forced r small p q nonneg ordered _ _ advance x y (by omega) lit
    obtain ⟨e,common,ne⟩ := forced r small p q nonneg ordered _ _ h (x+1) y
      (by rw [Int.mul_add,Int.mul_one]; omega) east
    obtain ⟨_,n,en⟩ := forced r small p q nonneg ordered _ _ h x (y+1)
      (by rw [Int.mul_add,Int.mul_one]; omega) north
    have countRange : 4 ≤ neighborCount X (x+1,y+1) ∧ neighborCount X (x+1,y+1) ≤ 5 := by
      rw [count,Int.add_sub_cancel,Int.add_sub_cancel,e,n,ne,en,
        dark h x y (by omega),dark h (x+1) y (by rw [Int.mul_add,Int.mul_one]; omega),
        dark h x (y+1) (by rw [Int.mul_add,Int.mul_one]; omega)]
      cases X (x+1+1,y+1+1) <;> decide
    rw [step,common,dense _ countRange.1 countRange.2] at corner
    contradiction
  unfold two
  omega

theorem bound_general (r : Rule) (small : Sparse r) (dense : Crowded r) (p q : Int)
    (nonneg : 0 ≤ p) (ordered : p ≤ q) (a : Int) (X : Config) (h : Above p q a X) (t : Nat) :
    Above p q (a-budget p q t) (evolve r t X) := by
  have even (k : Nat) :
      Above p q (a-(k : Int)*two p q) (evolve r (2*k) X) := by
    induction k with
    | zero => simpa [evolve] using h
    | succ k ih =>
      rw [Nat.mul_succ,evolve,evolve,Int.natCast_succ,Int.add_mul,Int.one_mul,
        show a-((k : Int)*two p q+two p q) = a-(k : Int)*two p q-two p q by omega]
      exact second r small dense p q nonneg ordered _ _ ih
  unfold budget
  by_cases parity : t%2 = 0
  · rw [parity,Int.natCast_zero,Int.zero_mul,Int.add_zero]
    simpa only [show 2*(t/2) = t by omega] using even (t/2)
  · rw [show t%2 = 1 by omega,Int.natCast_one,Int.one_mul]
    have odd := first r small p q nonneg ordered _ _ (even (t/2))
    rw [show a-(((t/2 : Nat) : Int)*two p q+one p q) =
      a-((t/2 : Nat) : Int)*two p q-one p q by omega]
    change Above p q _ (evolve r (2*(t/2)+1) X) at odd
    rw [show 2*(t/2)+1 = t by omega] at odd
    exact odd

theorem bound (r : Rule) (supported : r = life ∨ r = highLife) (p q : Int) (nonneg : 0 ≤ p)
    (ordered : p ≤ q) (a : Int) (X : Config) (h : Above p q a X) (t : Nat) :
    Above p q (a-budget p q t) (evolve r t X) :=
  bound_general r (sparse r supported) (crowded r supported) p q nonneg ordered a X h t

/-- All thresholds and all configurations, including infinite ones. -/
def Works (r : Rule) (p q : Int) (t : Nat) (b : Int) : Prop :=
  ∀ (a : Int) (X : Config), Above p q a X → Above p q (a-b) (evolve r t X)

private theorem listed (p q a : Int) (cells : List Point)
    (all : ∀ z ∈ cells, a ≤ p*z.1+q*z.2) : Above p q a (finitePattern cells) := by
  intro x y live
  exact all (x,y) (List.contains_iff_mem.mp live)

/-- The crowding hypothesis is exact for this family of upper bounds.
    If either S4 or S5 is allowed, a five- or six-cell seed violates even
    the single diagonal two-tick inequality. -/
theorem crowded_iff (r : Rule) (small : Sparse r) (birth : r false 3 = true) :
    Crowded r ↔ Works r 1 1 2 1 := by
  constructor
  · intro dense a X h
    exact second r small dense 1 1 (by decide) (by decide) a X h
  · intro works n lo hi
    apply Bool.eq_false_iff.mpr
    intro survive
    let four : List Point := [(2,0),(1,1),(2,1),(0,2),(1,2)]
    let cells := if n = 4 then four else (2,2) :: four
    let X := finitePattern cells
    have above : Above 1 1 2 X := by
      apply listed
      unfold cells
      split <;> simp [four]
    have a : step r X (1,0) = true := by
      unfold X cells; split <;> exact birth
    have b : step r X (0,1) = true := by
      unfold X cells; split <;> exact birth
    have c : step r X (1,1) = true := by
      rcases (show n = 4 ∨ n = 5 by omega) with rfl | rfl <;> exact survive
    have barrier := first r small 1 1 (by decide) (by decide) _ _ above
    have hit : evolve r 2 X (0,0) = true := by
      change r (step r X (0,0)) (neighborCount (step r X) (0,0)) = true
      rw [dark barrier 0 0 (by decide),count,dark barrier (0-1) (0-1) (by decide),
        dark barrier 0 (0-1) (by decide),dark barrier (0+1) (0-1) (by decide),
        dark barrier (0-1) 0 (by decide),dark barrier (0-1) (0+1) (by decide),
        show (0+1 : Int) = 1 by decide,a,b,c]
      exact birth
    have := works _ _ above 0 0 hit
    omega

/-- A three-cell witness realizes the third neighbor potential. -/
theorem one_attained (r : Rule) (supported : r = life ∨ r = highLife)
    (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q) :
    ∃ cells : List Point, cells.length = 3 ∧ Above p q (one p q) (finitePattern cells) ∧
      evolve r 1 (finitePattern cells) (0,0) = true := by
  by_cases low : 2*p ≤ q
  · refine ⟨[(-1,1),(0,1),(1,1)],rfl,listed _ _ _ _ ?_,?_⟩
    · simp [one]; omega
    · rcases supported with rfl|rfl <;> decide
  · refine ⟨[(1,0),(0,1),(1,1)],rfl,listed _ _ _ _ ?_,?_⟩
    · simp [one]; omega
    · rcases supported with rfl|rfl <;> decide

/-- At two ticks only two witness patterns are needed. A horizontal
    bar covers the shallow branch. The other pattern makes two births
    and a three-neighbor survivor, attaining min(2p, 2q-p). -/
theorem two_attained (r : Rule) (supported : r = life ∨ r = highLife)
    (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q) :
    ∃ cells : List Point, cells.length = 5 ∧ Above p q (two p q) (finitePattern cells) ∧
      evolve r 2 (finitePattern cells) (0,0) = true := by
  by_cases low : 2*p ≤ q
  · refine ⟨[(-2,2),(-1,2),(0,2),(1,2),(2,2)],rfl,listed _ _ _ _ ?_,?_⟩
    · simp [one,two]; omega
    · rcases supported with rfl|rfl <;> decide
  · refine ⟨[(1,2),(2,1),(1,1),(-1,2),(2,0)],rfl,listed _ _ _ _ ?_,?_⟩
    · simp [one,two]; omega
    · rcases supported with rfl|rfl <;> decide

theorem exact_one (r : Rule) (supported : r = life ∨ r = highLife)
    (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q) (b : Int) :
    Works r p q 1 b ↔ one p q ≤ b := by
  constructor
  · intro claim
    obtain ⟨cells,_,fit,live⟩ := one_attained r supported p q nonneg ordered
    have := claim _ _ fit 0 0 live
    simp only [Int.mul_zero,Int.add_zero] at this
    omega
  · intro enough a X fit x y lit
    have := first r (sparse r supported) p q nonneg ordered a X fit x y lit
    omega

theorem exact_two (r : Rule) (supported : r = life ∨ r = highLife)
    (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q) (b : Int) :
    Works r p q 2 b ↔ two p q ≤ b := by
  constructor
  · intro claim
    obtain ⟨cells,_,fit,live⟩ := two_attained r supported p q nonneg ordered
    have := claim _ _ fit 0 0 live
    simp only [Int.mul_zero,Int.add_zero] at this
    omega
  · intro enough a X fit x y lit
    have := second r (sparse r supported) (crowded r supported) p q nonneg ordered a X fit x y lit
    omega

/-- A necessary initial witness *inside the backward square* of a live
    target. A distant outlier cannot invalidate this local rejection test. -/
theorem required (r : Rule) (supported : r = life ∨ r = highLife)
    (p q : Int) (nonneg : 0 ≤ p) (ordered : p ≤ q)
    (X : Config) (t : Nat) (x y : Int) (lit : evolve r t X (x,y) = true) :
    ∃ z : Point, within t (x,y) z ∧ X z = true ∧
      p*(z.1-x)+q*(z.2-y) ≤ budget p q t := by
  let clip : Config := fun z => if within t (x,y) z then X z else false
  have same := evolve_local r t (p := (x,y)) (x := clip) (y := X)
    (fun z near => if_pos near)
  apply Classical.byContradiction
  intro no
  have start : Above p q (p*x+q*y+budget p q t+1) clip := by
    intro i j active
    unfold clip at active
    split at active
    · rename_i close
      have far : ¬ p*(i-x)+q*(j-y) ≤ budget p q t :=
        fun h => no ⟨(i,j),close,active,h⟩
      rw [Int.mul_sub,Int.mul_sub] at far
      omega
    · contradiction
  have impossible := bound r supported p q nonneg ordered _ _ start t x y (same.trans lit)
  omega

end CVLab.PlanarSupport
