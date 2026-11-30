import CVLab.LocalPolynomialEvolution

namespace CVLab

/-- Samples on a square of radius r. Each entry is a cell rather than an
    index into the set of all configurations of that square. -/
abbrev PolynomialConeGrid (radius : Nat) :=
  Vector (Vector Bool (2*radius+1)) (2*radius+1)

private def conePoint (center : Point) (radius : Nat)
    (i j : Fin (2*radius+1)) : Point :=
  (center.1 + (i.val : Int) - radius, center.2 + (j.val : Int) - radius)

private theorem conePoint_inside (center : Point) (radius : Nat)
    (i j : Fin (2*radius+1)) : within radius center (conePoint center radius i j) := by
  have ix := i.isLt
  have jy := j.isLt
  unfold conePoint
  omega

def polynomialConeSample (center : Point) (radius : Nat) (input : Config) : PolynomialConeGrid radius :=
  Vector.ofFn fun i => Vector.ofFn fun j => input (conePoint center radius i j)

private def coneGridRead {radius : Nat} (center : Point) (grid : PolynomialConeGrid radius)
    (site : Point) : Bool :=
  if inside : within radius center site then
    let x := (site.1-center.1+radius).toNat
    let y := (site.2-center.2+radius).toNat
    let row := grid[x]'(by dsimp [x]; omega)
    row[y]'(by dsimp [y]; omega)
  else false

private theorem coneGridRead_sample (center : Point) (radius : Nat) (input : Config)
    (site : Point) (inside : within radius center site) :
    coneGridRead center (polynomialConeSample center radius input) site = input site := by
  rw [coneGridRead,dif_pos inside]
  unfold polynomialConeSample
  simp only [Vector.getElem_ofFn]
  apply congrArg input
  apply Prod.ext
  · have h : 0 ≤ site.1-center.1+radius := by omega
    simp only [conePoint,Int.toNat_of_nonneg h]
    omega
  · have h : 0 ≤ site.2-center.2+radius := by omega
    simp only [conePoint,Int.toNat_of_nonneg h]
    omega

/-- This layer consumes a stored grid and evaluates one copy of the local
    polynomial per output site. Neighboring cells share the previous layer. -/
def polynomialConeLayer {rule : Rule} (encoding : LocalPolynomialRule rule)
    (center : Point) {radius : Nat} (previous : PolynomialConeGrid (radius+1)) :
    PolynomialConeGrid radius :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    encoding.formula.eval (fun offset => coneGridRead center previous (add (conePoint center radius i j) offset))

theorem polynomialConeLayer_sound {rule : Rule} (encoding : LocalPolynomialRule rule)
    (center : Point) (radius : Nat) (input : Config) :
    polynomialConeLayer encoding center (polynomialConeSample center (radius+1) input) =
      polynomialConeSample center radius (step rule input) := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [polynomialConeLayer,polynomialConeSample,Vector.getElem_ofFn]
  rw [← encoding.sound]
  apply BooleanPolynomial.eval_congr
  intro offset listed
  apply coneGridRead_sample
  have outer := conePoint_inside center radius ⟨i,hi⟩ ⟨j,hj⟩
  have delta := encoding.stencil offset listed
  simp only [add]
  omega

def polynomialConeRun {rule : Rule} (encoding : LocalPolynomialRule rule)
    (center : Point) : (time : Nat) → PolynomialConeGrid time → PolynomialConeGrid 0
  | 0, grid => grid
  | time+1, grid => polynomialConeRun encoding center time (polynomialConeLayer encoding center grid)

theorem polynomialConeRun_sound {rule : Rule} (encoding : LocalPolynomialRule rule)
    (center : Point) (time : Nat) (input : Config) :
    polynomialConeRun encoding center time (polynomialConeSample center time input) =
      polynomialConeSample center 0 (evolve rule time input) := by
  induction time generalizing input with
  | zero => rfl
  | succ t ih =>
    rw [polynomialConeRun,polynomialConeLayer_sound,ih]
    exact congrArg (polynomialConeSample center 0) (by
      simpa only [evolve, Nat.add_comm 1 t] using (evolve_add rule 1 t input).symm)

def polynomialConeCell {rule : Rule} (encoding : LocalPolynomialRule rule)
    (center : Point) (time : Nat) (input : Config) : Bool :=
  (polynomialConeRun encoding center time (polynomialConeSample center time input))[0][0]

theorem polynomialConeCell_sound {rule : Rule} (encoding : LocalPolynomialRule rule)
    (center : Point) (time : Nat) (input : Config) :
    polynomialConeCell encoding center time input = evolve rule time input center := by
  rw [polynomialConeCell,polynomialConeRun_sound]
  have same : conePoint center 0 0 0 = center := by
    apply Prod.ext <;> simp [conePoint]
  simp only [polynomialConeSample,Vector.getElem_ofFn]
  change evolve rule time input (conePoint center 0 0 0) = _
  rw [same]

private def directConeLayer (rule : Rule) (center : Point) {radius : Nat}
    (previous : PolynomialConeGrid (radius+1)) : PolynomialConeGrid radius :=
  polynomialConeSample center radius (step rule (coneGridRead center previous))

private theorem directConeLayer_sound (rule : Rule) (center : Point) (radius : Nat) (input : Config) :
    directConeLayer rule center (polynomialConeSample center (radius+1) input) =
      polynomialConeSample center radius (step rule input) := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [directConeLayer,polynomialConeSample,Vector.getElem_ofFn]
  apply step_local rule
  intro point close
  apply coneGridRead_sample
  have inside := conePoint_inside center radius ⟨i,hi⟩ ⟨j,hj⟩
  omega

private def directConeRun (rule : Rule) (center : Point) (radius : Nat) :
    (time : Nat) → PolynomialConeGrid (radius+time) → PolynomialConeGrid radius
  | 0, grid => grid
  | t+1, grid => directConeRun rule center radius t (directConeLayer rule center grid)

private theorem directConeRun_sound (rule : Rule) (center : Point) (radius time : Nat) (input : Config) :
    directConeRun rule center radius time (polynomialConeSample center (radius+time) input) =
      polynomialConeSample center radius (evolve rule time input) := by
  induction time generalizing input with
  | zero => rfl
  | succ time ih =>
    rw [directConeRun]
    change directConeRun rule center radius time
      (directConeLayer rule center (polynomialConeSample center ((radius+time)+1) input)) = _
    rw [directConeLayer_sound,ih]
    have steps := evolve_add rule 1 time input
    rw [Nat.add_comm 1 time] at steps
    exact congrArg (polynomialConeSample center radius) steps.symm

/-- Observe a whole square at the indicated time. This evaluator reuses
    each row of the previous layer and calls the given counting rule directly. -/
def directConeConfig (rule : Rule) (center : Point) (radius time : Nat) (input : Config) : Config :=
  coneGridRead center (directConeRun rule center radius time (polynomialConeSample center (radius+time) input))

theorem directConeConfig_sound (rule : Rule) (center : Point) (radius time : Nat) (input : Config) :
    agreeWithin radius center (directConeConfig rule center radius time input) (evolve rule time input) := by
  intro site close
  rw [directConeConfig,directConeRun_sound]
  exact coneGridRead_sample _ _ _ _ close

/-- Number of local update nodes in the shared cone for one queried cell.
    The time-zero layer consists of input variables only. -/
def polynomialConeUpdates : Nat → Nat
  | 0 => 0
  | time+1 => polynomialConeUpdates time + (2*time+1)^2

theorem polynomialConeUpdates_closed (time : Nat) :
    3 * polynomialConeUpdates time + time = 4 * time^3 := by
  induction time with
  | zero => rfl
  | succ t ih =>
    calc
      3 * polynomialConeUpdates (t+1) + (t+1) =
          (3 * polynomialConeUpdates t + t) + (3 * (2*t+1)^2 + 1) := by
        simp only [polynomialConeUpdates,Nat.mul_add]
        omega
      _ = 4 * t^3 + (3 * (2*t+1)^2 + 1) := by rw [ih]
      _ = 4 * (t+1)^3 := by
        simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add,
          Nat.mul_one,Nat.mul_assoc]
        rw [show t * (2*t) = 2*(t*t) from Nat.mul_left_comm t 2 t]
        omega

end CVLab
