import CVLab.PeriodicUniformJumps

namespace CVLab.PeriodicColumns

private def halfLine (j : Int) : Bool := decide (0 ≤ j)

/-- A transition from dead to live, observed after `clock` Life block updates.
At the first positive clock only the boundary survives. -/
def readLifeTransition : Nat → Int → Bool
  | 0, j => halfLine j
  | n+1, j => readLifeBlock n j

private theorem halfLine_step : uniformBlockStep false halfLine = uniformBlockImpulse := by
  funext j
  rcases (show j < 0 ∨ j = 0 ∨ 1 ≤ j by omega) with below | rfl | above
  · simp [uniformBlockStep,halfLine,uniformBlockImpulse,show ¬ 0 ≤ j-1 by omega,
      show ¬ 0 ≤ j by omega,show j ≠ 0 by omega]
  · decide
  · simp [uniformBlockStep,halfLine,uniformBlockImpulse,show 0 ≤ j-1 by omega,
      show 0 ≤ j by omega,show j ≠ 0 by omega]

theorem readLifeTransition_exact (clock : Nat) (edge : Int) :
    (fun j => readLifeTransition clock (j-edge)) =
      iterate (uniformBlockStep false) clock (fun j => halfLine (j-edge)) := by
  rw [uniformBlockEvolution_shift]
  cases clock with
  | zero => rfl
  | succ n =>
    change (fun j => readLifeBlock n (j-edge)) = _
    rw [readLifeBlock_exact,show n+1 = 1+n by omega,iterate_split]
    change _ = (fun j => iterate (uniformBlockStep false) n (uniformBlockStep false halfLine) (j-edge))
    rw [halfLine_step]

private def transitionParity (read : Int → Bool) (edges : List Int) : Bool :=
  edges.foldl (fun acc edge => Bool.xor acc (read edge)) false

private theorem transitionParity_start (read : Int → Bool) (edges : List Int) (bit : Bool) :
    edges.foldl (fun acc edge => Bool.xor acc (read edge)) bit =
      Bool.xor bit (transitionParity read edges) := by
  unfold transitionParity
  induction edges generalizing bit with
  | nil => simp
  | cons edge tail ih =>
    simp only [List.foldl_cons,Bool.false_xor]
    rw [ih (Bool.xor bit (read edge)),ih (read edge),Bool.xor_assoc]

private theorem transitionParity_cons (read : Int → Bool) (edge : Int) (edges : List Int) :
    transitionParity read (edge::edges) = Bool.xor (read edge) (transitionParity read edges) := by
  simpa only [transitionParity,List.foldl_cons,Bool.false_xor] using
    transitionParity_start read edges (read edge)

private theorem transitionParity_append (read : Int → Bool) (a b : List Int) :
    transitionParity read (a++b) = Bool.xor (transitionParity read a) (transitionParity read b) := by
  unfold transitionParity
  rw [List.foldl_append]
  exact transitionParity_start read b _

/-- A horizontally uniform Life block input with finitely many transitions.
`background` is the value to the left of all boundaries. Equal entries
refer to the same transition and cancel in pairs. -/
structure LifeBandSeed where
  background : Bool
  edges : List Int

/-- Read a block directly from the boundaries at any block clock. -/
def LifeBandSeed.read (seed : LifeBandSeed) (clock : Nat) (j : Int) : Bool :=
  Bool.xor (if clock = 0 then seed.background else false)
    (transitionParity (fun edge => readLifeTransition clock (j-edge)) seed.edges)

private theorem transitionParity_count (read : Int → Bool) (edges : List Int) :
    transitionParity read edges = decide (edges.countP read % 2 = 1) := by
  induction edges with
  | nil => rfl
  | cons edge tail ih =>
    rw [transitionParity_cons,ih]
    by_cases selected : read edge = true
    · simp only [selected,List.countP_cons,if_true,Bool.true_xor]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      omega
    · simp [Bool.eq_false_iff.mpr selected,List.countP_cons]

theorem LifeBandSeed.read_count (seed : LifeBandSeed) (clock : Nat) (j : Int) :
    seed.read clock j = Bool.xor (if clock = 0 then seed.background else false)
      (decide (seed.edges.countP (fun edge => readLifeTransition clock (j-edge)) % 2 = 1)) := by
  rw [LifeBandSeed.read,transitionParity_count]

private theorem lifeConstant (bit : Bool) (clock : Nat) :
    iterate (uniformBlockStep false) clock (fun _ => bit) =
      fun _ => if clock = 0 then bit else false := by
  induction clock with
  | zero => rfl
  | succ n ih =>
    rw [iterate,ih]
    funext j
    simp [uniformBlockStep,Bool.xor_self]

private theorem LifeBandSeed.read_cons (bit : Bool) (edge : Int) (tail : List Int) (q : Nat) :
    (LifeBandSeed.mk bit (edge::tail)).read q =
      uniformBlockMerge false (fun j => readLifeTransition q (j-edge)) ((LifeBandSeed.mk bit tail).read q) := by
  funext j
  simp only [LifeBandSeed.read,transitionParity_cons,uniformBlockMerge_life]
  rw [← Bool.xor_assoc,Bool.xor_comm (if q = 0 then bit else false),Bool.xor_assoc]

/-- The endpoint reader implements the same dynamics as the unrestricted
block representation. Its cost depends on the number of endpoints. -/
theorem LifeBandSeed.read_exact (seed : LifeBandSeed) (clock : Nat) :
    seed.read clock = iterate (uniformBlockStep false) clock (seed.read 0) := by
  obtain ⟨bit,edges⟩ := seed
  induction edges with
  | nil =>
    change (fun _ => Bool.xor (if clock = 0 then bit else false) false) =
      iterate (uniformBlockStep false) clock (fun _ => Bool.xor (if (0 : Nat) = 0 then bit else false) false)
    simpa only [Bool.xor_false,if_pos rfl] using (lifeConstant bit clock).symm
  | cons edge tail ih =>
    rw [read_cons,read_cons bit edge tail 0,uniformBlockEvolution_merge,← ih,readLifeTransition_exact clock]
    rfl

/-- Empty and reversed intervals are represented by the blank input. -/
def LifeBandSeed.interval (lo hi : Int) : LifeBandSeed :=
  if lo ≤ hi then ⟨false,[lo,hi+1]⟩ else ⟨false,[]⟩

theorem LifeBandSeed.interval_exact (lo hi : Int) : (interval lo hi).read 0 = liveInterval lo hi := by
  funext j
  by_cases ordered : lo ≤ hi
  · simp only [interval,if_pos ordered,LifeBandSeed.read,transitionParity_cons,
      transitionParity,List.foldl_nil,readLifeTransition,halfLine,Bool.false_xor,Bool.xor_false]
    by_cases lower : lo ≤ j <;> by_cases upper : j ≤ hi <;>
      simp [liveInterval,lower,upper,show 0 ≤ j-lo ↔ lo ≤ j by omega,show 0 ≤ j-(hi+1) ↔ ¬ j ≤ hi by omega] <;> omega
  · simp [interval,ordered,LifeBandSeed.read,transitionParity,liveInterval,show ¬ (lo ≤ j ∧ j ≤ hi) by omega]

/-- Superpose two inputs in the Life block algebra. -/
def LifeBandSeed.merge (a b : LifeBandSeed) : LifeBandSeed :=
  ⟨Bool.xor a.background b.background,a.edges++b.edges⟩

theorem LifeBandSeed.read_merge (a b : LifeBandSeed) (clock : Nat) :
    (a.merge b).read clock = uniformBlockMerge false (a.read clock) (b.read clock) := by
  rw [read_exact,read_exact a,read_exact b,← uniformBlockEvolution_merge]
  congr 1
  funext j
  simp only [merge,LifeBandSeed.read,transitionParity_append,uniformBlockMerge_life,if_pos rfl]
  generalize a.background = a₀
  generalize b.background = b₀
  generalize transitionParity _ a.edges = a₁
  generalize transitionParity _ b.edges = b₁
  revert a₀ b₀ a₁ b₁
  decide +kernel

/-- Join adjacent intervals by canceling the two occurrences of their seam. -/
theorem LifeBandSeed.joinIntervals_exact (lo mid hi : Int) (left : lo ≤ mid) (right : mid < hi)
    (clock : Nat) :
    ((interval lo mid).merge (interval (mid+1) hi)).read clock = (interval lo hi).read clock := by
  funext j
  have middle : mid+1 ≤ hi := by omega
  have whole : lo ≤ hi := by omega
  have cancel (x y : Bool) : Bool.xor x (Bool.xor x y) = y := by
    rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  simp only [interval,if_pos left,if_pos middle,if_pos whole,merge,LifeBandSeed.read,
    List.cons_append,List.nil_append,Bool.xor_self,ite_self,transitionParity_cons,cancel]

theorem LifeBandSeed.read_far_left (seed : LifeBandSeed) :
    ∃ cut : Int, ∀ j ≤ cut, seed.read 0 j = seed.background := by
  obtain ⟨bit,edges⟩ := seed
  induction edges with
  | nil => exact ⟨0,fun _ _ => by simp [LifeBandSeed.read,transitionParity]⟩
  | cons edge tail ih =>
    obtain ⟨cut,left⟩ := ih
    refine ⟨min cut (edge-1),fun j bound => ?_⟩
    have before : j < edge := by have := Int.le_trans bound (Int.min_le_right _ _); omega
    rw [read_cons,uniformBlockMerge_life,left j (Int.le_trans bound (Int.min_le_left _ _))]
    simp [readLifeTransition,halfLine,show ¬ 0 ≤ j-edge by omega]

private theorem lifeBlockStep_injective_left (a b : Int → Bool) (cut : Int)
    (left : ∀ j ≤ cut, a j = b j) (images : uniformBlockStep false a = uniformBlockStep false b) :
    a = b := by
  have extend (n : Nat) : ∀ j ≤ cut+(n : Int), a j = b j := by
    induction n with
    | zero => simpa using left
    | succ n ih =>
      intro j bound
      have prev : j-1 ≤ cut+(n : Int) := by omega
      have same := congrFun images j
      change Bool.xor (a (j-1)) (a j) = Bool.xor (b (j-1)) (b j) at same
      rw [ih (j-1) prev] at same
      exact Bool.xor_right_inj.mp same
  funext j
  exact extend (j-cut).toNat j (by omega)

private theorem lifeBlockEvolution_agree_left (a b : Int → Bool) (cut : Int)
    (left : ∀ j ≤ cut, a j = b j) (q : Nat) :
    ∀ j ≤ cut, iterate (uniformBlockStep false) q a j = iterate (uniformBlockStep false) q b j := by
  induction q with
  | zero => exact left
  | succ n ih =>
    intro j bound
    simp only [iterate,uniformBlockStep,Bool.false_eq_true,if_false,ih j bound,ih (j-1) (by omega)]

/-- On inputs with a known left-tail value, every evolution retains the
entire initial block row. This asserts uniqueness, independently of inversion cost. -/
theorem LifeBandSeed.read_injective (a b : LifeBandSeed) (q : Nat)
    (background : a.background = b.background) (read : a.read q = b.read q) :
    a.read 0 = b.read 0 := by
  obtain ⟨leftA,agreesA⟩ := a.read_far_left
  obtain ⟨leftB,agreesB⟩ := b.read_far_left
  let cut := min leftA leftB
  have agrees (j : Int) (bound : j ≤ cut) : a.read 0 j = b.read 0 j :=
    (agreesA j (Int.le_trans bound (Int.min_le_left _ _))).trans
      (background.trans (agreesB j (Int.le_trans bound (Int.min_le_right _ _))).symm)
  simp only [LifeBandSeed.read_exact _ q] at read
  induction q with
  | zero => exact read
  | succ n ih =>
    apply ih
    exact lifeBlockStep_injective_left _ _ cut (lifeBlockEvolution_agree_left _ _ cut agrees n) read

def LifeBandSeed.withoutBackground (seed : LifeBandSeed) : LifeBandSeed :=
  ⟨false,seed.edges⟩

theorem LifeBandSeed.read_initial (seed : LifeBandSeed) (j : Int) :
    seed.read 0 j = Bool.xor seed.background (seed.withoutBackground.read 0 j) := by
  simp [withoutBackground,LifeBandSeed.read]

private theorem LifeBandSeed.withoutBackground_succ (seed : LifeBandSeed) (q : Nat) :
    seed.withoutBackground.read (q+1) = seed.read (q+1) := by
  funext j
  simp [withoutBackground,LifeBandSeed.read]

/-- At positive block clocks, equality is exactly equality of the
initial rows after resetting their left-tail values to false. -/
theorem LifeBandSeed.read_succ_eq_iff (a b : LifeBandSeed) (q : Nat) :
    a.read (q+1) = b.read (q+1) ↔ a.withoutBackground.read 0 = b.withoutBackground.read 0 := by
  rw [← withoutBackground_succ a q,← withoutBackground_succ b q]
  refine ⟨fun eq => read_injective _ _ _ rfl eq,fun eq => ?_⟩
  rw [read_exact a.withoutBackground,read_exact b.withoutBackground,eq]

/-- A finite seed and a physical clock. Advancing shares the seed. -/
structure LifeBandProgram where
  seed : LifeBandSeed
  age : Nat

def LifeBandProgram.decode (program : LifeBandProgram) : Config :=
  uniformBlockPlane program.age (program.age%2 == 1) (program.seed.read (program.age/2))

def LifeBandProgram.advance (program : LifeBandProgram) (time : Nat) : LifeBandProgram :=
  ⟨program.seed,program.age+time⟩

theorem LifeBandProgram.decode_exact (program : LifeBandProgram) :
    program.decode = evolve life program.age (uniformBlockPlane 0 false (program.seed.read 0)) := by
  change _ = evolve (planarRule false) program.age _
  rw [uniformBlockPlane_evolve,decode,LifeBandSeed.read_exact]

theorem LifeBandProgram.advance_exact (program : LifeBandProgram) (time : Nat) :
    (program.advance time).decode = evolve life time program.decode := by
  rw [decode_exact,decode_exact program,advance,evolve_add]

theorem LifeBandProgram.decode_interval_exact (lo hi : Int) (age : Nat) :
    (LifeBandProgram.mk (LifeBandSeed.interval lo hi) age).decode =
      evolve life age (uniformBlockPlane 0 false (liveInterval lo hi)) := by
  rw [decode_exact,LifeBandSeed.interval_exact]

theorem LifeBandProgram.decode_merge (a b : LifeBandSeed) (age : Nat) :
    (LifeBandProgram.mk (a.merge b) age).decode =
      fun p => Bool.xor ((LifeBandProgram.mk a age).decode p) ((LifeBandProgram.mk b age).decode p) := by
  funext p
  simp only [decode,uniformBlockPlane,uniformPlane,uniformBlockBand,
    LifeBandSeed.read_merge,uniformBlockMerge_life]
  exact (show ∀ gate a b : Bool, (gate && Bool.xor a b) =
    Bool.xor (gate && a) (gate && b) by decide +kernel) _ _ _

/-- From physical age two onward, the only lost initial information is
the global complement bit. This compares configurations at the same age. -/
theorem LifeBandProgram.decode_eq_iff (a b : LifeBandSeed) (age : Nat) (positive : 2 ≤ age) :
    (LifeBandProgram.mk a age).decode = (LifeBandProgram.mk b age).decode ↔
      a.withoutBackground.read 0 = b.withoutBackground.read 0 := by
  have clock : age/2 = (age/2-1)+1 := by omega
  suffices same : (LifeBandProgram.mk a age).decode = (LifeBandProgram.mk b age).decode ↔
      a.read (age/2) = b.read (age/2) by
    rw [same,clock,LifeBandSeed.read_succ_eq_iff]
  constructor
  · intro h
    funext j
    have atAnchor := congrFun h (0,4*j-age)
    simpa only [decode,uniformBlockPlane_read_anchor] using atAnchor
  · intro h
    simp only [decode,h]

end CVLab.PeriodicColumns
