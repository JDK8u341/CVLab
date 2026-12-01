import CVLab.HighLifeCrossCoefficient

namespace CVLab.UniformRows

abbrev FrontDifference := Bool × Bool

def addFront (a b : FrontDifference) : FrontDifference :=
  (Bool.xor a.1 b.1,Bool.xor a.2 b.2)

private def transport (inner outer : Bool) (d : FrontDifference) : FrontDifference :=
  (d.1 && !inner,Bool.xor d.1 (d.2 && !outer))

/-- The two positions on and immediately behind the leading edge of a
    perturbation. A single unperturbed trajectory supplies both blockers. -/
def rightFront (row : Signal) (edge : Int) (d : FrontDifference) : Nat → FrontDifference
  | 0 => d
  | age+1 => transport (replay true age row (edge-((age+2 : Nat) : Int)))
      (replay true age row (edge-((age+1 : Nat) : Int))) (rightFront row edge d age)

private theorem high_law_difference (a b c b' c' : Bool) :
    Bool.xor (law true a b c) (law true a b' c') =
      Bool.xor (Bool.xor b b') ((Bool.xor c c') && !a) := by
  cases a <;> cases b <;> cases c <;> cases b' <;> cases c' <;> decide +kernel

theorem rightFront_exact (a b : Signal) (edge : Int) (same : ∀ y < edge, a y = b y) (time : Nat) :
    rightFront a edge (Bool.xor (a edge) (b edge),Bool.xor (a (edge+1)) (b (edge+1))) time =
      (Bool.xor (replay true time a (edge-(time : Int))) (replay true time b (edge-(time : Int))),
        Bool.xor (replay true time a (edge-(time : Int)+1)) (replay true time b (edge-(time : Int)+1))) := by
  induction time with
  | zero => simp [replay,rightFront]
  | succ age ih =>
    have agrees (y : Int) (before : y+(age : Int) < edge) :
        replay true age a y = replay true age b y := by
      apply replay_local true age a b y
      intro z _ upper
      exact same z (by omega)
    let x := edge-(age : Int)
    have stepEdge : edge-((age+1 : Nat) : Int) = x-1 := by dsimp [x]; omega
    have firstBlocker : edge-((age+2 : Nat) : Int) = x-1-1 := by dsimp [x]; omega
    have atCenter := agrees (x-1) (by dsimp [x]; omega)
    have atLeft := agrees (x-1-1) (by dsimp [x]; omega)
    rw [rightFront,ih,firstBlocker,stepEdge]
    simp only [replay,tick,transport,show x-1+1 = x by omega,← atCenter,← atLeft]
    change (Bool.xor (replay true age a x) (replay true age b x) && !replay true age a (x-1-1),_) = _
    rw [high_law_difference,high_law_difference]
    simp only [Bool.xor_self,Bool.false_xor]
    rfl

private theorem transport_add (inner outer : Bool) (a b : FrontDifference) :
    transport inner outer (addFront a b) =
      addFront (transport inner outer a) (transport inner outer b) := by
  rcases a with ⟨a₀,a₁⟩
  rcases b with ⟨b₀,b₁⟩
  cases inner <;> cases outer <;> cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> decide +kernel

theorem rightFront_linear (row : Signal) (edge : Int) (a b : FrontDifference) (time : Nat) :
    rightFront row edge (addFront a b) time =
      addFront (rightFront row edge a time) (rightFront row edge b time) := by
  induction time with
  | zero => rfl
  | succ t ih => simp only [rightFront,ih,transport_add]

theorem rightFront_zero (row : Signal) (edge : Int) (time : Nat) :
    rightFront row edge (false,false) time = (false,false) := by
  induction time with
  | zero => rfl
  | succ t ih => simp [rightFront,ih,transport]

private theorem replay_concat (first second : Nat) (row : Signal) :
    replay true (first+second) row = replay true second (replay true first row) := by
  induction second with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ]
    change tick true (replay true (first+t) row) = tick true (replay true t (replay true first row))
    rw [ih]

/-- A staged computation restarts with just the two derivative bits and
    the continued reference trajectory at the cut. -/
theorem rightFront_concat (row : Signal) (edge : Int) (d : FrontDifference) (first second : Nat) :
    rightFront row edge d (first+second) =
      rightFront (replay true first row) (edge-(first : Int)) (rightFront row edge d first) second := by
  induction second with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ]
    change transport (replay true (first+t) row (edge-((first+t+2 : Nat) : Int)))
        (replay true (first+t) row (edge-((first+t+1 : Nat) : Int))) (rightFront row edge d (first+t)) =
      transport (replay true t (replay true first row) (edge-(first : Int)-((t+2 : Nat) : Int)))
        (replay true t (replay true first row) (edge-(first : Int)-((t+1 : Nat) : Int)))
        (rightFront (replay true first row) (edge-(first : Int)) (rightFront row edge d first) t)
    have firstBlocker : edge-((first+t+2 : Nat) : Int) = edge-(first : Int)-((t+2 : Nat) : Int) := by omega
    have secondBlocker : edge-((first+t+1 : Nat) : Int) = edge-(first : Int)-((t+1 : Nat) : Int) := by omega
    rw [firstBlocker,secondBlocker,replay_concat,ih]

/-- The remaining branch in the mixed top coefficient can be evaluated by
    the trailing bit on a single reference replay. -/
theorem high_cross_front (core : Signal) (time : Nat) :
    let left := -(time : Int)
    let right := ((time+1 : Nat) : Int)
    let output := fun a b => replay true (time+1) (put (put core left a) right b) 0
    Bool.xor (Bool.xor (output false false) (output false true))
      (Bool.xor (output true false) (output true true)) =
        (rightClear core right time &&
          (rightFront (reflect (put core left false)) time (true,false) time).2) := by
  dsimp only
  rw [high_cross_difference]
  let f := put core (-(time : Int)) false
  let t := put core (-(time : Int)) true
  have together : ∀ y < (time : Int), reflect f y = reflect t y := by
    intro y below
    simp only [reflect,f,t,put,if_neg (show -y ≠ -(time : Int) by omega)]
  have lag := congrArg Prod.snd (rightFront_exact (reflect f) (reflect t) (time : Int) together time)
  have normalize (row : Signal) :
      replay true time (reflect row) ((time : Int)-(time : Int)+1) = replay true time row (-1) := by
    rw [replay_reflect]
    simp [reflect]
  simp only [Prod.snd,normalize] at lag
  have front : Bool.xor (reflect f time) (reflect t time) = true := by simp [reflect,f,t,put]
  have back : Bool.xor (reflect f ((time : Int)+1)) (reflect t ((time : Int)+1)) = false := by
    simp [reflect,f,t,put,show -((time : Int)+1) ≠ -(time : Int) by omega]
  rw [front,back] at lag
  rw [lag]

private theorem core_sample (radius word age i : Nat) (fits : word < 2^(2*radius+1)) :
    (replayBits age word).testBit i =
      replay true age (coreRow radius word) (-(radius : Int)+(i : Int)+(age : Int)) := by
  have reads := replayBits_sound age word (-(radius : Int)) i
  change _ = replay true age (fun y => word.testBit (y-(-(radius : Int))).toNat)
    (-(radius : Int)+(i : Int)+(age : Int)) at reads
  rw [reads]
  apply replay_local
  intro y lo hi
  have before : -(radius : Int) ≤ y := by omega
  by_cases last : y ≤ (radius : Int)
  · simp [coreRow,before,last,Int.sub_neg]
  · have bound : 2*radius+1 ≤ (y-(-(radius : Int))).toNat := by omega
    have below := Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide : 0 < 2) bound)
    simpa [coreRow,last] using Nat.testBit_lt_two_pow below

/-- Carry one packed row and the three Boolean quantities needed
    for the mixed coefficient along the two characteristics. -/
def crossScan (radius word : Nat) : Nat → Nat × Bool × FrontDifference
  | 0 => (word,true,(true,false))
  | age+1 =>
    let (row,clear,front) := crossScan radius word age
    ((row >>> 1) ^^^ (row ||| (row >>> 2)),
      clear && !row.testBit (2*(radius-age)),
      transport (row.testBit 1) (row.testBit 0) front)

private theorem put_blank_core (radius word : Nat) :
    put (coreRow radius word) (-((radius+1 : Nat) : Int)) false = coreRow radius word := by
  funext y
  unfold put
  by_cases edge : y = -((radius+1 : Nat) : Int)
  · have before : ¬ -(radius : Int) ≤ y := by omega
    rw [if_pos edge,coreRow,if_neg (fun both => before both.1)]
  · rw [if_neg edge]

private theorem crossScan_exact (radius word age : Nat) (fits : word < 2^(2*radius+1))
    (within : age ≤ radius+1) :
    crossScan radius word age =
      (replayBits age word,rightClear (coreRow radius word) ((radius+2 : Nat) : Int) age,
        rightFront (reflect (coreRow radius word)) ((radius+1 : Nat) : Int) (true,false) age) := by
  induction age with
  | zero => rfl
  | succ t ih =>
    rw [crossScan,ih (by omega)]
    simp only [rightClear,rightFront,replayBits,replay_reflect,reflect]
    have leading : -(((radius+1 : Nat) : Int)-((t+2 : Nat) : Int)) =
        -(radius : Int)+(1 : Nat)+(t : Int) := by omega
    have trailing : -(((radius+1 : Nat) : Int)-((t+1 : Nat) : Int)) =
        -(radius : Int)+(0 : Nat)+(t : Int) := by omega
    have opposite : ((radius+2 : Nat) : Int)-((t+2 : Nat) : Int) =
        -(radius : Int)+((2*(radius-t) : Nat) : Int)+(t : Int) := by omega
    rw [leading,trailing,opposite,← core_sample radius word t 1 fits,
      ← core_sample radius word t 0 fits,← core_sample radius word t (2*(radius-t)) fits]

def crossScanValue (radius word : Nat) : Bool :=
  let (_,clear,front) := crossScan radius word (radius+1)
  clear && front.2

theorem crossDifference_scan (radius word : Nat) (fits : word < 2^(2*radius+1)) :
    crossDifference radius word = crossScanValue radius word := by
  rw [crossScanValue,crossScan_exact radius word (radius+1) fits (by omega)]
  unfold crossDifference
  rw [high_cross_front,put_blank_core]

end CVLab.UniformRows
