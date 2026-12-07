import CVLab.PeriodTwoStripe
import CVLab.Stack

namespace CVLab.PeriodicColumns

open CVLab.CausalColumnSeam (erodeColumn)

/-- A block bit is used at all three rows centered at its four-row anchor. -/
def stripeTriplets (lane : Fin 2) (blocks : Int → Bool) : Config :=
  stripePlane lane (fun y => uniformBlockBand true blocks (y+1))

theorem stripeTriplets_read_anchor (lane : Fin 2) (blocks : Int → Bool) (j : Int) :
    stripeTriplets lane blocks (lane.val,4*j) = blocks j := by
  rw [stripeTriplets,stripePlane_read]
  change (decide ((4*j+1)%4 < 3) && blocks ((4*j+1)/4)) = _
  rw [show (4*j+1)%4 = 1 by omega,show (4*j+1)/4 = j by omega]
  rfl

private theorem erode_triplets (blocks : Int → Bool) :
    erodeColumn (fun y => uniformBlockBand true blocks (y+1)) = uniformBlockBand false blocks := by
  funext y
  unfold erodeColumn
  dsimp only
  rw [show y-1+1 = y by omega,show y+1+1 = y+2 by omega]
  change ((decide (y%4 < 3) && blocks (y/4)) &&
    (decide ((y+1)%4 < 3) && blocks ((y+1)/4)) &&
    (decide ((y+2)%4 < 3) && blocks ((y+2)/4))) =
    (decide (y%4 = 0) && blocks (y/4))
  rcases (show y%4 = 0 ∨ y%4 = 1 ∨ y%4 = 2 ∨ y%4 = 3 by omega) with r | r | r | r
  · rw [r,show (y+1)%4 = 1 by omega,show (y+2)%4 = 2 by omega,
      show (y+1)/4 = y/4 by omega,show (y+2)/4 = y/4 by omega]
    simp
  · rw [r,show (y+2)%4 = 3 by omega]
    simp
  · rw [r,show (y+1)%4 = 3 by omega]
    simp
  · rw [r]
    simp

theorem life_triplets_first (lane : Fin 2) (blocks : Int → Bool) :
    step life (stripeTriplets lane blocks) = stripePlane lane (uniformBlockBand false blocks) := by
  change step (planarRule false) (stripePlane lane _) = _
  rw [step_stripe,erode_triplets]
  rfl

private theorem erode_anchors (blocks : Int → Bool) :
    erodeColumn (uniformBlockBand false blocks) = fun _ => false := by
  funext y
  change ((decide ((y-1)%4 = 0) && blocks ((y-1)/4)) &&
    (decide (y%4 = 0) && blocks (y/4)) &&
    (decide ((y+1)%4 = 0) && blocks ((y+1)/4))) = false
  by_cases center : y%4 = 0
  · rw [show (y+1)%4 = 1 by omega]
    simp
  · simp [center]

/-- Life loses all these triplets after two generations, for any block input. -/
theorem life_triplets_late (lane : Fin 2) (blocks : Int → Bool) (t : Nat) :
    evolve life (t+2) (stripeTriplets lane blocks) = emptyConfig := by
  have two : evolve life 2 (stripeTriplets lane blocks) = emptyConfig := by
    change step (planarRule false) (step life (stripeTriplets lane blocks)) = _
    rw [life_triplets_first,step_stripe,erode_anchors]
    funext p
    simp [stripePlane,place,emptyConfig]
  rw [show t+2 = 2+t by omega,evolve_add,two]
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve,ih,step_empty life (by decide)]

/-- HighLife decodes the same triplets as a four-row block input in one step. -/
theorem highLife_triplets (lane : Fin 2) (blocks : Int → Bool) (t : Nat) :
    evolve highLife (t+1) (stripeTriplets lane blocks) =
      uniformBlockPlane t (t%2 == 1) (iterate (uniformBlockStep true) (t/2) blocks) := by
  rw [stripeTriplets,evolve_highLife_stripe,erode_triplets]
  simpa only [uniformBlockPlane,Int.ofNat_zero,Int.add_zero] using uniformBlockPlane_evolve true blocks t

/-- Simultaneously occupying both parities changes the local counts.
The two individually valid reads disagree with the read from their union. -/
theorem opposite_stripe_union_witness (high : Bool) :
    let left := stripeTriplets 0 (liveInterval 0 0)
    let right := stripeTriplets 1 (liveInterval 0 0)
    step (planarRule high) (fun p => left p || right p) (0,0) = false ∧
      (step (planarRule high) left (0,0) || step (planarRule high) right (0,0)) = true := by
  cases high <;> decide +kernel

/-- A finite interval of triplet blocks has two endpoints and a column
parity. The proof allows an endpoint-only reader after the first step. -/
structure StripeTripletInterval where
  lane : Fin 2
  lo : Int
  hi : Int
  ordered : lo ≤ hi

def StripeTripletInterval.seed (input : StripeTripletInterval) : Config :=
  stripeTriplets input.lane (liveInterval input.lo input.hi)

/-- Adjacent block intervals on the same parity can share a single
pair of endpoints. The typing conditions are erased after admission. -/
def StripeTripletInterval.join (left right : StripeTripletInterval)
    (_sameLane : left.lane = right.lane) (adjacent : left.hi+1 = right.lo) : StripeTripletInterval :=
  ⟨left.lane,left.lo,right.hi,by
    have := left.ordered
    have := right.ordered
    omega⟩

theorem StripeTripletInterval.join_seed (left right : StripeTripletInterval)
    (sameLane : left.lane = right.lane) (adjacent : left.hi+1 = right.lo) :
    (left.join right sameLane adjacent).seed = fun p => left.seed p || right.seed p := by
  funext p
  let j := (p.2+1)/4
  have union : liveInterval left.lo right.hi j =
      (liveInterval left.lo left.hi j || liveInterval right.lo right.hi j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [liveInterval,Bool.or_eq_true,decide_eq_true_eq]
    have := left.ordered
    have := right.ordered
    omega
  simp only [seed,stripeTriplets,stripePlane,place,uniformBlockBand,join,← sameLane]
  rw [show (p.2+1)/4 = j from rfl,union,Bool.and_or_distrib_left,Bool.and_or_distrib_left]

theorem StripeTripletInterval.join_assoc (a b c : StripeTripletInterval)
    (abLane : a.lane = b.lane) (bcLane : b.lane = c.lane)
    (ab : a.hi+1 = b.lo) (bc : b.hi+1 = c.lo) :
    (a.join b abLane ab).join c (abLane.trans bcLane) bc =
      a.join (b.join c bcLane bc) abLane ab := rfl

structure StripeTripletProgram where
  input : StripeTripletInterval
  high : Bool
  age : Nat

def StripeTripletProgram.decode (program : StripeTripletProgram) : Config :=
  let input := program.input
  match program.age with
  | 0 => input.seed
  | t+1 =>
    if program.high then readHighBlockInterval input.lo input.hi t
    else if t = 0 then stripePlane input.lane (uniformBlockBand false (liveInterval input.lo input.hi))
    else emptyConfig

def StripeTripletProgram.advance (program : StripeTripletProgram) (t : Nat) : StripeTripletProgram :=
  {program with age := program.age+t}

theorem StripeTripletProgram.decode_exact (program : StripeTripletProgram) :
    program.decode = evolve (planarRule program.high) program.age program.input.seed := by
  obtain ⟨input,high,age⟩ := program
  cases age with
  | zero => rfl
  | succ t =>
    cases high
    · cases t with
      | zero => exact (life_triplets_first input.lane (liveInterval input.lo input.hi)).symm
      | succ n => exact (life_triplets_late input.lane (liveInterval input.lo input.hi) n).symm
    · change readHighBlockInterval input.lo input.hi t = evolve highLife (t+1) input.seed
      rw [StripeTripletInterval.seed,highLife_triplets,highBlockInterval_exact _ _ input.ordered]
      rfl

theorem StripeTripletProgram.advance_exact (program : StripeTripletProgram) (t : Nat) :
    (program.advance t).decode = evolve (planarRule program.high) t program.decode := by
  rw [decode_exact,decode_exact program]
  exact evolve_add _ _ _ _

theorem StripeTripletProgram.decode_join (left right : StripeTripletInterval) (high : Bool)
    (t : Nat) (sameLane : left.lane = right.lane) (adjacent : left.hi+1 = right.lo) :
    (StripeTripletProgram.mk (left.join right sameLane adjacent) high t).decode =
      evolve (planarRule high) t (fun p => left.seed p || right.seed p) := by
  rw [StripeTripletProgram.decode_exact]
  exact congrArg (evolve (planarRule high) t) (left.join_seed right sameLane adjacent)

/-- Reuse the same admitted endpoints and age for every cell of a finite query. -/
def StripeTripletProgram.window (program : StripeTripletProgram) (origin : Point)
    (width height : Nat) : Vector (Vector Bool width) height :=
  Vector.ofFn fun y => Vector.ofFn fun x => program.decode (origin.1+x.val,origin.2+y.val)

theorem StripeTripletProgram.window_exact (program : StripeTripletProgram) (origin : Point)
    (width height : Nat) (x : Fin width) (y : Fin height) :
    ((program.window origin width height)[y])[x] =
      evolve (planarRule program.high) program.age program.input.seed (origin.1+x.val,origin.2+y.val) := by
  change ((program.window origin width height)[y.val])[x.val] = _
  simp only [window,Vector.getElem_ofFn,decode_exact]

end CVLab.PeriodicColumns
