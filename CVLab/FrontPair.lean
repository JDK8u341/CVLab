import CVLab.FrontContinuation
import CVLab.PeriodicColumnPiece

namespace CVLab.FrontPair

open PeriodicColumns

/-- A prepared readout for the second moving row of one isolated run. -/
inductive TrailShape where
  | empty
  | interval (lo hi : Int)
  | endpoints (lo hi : Int)
  | terminal (lo : Int) (bits : Vector Bool 8)

def TrailShape.read : TrailShape → Int → Bool
  | .empty, _ => false
  | .interval lo hi, x => liveInterval lo hi x
  | .endpoints lo hi, x => endpointPair lo hi x
  | .terminal lo bits, x =>
    if h : 0 ≤ x-lo ∧ x-lo < 8 then bits[(x-lo).toNat]'(by omega) else false

private def wideShape (a b : Int) (remain : Nat) : TrailShape :=
  match remain with
  | 0 => .interval a b
  | 1 => .endpoints a b
  | 2 => .interval (a+1) (b-1)
  | _ => .endpoints (a+1) (b-1)

private theorem wideShape_exact (a b : Int) (remain : Nat) (wide : a+8 ≤ b) (short : remain < 4) :
    ∀ x, (wideShape a b remain).read x = (iterate movingTick remain (pairedInterval a b)).2 x := by
  have phases : remain = 0 ∨ remain = 1 ∨ remain = 2 ∨ remain = 3 := by omega
  rcases phases with rfl | rfl | rfl | rfl
  · intro x
    rfl
  · simp only [wideShape,TrailShape.read,pairedInterval,iterate,movingTick,trail_from_pair _ _ wide,implies_true]
  · simp only [wideShape,TrailShape.read,pairedInterval,iterate,movingTick,erode_interval,
      trail_from_pair _ _ wide,trail_after_pair _ _ wide,implies_true]
  · simp only [wideShape,TrailShape.read,pairedInterval,iterate,movingTick,erode_interval,
      trail_from_pair _ _ wide,trail_after_pair _ _ wide,
      show a+1+1 = a+2 by omega,show b-1-1 = b-2 by omega,trail_after_thick _ _ wide,implies_true]

private def column (band : MovingRows) (x : Int) : Bool × Bool := (band.1 x,band.2 x)

private def tickColumn (left middle right : Bool × Bool) : Bool × Bool :=
  (left.1 && middle.1 && right.1,
    life middle.1 (bit left.1 + bit right.1 + bit left.2 + bit middle.2 + bit right.2))

private theorem tickColumn_exact (band : MovingRows) (x : Int) :
    column (movingTick band) x = tickColumn (column band (x-1)) (column band x) (column band (x+1)) := rfl

private def terminalShape (a b : Int) (remain : Nat) : TrailShape :=
  let start := cropColumnPiece column (pairedInterval a b) a 8
  let piece := iterate (stepColumnPiece tickColumn (false,false)) remain start
  .terminal a (piece.map Prod.snd)

private theorem terminalShape_exact (a b : Int) (remain : Nat) (short : b < a+8) (x : Int) :
    (terminalShape a b remain).read x = (iterate movingTick remain (pairedInterval a b)).2 x := by
  have support : SupportedOn (pairedInterval a b) a b := by
    intro z beyond
    have absent : ¬ (a ≤ z ∧ z ≤ b) := by omega
    simp [pairedInterval,liveInterval,absent]
  have blank (n : Nat) (z : Int) (outside : z < a ∨ b < z) :
      column (iterate movingTick n (pairedInterval a b)) z = (false,false) := by
    obtain ⟨front,trail⟩ := replay_supported _ _ _ support n z outside
    exact Prod.ext front trail
  have piece := iterateColumnPiece_exact movingTick column tickColumn (false,false) tickColumn_exact
    (pairedInterval a b) a 8 (fun n => blank n _ (.inl (by omega))) (fun n => blank n _ (.inr (by omega))) remain
  simp only [terminalShape,piece,TrailShape.read]
  split
  · rename_i inside
    simp only [Vector.getElem_map,cropColumnPiece,Vector.getElem_ofFn,column]
    rw [Int.toNat_of_nonneg inside.1,show a+(x-a) = x by omega]
  · rename_i outside
    exact ((replay_supported _ _ _ support remain) x (by omega)).2.symm

/-- Prepare the four-phase interval, endpoints or bounded terminal mask once. -/
def prepareTrail (lo hi : Int) (t : Nat) : TrailShape :=
  let step := trailCheckpoint lo hi t
  if t = 0 ∨ 8 ≤ step.remain then .empty
  else if step.lo+8 ≤ step.hi then wideShape step.lo step.hi step.remain
  else terminalShape step.lo step.hi step.remain

theorem prepareTrail_exact (lo hi : Int) (t : Nat) (x : Int) :
    (prepareTrail lo hi t).read x = readRun lo hi t x := by
  by_cases zero : t = 0
  · simp [prepareTrail,readRun,zero,TrailShape.read]
  · simp only [prepareTrail,readRun,TrailCheckpoint.trail,zero,false_or,if_false]
    split
    · rfl
    · split
      · rename_i wide
        exact wideShape_exact _ _ _ wide (trailCheckpoint_wide lo hi t wide) x
      · exact terminalShape_exact _ _ _ (by omega) x

/-- A certified component of the initial line, with its two separating dead cells. -/
structure Run (row : Int → Bool) where
  lo : Int
  hi : Int
  live : ∀ x, lo ≤ x → x ≤ hi → row x = true
  before : row (lo-1) = false
  after : row (hi+1) = false

/-- Two data descriptions share the same interval and clock. At a finite run,
a query is admitted exactly at columns belonging to that run at age zero. -/
inductive Prepared where
  | uniform (trail : Bool)
  | run (lo hi frontLo frontHi : Int) (trail : TrailShape)

def Prepared.query : Prepared → Int → Option (Bool × Bool)
  | .uniform trail, _ => some (true,trail)
  | .run lo hi frontLo frontHi trail, x =>
    if lo ≤ x ∧ x ≤ hi then some (liveInterval frontLo frontHi x,trail.read x) else none

def Run.prepare (run : Run row) (t : Nat) : Prepared :=
  .run run.lo run.hi (run.lo+t) (run.hi-t) (prepareTrail run.lo run.hi t)

private theorem uniform_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (all : ∀ x, row x = true) (origin : Int) (t : Nat) (x : Int) :
    (true,t % 2 == 1) =
      (evolve rule t (rowSeed origin row) (x,origin-t),evolve rule t (rowSeed origin row) (x,origin-t+1)) := by
  rw [← moving_front_seed rule supported,← moving_trail_seed rule supported,show row = (fun _ => true) from funext all,
    moving_full]

theorem Run.query_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (run : Run row)
    (origin : Int) (t : Nat) (x : Int) :
    (run.prepare t).query x =
      if run.lo ≤ x ∧ x ≤ run.hi then
        some (evolve rule t (rowSeed origin row) (x,origin-t),evolve rule t (rowSeed origin row) (x,origin-t+1))
      else none := by
  simp only [Run.prepare,Prepared.query]
  split
  · rename_i inside
    congr 1
    apply Prod.ext
    · apply Bool.eq_iff_iff.mpr
      rw [rowSeed_front rule supported,liveInterval,decide_eq_true_eq]
      constructor
      · exact fun ⟨lo,hi⟩ z a b => run.live z (by omega) (by omega)
      · intro all
        constructor
        · apply Int.not_lt.mp
          intro left
          have present := all (run.lo-1) (by omega) (by omega)
          simp only [run.before,Bool.false_eq_true] at present
        · apply Int.not_lt.mp
          intro right
          have present := all (run.hi+1) (by omega) (by omega)
          simp only [run.after,Bool.false_eq_true] at present
    · rw [prepareTrail_exact,readRun_exact,← moving_trail_seed rule supported]
      exact (moving_isolate row run.lo run.hi run.live run.before run.after t x inside.1 inside.2).2.symm
  · rfl

private def fromDistances (row : SparseRow p) (anchor left right : Int)
    (leftNear : DeadDistance row.alive (leftDistance anchor) left)
    (rightNear : DeadDistance row.alive (rightDistance anchor) right) :
    Run (fun z => row.alive (residue p z)) := by
  have cert := deadDistance_bounds row.alive anchor left right leftNear rightNear
  exact ⟨anchor-left+1,anchor+right-1,cert.2.2,
    by simpa only [show anchor-left+1-1 = anchor-left by omega] using cert.1,
    by simpa only [show anchor+right-1+1 = anchor+right by omega] using cert.2.1⟩

/-- A sparse nearest-hole lookup prepares a component for both lines.
A dead anchor gives an empty query domain. -/
def sparse (row : SparseRow p) (anchor : Int) (t : Nat) : Prepared :=
  match row.separation anchor with
  | .uniform _ => .uniform (t % 2 == 1)
  | .nearest left right leftNear rightNear => (fromDistances row anchor left right leftNear rightNear).prepare t

theorem sparse_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : SparseRow p) (anchor : Int) (origin : Int) (t : Nat) (x : Int) {bits : Bool × Bool}
    (found : (sparse row anchor t).query x = some bits) :
    bits = (evolve rule t (rowSeed origin (fun z => row.alive (residue p z))) (x,origin-t),
      evolve rule t (rowSeed origin (fun z => row.alive (residue p z))) (x,origin-t+1)) := by
  unfold sparse at found
  cases cut : row.separation anchor with
  | uniform all =>
    rw [cut] at found
    exact (Option.some.inj found).symm.trans (uniform_exact rule supported _ (fun z => all (residue p z)) origin t x)
  | nearest left right leftNear rightNear =>
    rw [cut,Run.query_exact rule supported _ origin] at found
    split at found
    · exact (Option.some.inj found).symm
    · contradiction

private def shiftRows (delta : Int) (band : MovingRows) : MovingRows :=
  (fun x => band.1 (x+delta),fun x => band.2 (x+delta))

private theorem shift_tick (delta : Int) (band : MovingRows) :
    shiftRows delta (movingTick band) = movingTick (shiftRows delta band) := by
  apply Prod.ext <;> funext x <;>
    simp only [shiftRows,movingTick,rowErode,trailStep,
      show x+delta-1 = x-1+delta by omega,show x+delta+1 = x+1+delta by omega]

private theorem shift_iterate (delta : Int) (time : Nat) (band : MovingRows) :
    shiftRows delta (iterate movingTick time band) = iterate movingTick time (shiftRows delta band) := by
  induction time with
  | zero => rfl
  | succ time ih => rw [iterate,shift_tick,ih,iterate]

private theorem normalize (lo hi : Int) (time : Nat) (x : Int) :
    (iterate movingTick time (pairedInterval lo hi)).2 x =
      (iterate movingTick time (pairedInterval 0 (hi-lo))).2 (x-lo) := by
  have normalized : shiftRows lo (pairedInterval lo hi) = pairedInterval 0 (hi-lo) := by
    apply Prod.ext <;> funext z <;>
      simp only [shiftRows,pairedInterval,liveInterval,decide_eq_decide] <;> omega
  have moved := congrArg (fun (band : MovingRows) => band.2 (x-lo)) (shift_iterate lo time (pairedInterval lo hi))
  rw [normalized] at moved
  simpa only [shiftRows,show x-lo+lo = x by omega] using moved

private theorem widthCheck (k : Nat) (hi : Int) (low : -3 ≤ hi) (high : hi ≤ -2) :
    trailCheckpoint (-2*((4*k+4 : Nat) : Int)) hi (4*k+4) =
      ⟨-((4*k+4 : Nat) : Int)-3,hi-((4*k+4 : Nat) : Int)+3,3,k⟩ := by
  dsimp only [trailCheckpoint]
  have cycles : min ((4*k+4-1)/4) ((hi-1-(-2*((4*k+4 : Nat) : Int)+1)).toNat/8) = k := by omega
  rw [cycles]
  congr 1 <;> omega

private theorem widthRead (k : Nat) (hi : Int) (low : -3 ≤ hi) (high : hi ≤ -2) :
    readRun (-2*((4*k+4 : Nat) : Int)) hi (4*k+4) (-((4*k+4 : Nat) : Int)) = (hi == -2) := by
  simp only [readRun,show 4*k+4 ≠ 0 by omega,if_false,widthCheck k hi low high]
  change (iterate movingTick 3
    (pairedInterval (-((4*k+4 : Nat) : Int)-3) (hi-((4*k+4 : Nat) : Int)+3))).2
      (-((4*k+4 : Nat) : Int)) = _
  rw [normalize,show hi-((4*k+4 : Nat) : Int)+3-(-((4*k+4 : Nat) : Int)-3) = hi+6 by omega,
    show -((4*k+4 : Nat) : Int)-(-((4*k+4 : Nat) : Int)-3) = 3 by omega]
  rcases (show hi = -3 ∨ hi = -2 by omega) with rfl | rfl <;> decide +kernel

private theorem zeroPast (lo hi : Int) (stops : hi < -1) (cap : Nat) :
    FrontContinuation.Fits (liveInterval lo hi) 0 (0 : FrontContinuation.State cap) := by
  have dead : liveInterval lo hi (0-(0 : Nat)-1) = false := by
    simp [liveInterval,show ¬ (lo ≤ -1 ∧ -1 ≤ hi) by omega]
  have exactPast := FrontContinuation.fits_at_dead (cap := cap) (liveInterval lo hi) 0 0 dead
    (fun z lo hi => by omega)
  simpa only [FrontContinuation.jumpLive,Fin.val_zero,Nat.add_zero,Nat.min_zero] using exactPast

/-- At each positive age divisible by four, the same outer-front state and
the same entire unread suffix can have different second-front responses. -/
theorem suffix_obstruction (rule : Rule) (supported : rule = life ∨ rule = highLife) (k : Nat) :
    let t := 4*k+4
    let a := liveInterval (-2*(t : Int)) (-3)
    let b := liveInterval (-2*(t : Int)) (-2)
    FrontContinuation.Fits a 0 (0 : FrontContinuation.State (2*t)) ∧
    FrontContinuation.Fits b 0 (0 : FrontContinuation.State (2*t)) ∧
    (∀ x, 0 ≤ x → a x = b x) ∧
    evolve rule t (rowSeed 0 a) (-(t : Int),-(t : Int)+1) = false ∧
    evolve rule t (rowSeed 0 b) (-(t : Int),-(t : Int)+1) = true := by
  dsimp only
  refine ⟨zeroPast _ _ (by omega) _,zeroPast _ _ (by omega) _,?_ ,?_⟩
  · intro x future
    simp [liveInterval,show ¬ x ≤ -3 by omega,show ¬ x ≤ -2 by omega]
  · simp only [← Int.zero_sub (↑(4*k+4) : Int)]
    rw [← moving_trail_seed rule supported,← moving_trail_seed rule supported,← readRun_exact,← readRun_exact]
    simp only [Int.zero_sub]
    rw [widthRead k (-3) (by omega) (by omega),widthRead k (-2) (by omega) (by omega)]
    decide

/-- Attach the same future to two independent histories at column zero. -/
def join (past future : Int → Bool) (x : Int) : Bool :=
  if x < 0 then past x else future x

/-- The past is encoded independently of the supplied continuation. -/
def Correct (rule : Rule) (t : Nat) (encode : (Int → Bool) → Code)
    (decode : Code → (Int → Bool) → Nat → Bool × Bool) : Prop :=
  ∀ past future offset,
    decode (encode past) future offset =
      (evolve rule t (rowSeed 0 (join past future)) ((offset : Int)-t,-(t : Int)),
        evolve rule t (rowSeed 0 (join past future)) ((offset : Int)-t,-(t : Int)+1))

theorem equal_suffix_of_live_future (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {t : Nat} {a b : Int → Bool} {s r : FrontContinuation.State (2*t)}
    (firstFits : FrontContinuation.Fits a 0 s) (secondFits : FrontContinuation.Fits b 0 r)
    (same : ∀ n : Nat,
      evolve rule t (rowSeed 0 (join a (fun _ => true))) ((n : Int)-t,-(t : Int)) =
        evolve rule t (rowSeed 0 (join b (fun _ => true))) ((n : Int)-t,-(t : Int))) : s = r := by
  let future : Int → Bool := fun _ => true
  have past (row : Int → Bool) (state : FrontContinuation.State (2*t)) (fits : FrontContinuation.Fits row 0 state) :
      FrontContinuation.Fits (join row future) 0 state := by
    intro width bounded
    have samePast (z : Int) (hi : z < 0) : join row future z = row z := if_pos hi
    exact ⟨fun enough z lo hi => (samePast z hi).trans ((fits width bounded).mp enough z lo hi),
      fun all => (fits width bounded).mpr (fun z lo hi => (samePast z hi).symm.trans (all z lo hi))⟩
  have query (row : Int → Bool) (state : FrontContinuation.State (2*t))
      (fits : FrontContinuation.Fits row 0 state) (offset : Nat) :
      evolve rule t (rowSeed 0 (join row future)) ((offset : Int)-t,-(t : Int)) =
        FrontContinuation.liveRead state offset := by
    have physical := FrontContinuation.liveRead_physical rule supported 0 t (past row state fits) offset
      (fun z lo _ => if_neg (by omega))
    simpa only [Int.zero_add,Int.zero_sub] using physical.symm
  have reads (offset : Nat) : FrontContinuation.liveRead s offset = FrontContinuation.liveRead r offset :=
    (query a s firstFits offset).symm.trans ((same offset).trans (query b r secondFits offset))
  have compare (left right : FrontContinuation.State (2*t))
      (agree : ∀ offset, FrontContinuation.liveRead left offset = FrontContinuation.liveRead right offset) :
      right.val ≤ left.val := by
    have bound := right.isLt
    have hit := agree (2*t-right.val)
    have bright : FrontContinuation.liveRead right (2*t-right.val) = true := by
      simp only [FrontContinuation.liveRead,decide_eq_true_eq]
      omega
    rw [bright,FrontContinuation.liveRead,decide_eq_true_eq] at hit
    omega
  exact Fin.ext (Nat.le_antisymm (compare r s (fun offset => (reads offset).symm)) (compare s r reads))

theorem equal_past_states (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {t : Nat} {encode : (Int → Bool) → Code} {decode : Code → (Int → Bool) → Nat → Bool × Bool}
    (correct : Correct rule t encode decode) {a b : Int → Bool} {s r : FrontContinuation.State (2*t)}
    (firstFits : FrontContinuation.Fits a 0 s) (secondFits : FrontContinuation.Fits b 0 r)
    (same : encode a = encode b) : s = r := by
  apply equal_suffix_of_live_future rule supported firstFits secondFits
  intro n
  have eq := congrArg (fun c => (decode c (fun _ => true) n).1) same
  exact (congrArg Prod.fst (correct a (fun _ => true) n)).symm.trans
    (eq.trans (congrArg Prod.fst (correct b (fun _ => true) n)))

theorem basicPast (s : FrontContinuation.State cap) :
    FrontContinuation.Fits (liveInterval (-(s.val : Int)) (-1)) 0 s := by
  have restore : FrontContinuation.jumpLive (0 : FrontContinuation.State cap) s.val = s := by
    apply Fin.ext
    have bound := s.isLt
    simp [FrontContinuation.jumpLive,Nat.min_eq_right (by omega : s.val ≤ cap)]
  rw [← restore]
  have cert := FrontContinuation.fits_at_dead (cap := cap) (liveInterval (-(s.val : Int)) (-1)) 0 s.val
    (by simp [liveInterval]; omega)
    (fun z lo hi => decide_eq_true ⟨by omega,by omega⟩)
  simpa only [restore] using cert

theorem streaming_outer_bound (rule : Rule) (supported : rule = life ∨ rule = highLife) (t : Nat)
    (encode : (Int → Bool) → Code) (decode : Code → (Int → Bool) → Nat → Bool × Bool)
    (correct : Correct rule t encode decode) :
    ∃ embed : Fin (2*t+1) → Code, ∀ a b, embed a = embed b → a = b :=
  ⟨fun s => encode (liveInterval (-(s.val : Int)) (-1)),fun a b same =>
    equal_past_states rule supported correct (basicPast a) (basicPast b) same⟩

/-- Every simultaneous two-front past encoding needs at least one more value
than the exact outer-front state count at ages divisible by four. -/
theorem streaming_lower (rule : Rule) (supported : rule = life ∨ rule = highLife) (k : Nat)
    (encode : (Int → Bool) → Code) (decode : Code → (Int → Bool) → Nat → Bool × Bool)
    (correct : Correct rule (4*k+4) encode decode) :
    ∃ embed : Option (Fin (2*(4*k+4)+1)) → Code, ∀ a b, embed a = embed b → a = b := by
  let t := 4*k+4
  let dark := liveInterval (-2*(t : Int)) (-3)
  let lit := liveInterval (-2*(t : Int)) (-2)
  let history (s : FrontContinuation.State (2*t)) :=
    if s = 0 then dark else liveInterval (-(s.val : Int)) (-1)
  obtain ⟨darkFits,litFits,_,darkBit,litBit⟩ := suffix_obstruction rule supported k
  have fits (s : FrontContinuation.State (2*t)) : FrontContinuation.Fits (history s) 0 s := by
    by_cases zero : s = 0
    · subst s
      simpa only [history,if_pos rfl] using darkFits
    · simpa only [history,if_neg zero] using basicPast s
  have extra (s : FrontContinuation.State (2*t)) (same : encode (history s) = encode lit) : False := by
    have zero := equal_past_states rule supported correct (fits s) litFits same
    subst s
    have equal : encode dark = encode lit := by simpa only [history,if_pos rfl] using same
    let blank : Int → Bool := fun _ => false
    have darkJoin : join dark blank = dark := by
      funext x
      by_cases left : x < 0
      · exact if_pos left
      · simp [join,left,dark,blank,liveInterval,show ¬ x ≤ -3 by omega]
    have litJoin : join lit blank = lit := by
      funext x
      by_cases left : x < 0
      · exact if_pos left
      · simp [join,left,lit,blank,liveInterval,show ¬ x ≤ -2 by omega]
    have first := congrArg Prod.snd (correct dark blank 0)
    have second := congrArg Prod.snd (correct lit blank 0)
    rw [darkJoin,equal] at first
    rw [litJoin] at second
    simp only [Int.natCast_zero,Int.zero_sub] at first second
    exact Bool.false_ne_true (darkBit.symm.trans (first.symm.trans (second.trans litBit)))
  refine ⟨fun s => encode (s.elim lit history),?_⟩
  intro a b equal
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact False.elim (extra b equal.symm)
  | some a =>
    cases b with
    | none => exact False.elim (extra a equal)
    | some b => exact congrArg some (equal_past_states rule supported correct (fits a) (fits b) equal)

end CVLab.FrontPair
