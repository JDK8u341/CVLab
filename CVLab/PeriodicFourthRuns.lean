import CVLab.PeriodicFourthBand

namespace CVLab.PeriodicColumns

private def carriedMargin (carry : Bool) (a b : Int) : Int → Bool :=
  if carry then endpointPair (a-4) (b+4) else fun _ => false

private def shoulders (a b : Int) (x : Int) : Bool :=
  endpointPair a b x || endpointPair (a-1) (b+1) x

def fourthInterval (carry : Bool) (a b : Int) : FourthRows :=
  (tripleInterval a b,carriedMargin carry a b)

private theorem fourth_phase_one (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (wide : a+8 ≤ b) (carry : Bool) :
    innerStep rule (liveInterval a b) (liveInterval a b) (carriedMargin carry a b) =
      endpointPair a b := by
  funext x
  apply Bool.eq_iff_iff.mpr
  cases carry <;> rcases supported with rfl | rfl <;>
    simp only [carriedMargin,innerStep,innerCount,life,highLife,bit,liveInterval,endpointPair,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,if_true,Bool.false_eq_true,
      if_false,Nat.add_zero] <;>
    (repeat' first | omega | split)

private theorem fourth_phase_two (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (wide : a+8 ≤ b) :
    innerStep rule (endpointPair a b) (endpointPair (a-1) (b+1)) (endpointPair a b) =
      shoulders a b := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,life,highLife,bit,endpointPair,shoulders,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] <;>
    (repeat' first | omega | split)

private theorem fourth_phase_three (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (wide : a+8 ≤ b) :
    innerStep rule (liveInterval (a+1) (b-1)) (liveInterval a b) (shoulders a b) =
      endpointPair (a-1) (b+1) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,life,highLife,bit,liveInterval,endpointPair,shoulders,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] <;>
    (repeat' first | omega | split)

private theorem fourth_phase_four (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (wide : a+8 ≤ b) :
    innerStep rule (endpointPair (a+1) (b-1)) (endpointPair a b) (endpointPair (a-1) (b+1)) =
      endpointPair a b := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,life,highLife,bit,endpointPair,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] <;>
    (repeat' first | omega | split)

theorem fourth_four (rule : Rule) (supported : rule = life ∨ rule = highLife) (carry : Bool)
    (a b : Int) (wide : a+8 ≤ b) :
    iterate (fourthTick rule) 4 (fourthInterval carry a b) = fourthInterval true (a+4) (b-4) := by
  have left₂ : a+1+1 = a+2 := by omega
  have left₃ : a+2+1 = a+3 := by omega
  have left₄ : a+3+1 = a+4 := by omega
  have right₂ : b-1-1 = b-2 := by omega
  have right₃ : b-2-1 = b-3 := by omega
  have right₄ : b-3-1 = b-4 := by omega
  have leftBack : a+4-4 = a := by omega
  have rightBack : b-4+4 = b := by omega
  have close : carriedMargin true (a+4) (b-4) = endpointPair a b := by
    simp [carriedMargin,leftBack,rightBack]
  simp only [iterate,fourthTick,innerTick,movingTick,fourthInterval,tripleInterval,pairedInterval,
    erode_interval,left₂,left₃,left₄,right₂,right₃,right₄,
    trail_from_pair _ _ wide,trail_after_pair _ _ wide,trail_after_thick _ _ wide,trail_reset _ _ wide,
    inner_phase_one rule supported _ _ wide,inner_phase_two rule supported _ _ wide,
    inner_phase_three rule supported _ _ wide,inner_phase_four rule supported _ _ wide,
    fourth_phase_one rule supported _ _ wide,fourth_phase_two rule supported _ _ wide,
    fourth_phase_three rule supported _ _ wide,fourth_phase_four rule supported _ _ wide,
    close]

private abbrev Words := Nat × Nat × Nat × Nat

/-- Terminal trajectories use at most 16 positions. The two possible
initial margins have the same trajectory from the first transition. -/
private def terminalRest : Nat → List Words
  | 1 => [(0,0,56,0), (0,0,16,16)]
  | 2 => [(0,48,72,48), (0,0,48,72), (0,0,0,48)]
  | 3 => [(32,80,136,80), (0,32,112,216), (0,0,112,136), (0,0,32,112), (0,0,0,112), (0,0,0,32)]
  | 4 => [(96,144,264,144), (0,96,240,408), (0,0,144,264)]
  | 5 => [(224,272,520,272), (64,224,496,792), (0,224,272,520), (0,64,224,496), (0,0,224,272),
      (0,0,64,224), (0,0,0,224), (0,0,0,64)]
  | 6 => [(480,528,1032,528), (192,480,1008,1560), (0,288,528,1032), (0,0,0,528)]
  | 7 => [(992,1040,2056,1040), (448,992,2032,3096), (128,544,1040,2056), (0,0,0,1040)]
  | 8 => [(2016,2064,4104,2064), (960,2016,4080,6168), (384,1056,2064,4104), (0,0,0,2064)]
  | _ => []

private def terminalAt (carry : Bool) (width : Nat) : Nat → Words
  | 0 =>
    let span := (2^width-1) <<< 4
    (span,span,span,if carry then 1 ||| 2^(width+7) else 0)
  | t+1 => if t < 8 then (terminalRest width)[t]?.getD (0,0,0,0) else (0,0,0,0)

private def wordAt (word : Nat) (i : Int) : Bool :=
  decide (0 ≤ i ∧ i < 16) && word.testBit i.toNat

private def wordBand (origin : Int) (word : Words) : FourthRows :=
  (((fun x => wordAt word.1 (x-origin+4),fun x => wordAt word.2.1 (x-origin+4)),
    fun x => wordAt word.2.2.1 (x-origin+4)),fun x => wordAt word.2.2.2 (x-origin+4))

private def cellsAt (band : FourthRows) (x : Int) : Bool × Bool × Bool × Bool :=
  (band.1.1.1 x,band.1.1.2 x,band.1.2 x,band.2 x)

private theorem cells_ext {first second : FourthRows} (same : ∀ x, cellsAt first x = cellsAt second x) :
    first = second :=
  Prod.ext (Prod.ext (Prod.ext (funext fun x => congrArg Prod.fst (same x))
    (funext fun x => congrArg (fun values => values.2.1) (same x)))
    (funext fun x => congrArg (fun values => values.2.2.1) (same x)))
    (funext fun x => congrArg (fun values => values.2.2.2) (same x))

-- The two guard coordinates cover every possible neighbor of the 16 positions.
set_option maxRecDepth 4096 in
private theorem terminal_initial_tick (high carry : Bool) (w : Fin 9) (i : Fin 18) :
    cellsAt (fourthTick (planarRule high) (wordBand 0 (terminalAt carry w.val 0))) ((i.val : Int)-5) =
      cellsAt (wordBand 0 (terminalAt carry w.val 1)) ((i.val : Int)-5) := by
  cases high <;> cases carry <;> revert w i <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem terminal_later_tick (high : Bool) (w : Fin 9) (t : Fin 8) (i : Fin 18) :
    cellsAt (fourthTick (planarRule high) (wordBand 0 (terminalAt false w.val (t.val+1)))) ((i.val : Int)-5) =
      cellsAt (wordBand 0 (terminalAt false w.val (t.val+1+1))) ((i.val : Int)-5) := by
  have times : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 5 ∨
      t.val = 6 ∨ t.val = 7 := by have := t.isLt; omega
  rcases times with h | h | h | h | h | h | h | h <;> rw [h] <;>
    cases high <;> revert w i <;> decide +kernel

private theorem terminal_transition_check (high carry : Bool) (w : Fin 9) (t : Fin 9) (i : Fin 18) :
    cellsAt (fourthTick (planarRule high) (wordBand 0 (terminalAt carry w.val t.val))) ((i.val : Int)-5) =
      cellsAt (wordBand 0 (terminalAt carry w.val (t.val+1))) ((i.val : Int)-5) := by
  by_cases zero : t.val = 0
  · simpa only [zero,Nat.zero_add] using terminal_initial_tick high carry w i
  · let k : Fin 8 := ⟨t.val-1,by have := t.isLt; omega⟩
    have val : k.val+1 = t.val := by dsimp [k]; omega
    rw [← val]
    exact terminal_later_tick high w k i

private theorem wordBand_moved (a x : Int) (word : Words) :
    cellsAt (wordBand a word) x = cellsAt (wordBand 0 word) (x-a) := by
  simp [cellsAt,wordBand]

private theorem tickWord_moved (rule : Rule) (a x : Int) (word : Words) :
    cellsAt (fourthTick rule (wordBand a word)) x =
      cellsAt (fourthTick rule (wordBand 0 word)) (x-a) := by
  have l : x-1-a = x-a-1 := by omega
  have r : x+1-a = x-a+1 := by omega
  simp [cellsAt,fourthTick,innerTick,movingTick,rowErode,trailStep,innerStep,innerCount,wordBand,l,r]

private theorem terminal_initial (carry : Bool) (a : Int) (w : Fin 9) :
    wordBand a (terminalAt carry w.val 0) = fourthInterval carry a (a+(w.val : Int)-1) := by
  have width := w.isLt
  have span : (fun x => wordAt ((2^w.val-1) <<< 4) (x-a+4)) = liveInterval a (a+(w.val : Int)-1) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [wordAt,liveInterval,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true,decide_eq_true_eq]
    omega
  have margin : (fun x => wordAt (1 ||| 2^(w.val+7)) (x-a+4)) =
      endpointPair (a-4) (a+(w.val : Int)-1+4) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [wordAt,endpointPair,Nat.testBit_or,show (1 : Nat) = 2^0 by rfl,Nat.testBit_two_pow,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    omega
  cases carry
  · simp only [terminalAt,wordBand,fourthInterval,tripleInterval,pairedInterval,carriedMargin,
      Bool.false_eq_true,if_false,span]
    simp [wordAt]
  · simp only [terminalAt,wordBand,fourthInterval,tripleInterval,pairedInterval,carriedMargin,
      if_true,span,margin]

private theorem terminal_tick (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (carry : Bool) (a : Int) (w : Fin 9) (t : Nat) :
    fourthTick rule (wordBand a (terminalAt carry w.val t)) = wordBand a (terminalAt carry w.val (t+1)) := by
  apply cells_ext
  intro x
  by_cases inside : a-5 ≤ x ∧ x ≤ a+12
  · let i : Fin 18 := ⟨(x-a+5).toNat,by omega⟩
    have coordinate : (i.val : Int)-5 = x-a := by dsimp [i]; omega
    rw [tickWord_moved,wordBand_moved]
    by_cases early : t < 9
    · obtain ⟨high,hRule⟩ : ∃ high, planarRule high = rule := by
        rcases supported with rfl | rfl
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
      have checked := terminal_transition_check high carry w ⟨t,early⟩ i
      rw [coordinate,hRule] at checked
      exact checked
    · obtain ⟨n,rfl⟩ : ∃ n, t=n+1 := ⟨t-1,by omega⟩
      have no₁ : ¬ n < 8 := by omega
      have no₂ : ¬ n+1 < 8 := by omega
      simp only [terminalAt,if_neg no₁,if_neg no₂]
      rcases supported with rfl | rfl <;>
        simp [cellsAt,fourthTick,innerTick,movingTick,rowErode,trailStep,innerStep,innerCount,
          wordBand,wordAt,bit,life,highLife]
  · have emptyL : ¬ (0 ≤ x-1-a+4 ∧ x-1-a+4 < 16) := by omega
    have empty0 : ¬ (0 ≤ x-a+4 ∧ x-a+4 < 16) := by omega
    have emptyR : ¬ (0 ≤ x+1-a+4 ∧ x+1-a+4 < 16) := by omega
    rcases supported with rfl | rfl <;>
      simp only [cellsAt,fourthTick,innerTick,movingTick,rowErode,trailStep,innerStep,innerCount,
        wordBand,wordAt,decide_eq_false emptyL,decide_eq_false empty0,decide_eq_false emptyR,
        Bool.false_and] <;> rfl

private theorem terminal_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (carry : Bool) (a : Int) (w : Fin 9) (t : Nat) :
    wordBand a (terminalAt carry w.val t) =
      iterate (fourthTick rule) t (fourthInterval carry a (a+(w.val : Int)-1)) := by
  induction t with
  | zero => exact terminal_initial carry a w
  | succ t ih =>
    rw [iterate,← ih,terminal_tick rule supported]

private def wideRead (carry : Bool) (a b : Int) (t : Nat) (x : Int) : Bool :=
  match t with
  | 0 => carriedMargin carry a b x
  | 1 => endpointPair a b x
  | 2 => shoulders a b x
  | _ => endpointPair (a-1) (b+1) x

private theorem wideRead_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (carry : Bool) (a b : Int) (wide : a+8 ≤ b) (t : Nat) (early : t < 4) (x : Int) :
    wideRead carry a b t x = (iterate (fourthTick rule) t (fourthInterval carry a b)).2 x := by
  have left₂ : a+1+1 = a+2 := by omega
  have right₂ : b-1-1 = b-2 := by omega
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [wideRead,iterate,fourthTick,innerTick,movingTick,fourthInterval,tripleInterval,
      pairedInterval,erode_interval,left₂,right₂,trail_from_pair _ _ wide,trail_after_pair _ _ wide,
      inner_phase_one rule supported _ _ wide,inner_phase_two rule supported _ _ wide,
      fourth_phase_one rule supported _ _ wide,fourth_phase_two rule supported _ _ wide,
      fourth_phase_three rule supported _ _ wide]

private theorem fourth_cycles (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (n : Nat) (width : n = 0 ∨ (8 : Int)*(n : Int) ≤ b-a) :
    iterate (fourthTick rule) (4*n) (fourthInterval false a b) =
      fourthInterval (decide (0 < n)) (a+4*(n : Int)) (b-4*(n : Int)) := by
  cases n with
  | zero => simp [iterate]
  | succ n =>
    have bound : (8 : Int)*((n+1 : Nat) : Int) ≤ b-a := width.resolve_left (by omega)
    have room : a+8 ≤ b := by omega
    have tail : n = 0 ∨ (8 : Int)*(n : Int) ≤ (b-4)-(a+4) := .inr (by omega)
    rw [show 4*(n+1) = 4+4*n by omega,iterate_split,fourth_four rule supported false a b room,
      iterate_interval_cycles _ _ (fourth_four rule supported true) _ _ n tail]
    have left : a+4+4*(n : Int) = a+4*((n+1 : Nat) : Int) := by omega
    have right : b-4-4*(n : Int) = b-4*((n+1 : Nat) : Int) := by omega
    simp only [left,right,Nat.zero_lt_succ,decide_true]

/-- Read the fourth line from the shared checkpoint, including its carried endpoints. -/
def TrailCheckpoint.fourth (step : TrailCheckpoint) (x : Int) : Bool :=
  let carry := decide (0 < step.cycles)
  if step.lo+8 ≤ step.hi then wideRead carry step.lo step.hi step.remain x
  else wordAt (terminalAt carry (step.hi-step.lo+1).toNat step.remain).2.2.2 (x-step.lo+4)

/-- Read the fourth moving line using only interval arithmetic and the
fixed terminal trajectory table. -/
def readFourthRun (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  if t = 0 then false else (trailCheckpoint lo hi t).fourth x

theorem readFourthRun_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (lo hi : Int) (t : Nat) (x : Int) :
    readFourthRun lo hi t x = (fourthReplay rule (liveInterval lo hi) t).2 x := by
  by_cases zero : t = 0
  · simp [zero,readFourthRun,fourthReplay,iterate]
  · let a := lo+1
    let b := hi-1
    let n := min ((t-1)/4) ((b-a).toNat/8)
    let phase := t-(1+4*n)
    let l := a+4*(n : Int)
    let r := b-4*(n : Int)
    let carry := decide (0 < n)
    have timeLimit : n ≤ (t-1)/4 := Nat.min_le_left ..
    have spaceLimit : n ≤ (b-a).toNat/8 := Nat.min_le_right ..
    have next : t = 1+4*n+phase := by dsimp [phase]; omega
    have enough : n = 0 ∨ (8 : Int)*(n : Int) ≤ b-a := by omega
    have first : fourthReplay rule (liveInterval lo hi) 1 = fourthInterval false a b := by
      rw [fourth_first rule supported,erode_interval]
      rfl
    have actual : fourthReplay rule (liveInterval lo hi) t =
        iterate (fourthTick rule) phase (fourthInterval carry l r) := by
      unfold fourthReplay at first ⊢
      rw [next,iterate_split (fourthTick rule) (1+4*n) phase,
        iterate_split (fourthTick rule) 1 (4*n),first,fourth_cycles rule supported a b n enough]
    rw [actual]
    simp only [readFourthRun,if_neg zero]
    change (if l+8 ≤ r then wideRead carry l r phase x
      else wordAt (terminalAt carry (r-l+1).toNat phase).2.2.2 (x-l+4)) = _
    by_cases wide : l+8 ≤ r
    · have room : n < (b-a).toNat/8 := by dsimp only [l,r] at wide; omega
      have limit : n = (t-1)/4 := by
        dsimp only [n] at room ⊢
        have less : (t-1)/4 ≤ (b-a).toNat/8 := by
          apply Nat.le_of_not_gt
          intro opposite
          simp [Nat.min_eq_right (Nat.le_of_lt opposite)] at room
        exact Nat.min_eq_left less
      have early : phase < 4 := by omega
      rw [if_pos wide]
      exact wideRead_exact rule supported carry l r wide phase early x
    · rw [if_neg wide]
      let w : Fin 9 := ⟨(r-l+1).toNat,by omega⟩
      have same : fourthInterval carry l (l+(w.val : Int)-1) = fourthInterval carry l r := by
        by_cases nonempty : l ≤ r
        · have endEq : l+(w.val : Int)-1 = r := by dsimp [w]; omega
          rw [endEq]
        · have nZero : n = 0 := by
            rcases enough with h | h
            · exact h
            · dsimp only [l,r] at nonempty
              omega
          have interval : liveInterval l (l+(w.val : Int)-1) = liveInterval l r := by
            funext z
            apply Bool.eq_iff_iff.mpr
            simp only [liveInterval,decide_eq_true_eq,w]
            omega
          simp [fourthInterval,tripleInterval,pairedInterval,interval,carriedMargin,carry,nZero]
      have read := terminal_exact rule supported carry l w phase
      rw [same] at read
      exact congrArg (fun band : FourthRows => band.2 x) read

def readFourthDistances (left right : Int) (t : Nat) (x : Int) : Bool :=
  if left = 0 ∨ right = 0 then false else readFourthRun (x-left+1) (x+right-1) t x

theorem readFourthDistances_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {p : Nat} (row : Row p) (x : Int) (t : Nat) (left right : Int)
    (leftNear : DeadDistance row (leftDistance x) left)
    (rightNear : DeadDistance row (rightDistance x) right) :
    readFourthDistances left right t x = (fourthReplay rule (fun z => row (residue p z)) t).2 x := by
  let signal := fun z => row (residue p z)
  let a := x-left+1
  let b := x+right-1
  obtain ⟨leftDead,rightDead,clear⟩ := deadDistance_bounds row x left right leftNear rightNear
  change (if left = 0 ∨ right = 0 then false else readFourthRun a b t x) = (fourthReplay rule signal t).2 x
  split
  · rename_i onHole
    have dead : signal x = false := by
      rcases onHole with isLeft | isRight
      · simpa [signal,isLeft] using leftDead
      · simpa [signal,isRight] using rightDead
    exact (fourth_dead rule supported signal x dead t).symm
  · rename_i offHoles
    have l : a-1 = x-left := by dsimp [a]; omega
    have r : b+1 = x+right := by dsimp [b]; omega
    have leftNonneg := leftNear.nonneg
    have rightNonneg := rightNear.nonneg
    rw [readFourthRun_exact rule supported]
    exact (fourth_isolate rule supported signal a b t x clear (l ▸ leftDead) (r ▸ rightDead)
      (by dsimp only [a]; omega) (by dsimp only [b]; omega)).symm

/-- The fourth line needs comparisons below the third line's cutoff at arbitrarily large ages. -/
theorem fourth_terminal_below_inner_thresholds (k : Nat) :
    (∀ c ∈ innerThresholds (4*k+9), c ≤ 4*k+3 ↔ c ≤ 4*k+4) ∧
      readFourthDistances (4*(k : Int)+3) (4*(k : Int)+3) (4*k+9) 0 = false ∧
      readFourthDistances (4*(k : Int)+4) (4*(k : Int)+4) (4*k+9) 0 = true := by
  have timeCycles : (4*k+8)/4 = k+2 := by omega
  constructor
  · intro c used
    have age : 4*k+9 = (4*k+8)+1 := by omega
    rw [age,innerThresholds,timeCycles,List.mem_range'_1] at used
    omega
  have normalized (offset : Int) (fits : offset = 3 ∨ offset = 4) :
      readFourthDistances (4*(k : Int)+offset) (4*(k : Int)+offset) (4*k+9) 0 =
        wordAt (terminalAt (decide (0 < k)) (2*offset-3).toNat 8).2.2.2 (offset+2) := by
    let d : Int := 4*(k : Int)+offset
    have nonzero : d ≠ 0 := by omega
    have ageNonzero : 4*k+9 ≠ 0 := by omega
    have cycles : min ((4*k+9-1)/4) (((0+d-1-1)-(0-d+1+1)).toNat/8) = k := by
      have ninth : 4*k+9-1 = 4*k+8 := by omega
      have widthCycles : ((0+d-1-1)-(0-d+1+1)).toNat/8 = k := by dsimp [d]; omega
      rw [ninth,timeCycles,widthCycles,Nat.min_eq_right (by omega)]
    have phase : 4*k+9-(1+4*k) = 8 := by omega
    have left : (0-d+1+1)+4*(k : Int) = 2-offset := by dsimp [d]; omega
    have right : (0+d-1-1)-4*(k : Int) = offset-2 := by dsimp [d]; omega
    change readFourthDistances d d (4*k+9) 0 = _
    simp only [readFourthDistances,nonzero,or_false,if_false,readFourthRun,if_neg ageNonzero,
      TrailCheckpoint.fourth,trailCheckpoint]
    simp only [cycles,phase,left,right,if_neg (by omega : ¬ 2-offset+8 ≤ offset-2)]
    rw [show offset-2-(2-offset)+1 = 2*offset-3 by omega,show 0-(2-offset)+4 = offset+2 by omega]
  rw [normalized 3 (.inl rfl),normalized 4 (.inr rfl)]
  cases stay : decide (0 < k) <;> decide

private theorem wideRead_shift (carry : Bool) (a b : Int) (phase : Nat) (x : Int) :
    wideRead carry (x+a) (x+b) phase x = wideRead carry a b phase 0 := by
  match phase with
  | 0 =>
    cases carry
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [wideRead,carriedMargin,if_pos rfl,if_true,endpointPair,decide_eq_true_eq]
      omega
  | 1 | 2 | n+3 =>
    apply Bool.eq_iff_iff.mpr
    simp only [wideRead,shoulders,endpointPair,Bool.or_eq_true,decide_eq_true_eq]
    omega

private def fourthAtCycle (left right n cycle : Nat) : Bool :=
  let a : Int := (4*cycle+2 : Nat)-left
  let b : Int := (right : Int)-(4*cycle+2 : Nat)
  let phase := n-4*cycle
  let carry := decide (0 < cycle)
  if a+8 ≤ b then wideRead carry a b phase 0
  else wordAt (terminalAt carry (b-a+1).toNat phase).2.2.2 (4-a)

private def fourthPositive (left right n : Nat) : Bool :=
  fourthAtCycle left right n (min (n/4) ((left+right-4)/8))

private theorem fourthPositive_exact (left right n : Nat) (lp : 0 < left) (rp : 0 < right) (x : Int) :
    fourthPositive left right n = readFourthDistances left right (n+1) x := by
  have leftNZ : (left : Int) ≠ 0 := by omega
  have rightNZ : (right : Int) ≠ 0 := by omega
  simp only [readFourthDistances,leftNZ,rightNZ,or_false,if_false,readFourthRun,Nat.succ_ne_zero,
    Nat.add_one_sub_one]
  let a := x-(left : Int)+1+1
  let b := x+(right : Int)-1-1
  have width : (b-a).toNat = left+right-4 := by dsimp [a,b]; omega
  let cycle := min (n/4) ((left+right-4)/8)
  let actual := min (n/4) ((b-a).toNat/8)
  have cycles : actual = cycle := by simp only [actual,width,cycle]
  have phase : n+1-(1+4*cycle) = n-4*cycle := by omega
  let l : Int := (4*cycle+2 : Nat)-left
  let r : Int := (right : Int)-(4*cycle+2 : Nat)
  have start : a+4*(cycle : Int) = x+l := by dsimp [a,l]; omega
  have stop : b-4*(cycle : Int) = x+r := by dsimp [b,r]; omega
  change fourthAtCycle left right n cycle = (if a+4*(actual : Int)+8 ≤ b-4*(actual : Int) then
    wideRead (decide (0 < actual)) (a+4*(actual : Int)) (b-4*(actual : Int)) (n+1-(1+4*actual)) x
    else wordAt (terminalAt (decide (0 < actual)) (b-4*(actual : Int)-(a+4*(actual : Int))+1).toNat
      (n+1-(1+4*actual))).2.2.2 (x-(a+4*(actual : Int))+4))
  rw [cycles,start,stop,phase,show x+r-(x+l)+1 = r-l+1 by omega,show x-(x+l)+4 = 4-l by omega]
  simp only [wideRead_shift]
  change (if l+8 ≤ r then _ else _) = (if x+l+8 ≤ x+r then _ else _)
  by_cases wide : l+8 ≤ r
  · rw [if_pos wide,if_pos (by omega : x+l+8 ≤ x+r)]
  · rw [if_neg wide,if_neg (by omega : ¬ x+l+8 ≤ x+r)]

private theorem wideRead_off (carry : Bool) (a b : Int) (phase : Nat) (wide : a+8 ≤ b)
    (outside : 4 < a ∨ b+4 < 0) : wideRead carry a b phase 0 = false := by
  match phase with
  | 0 =>
    cases carry <;> simp [wideRead,carriedMargin,endpointPair] <;> omega
  | 1 | 2 | n+3 =>
    simp only [wideRead,shoulders,endpointPair,Bool.or_eq_false_iff,decide_eq_false_iff_not] <;> omega

private theorem terminalAt_fourth_expired (carry : Bool) (width age : Nat) (late : 9 ≤ age) :
    (terminalAt carry width age).2.2.2 = 0 := by
  cases age with
  | zero => omega
  | succ n => simp [terminalAt,show ¬ n < 8 by omega]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem terminal_margin_check :
    ∀ (carry : Bool) (width phase : Fin 9) (i : Fin 16),
      wordAt (terminalAt carry width.val phase.val).2.2.2 (i.val : Int) = true →
      (phase.val : Int)-6 ≤ (i.val : Int)-4 ∧
        (i.val : Int)-4 ≤ (width.val : Int)-1-phase.val+6 := by
  decide +kernel

private theorem wide_margin (carry : Bool) (lo hi : Int) (phase : Nat) (x : Int)
    (ordered : lo ≤ hi) (early : phase < 4) (lit : wideRead carry lo hi phase x = true) :
    lo+(phase : Int)-6 ≤ x ∧ x ≤ hi-(phase : Int)+6 := by
  rcases (show phase = 0 ∨ phase = 1 ∨ phase = 2 ∨ phase = 3 by omega) with rfl | rfl | rfl | rfl
  · cases carry <;> simp [wideRead,carriedMargin,endpointPair] at lit <;> omega
  all_goals
    simp only [wideRead,shoulders,endpointPair,Bool.or_eq_true,decide_eq_true_eq] at lit
    omega

/-- The fourth line can light only within six columns of the age-adjusted
run bounds. This counts the carried endpoints and the terminal trace. -/
theorem readFourthRun_margin (lo hi : Int) (t : Nat) (x : Int) (lit : readFourthRun lo hi t x = true) :
    lo+(t : Int)-6 ≤ x ∧ x ≤ hi-(t : Int)+6 := by
  by_cases zero : t = 0
  · simp [readFourthRun,zero] at lit
  let step := trailCheckpoint lo hi t
  let cycles := min ((t-1)/4) ((hi-1-(lo+1)).toNat/8)
  have remains : (step.remain : Int) = (t : Int)-(1+4*(cycles : Int)) := by
    have time : cycles ≤ (t-1)/4 := Nat.min_le_left ..
    change ((t-(1+4*cycles) : Nat) : Int) = _
    omega
  have ends : step.lo = lo+1+4*(cycles : Int) ∧ step.hi = hi-1-4*(cycles : Int) := ⟨rfl,rfl⟩
  have litStep : step.fourth x = true := by simpa only [readFourthRun,if_neg zero] using lit
  have bounded : step.lo+(step.remain : Int)-6 ≤ x ∧ x ≤ step.hi-(step.remain : Int)+6 := by
    unfold TrailCheckpoint.fourth at litStep
    by_cases wide : step.lo+8 ≤ step.hi
    · rw [if_pos wide] at litStep
      exact wide_margin _ _ _ _ _ (by omega) (trailCheckpoint_wide lo hi t wide) litStep
    · rw [if_neg wide] at litStep
      have early : step.remain < 9 := by
        apply Nat.lt_of_not_ge
        intro late
        simp [terminalAt_fourth_expired _ _ _ late,wordAt] at litStep
      have ordered : step.lo ≤ step.hi+1 := by
        apply Classical.byContradiction
        intro empty
        have noCycle : step.cycles = 0 := by
          have fits : cycles ≤ ((hi-1-(lo+1)).toNat/8) := Nat.min_le_right ..
          change cycles = 0
          rw [ends.1,ends.2] at empty
          omega
        have width : (step.hi-step.lo+1).toNat = 0 := by omega
        rw [noCycle,width] at litStep
        cases phase : step.remain with
        | zero => simp [phase,terminalAt,wordAt] at litStep
        | succ k =>
          by_cases h : k < 8 <;> simp [phase,terminalAt,terminalRest,wordAt,h] at litStep
      have pos : 0 ≤ x-step.lo+4 ∧ x-step.lo+4 < 16 := by
        simp only [wordAt,Bool.and_eq_true,decide_eq_true_eq] at litStep
        exact litStep.1
      let i : Fin 16 := ⟨(x-step.lo+4).toNat,by omega⟩
      let width : Fin 9 := ⟨(step.hi-step.lo+1).toNat,by omega⟩
      have atI : (i.val : Int) = x-step.lo+4 := Int.toNat_of_nonneg pos.1
      have span : (width.val : Int) = step.hi-step.lo+1 := Int.toNat_of_nonneg (by omega)
      have atWord : wordAt (terminalAt (decide (0 < step.cycles)) width.val step.remain).2.2.2 (i.val : Int) = true := by
        rw [atI]
        exact litStep
      have inner := terminal_margin_check (decide (0 < step.cycles)) width ⟨step.remain,early⟩ i atWord
      change (step.remain : Int)-6 ≤ (i.val : Int)-4 ∧
        (i.val : Int)-4 ≤ (width.val : Int)-1-step.remain+6 at inner
      rw [atI,span] at inner
      omega
  omega

private theorem fourthPositive_far (left right n : Nat) (lp : 0 < left) (rp : 0 < right)
    (outside : left < 4*(n/4)-19 ∨ right < 4*(n/4)-19) :
    fourthPositive left right n = false := by
  let k := n/4
  let space := (left+right-4)/8
  let cycle := min k space
  let a : Int := (4*cycle+2 : Nat)-left
  let b : Int := (right : Int)-(4*cycle+2 : Nat)
  change left < 4*k-19 ∨ right < 4*k-19 at outside
  change (if a+8 ≤ b then wideRead (decide (0 < cycle)) a b (n-4*cycle) 0
    else wordAt (terminalAt (decide (0 < cycle)) (b-a+1).toNat (n-4*cycle)).2.2.2 (4-a)) = false
  have enough : a ≤ b+2 := by
    have spaceLimit : cycle ≤ space := Nat.min_le_right ..
    dsimp [a,b,space] at *
    omega
  by_cases recent : k ≤ cycle+2
  · have off : 4 < a ∨ b+13 < 0 := by dsimp [a,b]; omega
    split
    · exact wideRead_off _ _ _ _ (by assumption) (by omega)
    · have bad : ¬(0 ≤ 4-a ∧ 4-a < 16) := by omega
      simp [wordAt,bad]
  · have exhausted : cycle = space := Nat.min_eq_right (by omega)
    have late : 9 ≤ n-4*cycle := by dsimp [k] at *; omega
    have short : ¬ a+8 ≤ b := by dsimp [space] at exhausted; dsimp [a,b]; omega
    simp [short,terminalAt_fourth_expired _ _ _ late,wordAt]

private theorem fourthPositive_wide (left right n : Nat) (wide : 8*(n/4)+12 ≤ left+right) :
    fourthPositive left right n = wideRead (decide (0 < n/4)) ((4*(n/4)+2 : Nat)-(left : Int))
      ((right : Int)-(4*(n/4)+2 : Nat)) (n%4) 0 := by
  have many : n/4 ≤ (left+right-4)/8 := by omega
  have phase : n-4*(n/4) = n%4 := by omega
  simp only [fourthPositive,Nat.min_eq_left many,fourthAtCycle,phase]
  exact if_pos (by omega)

private theorem fourthPositive_clip (left right n : Nat) (loL : 4*(n/4)-19 ≤ left) (loR : 4*(n/4)-19 ≤ right) :
    fourthPositive left right n = fourthPositive (min left (4*(n/4)+33)) (min right (4*(n/4)+33)) n := by
  let base := 4*(n/4)+2
  let cap := 4*(n/4)+33
  by_cases fit : left ≤ cap ∧ right ≤ cap
  · rw [Nat.min_eq_left fit.1,Nat.min_eq_left fit.2]
  · have wide : 8*(n/4)+12 ≤ left+right := by dsimp [cap] at *; omega
    have clippedWide : 8*(n/4)+12 ≤ min left cap+min right cap := by dsimp [cap] at *; omega
    rw [fourthPositive_wide _ _ _ wide,fourthPositive_wide _ _ _ clippedWide]
    change wideRead (decide (0 < n/4)) ((base : Int)-left) ((right : Int)-base) (n%4) 0 =
      wideRead (decide (0 < n/4)) ((base : Int)-(min left cap : Nat)) ((min right cap : Nat)-(base : Int)) (n%4) 0
    have greater : base+4 < cap := by dsimp [base,cap]; omega
    have phase : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
    rcases phase with h | h | h | h <;> rw [h]
    · by_cases hold : 0 < n/4
      · apply Bool.eq_iff_iff.mpr
        by_cases keepLeft : left ≤ cap <;> by_cases keepRight : right ≤ cap <;>
          simp [wideRead,carriedMargin,hold,endpointPair,Nat.min_def,keepLeft,keepRight] <;> omega
      · simp [wideRead,carriedMargin,hold]
    all_goals
      apply Bool.eq_iff_iff.mpr
      by_cases keepLeft : left ≤ cap <;> by_cases keepRight : right ≤ cap <;>
        simp only [wideRead,shoulders,endpointPair,Bool.or_eq_true,decide_eq_true_eq,Nat.min_def,
          keepLeft,keepRight,if_pos,if_neg,if_true,if_false] <;> omega

/-- The fourth line depends only on a bounded band of age-dependent distance thresholds. -/
def fourthDistanceRead (left right : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    if left < 4*(n/4)-19 ∨ right < 4*(n/4)-19 then false
    else fourthPositive (min left (4*(n/4)+33)) (min right (4*(n/4)+33)) n

theorem fourthDistanceRead_exact (left right age : Nat) (lp : 0 < left) (rp : 0 < right) (x : Int) :
    fourthDistanceRead left right age = readFourthDistances left right age x := by
  cases age with
  | zero => simp [fourthDistanceRead,readFourthDistances,readFourthRun]
  | succ n =>
    rw [← fourthPositive_exact left right n lp rp x]
    simp only [fourthDistanceRead]
    split
    · exact (fourthPositive_far _ _ _ lp rp (by assumption)).symm
    · exact fourthPositive_clip _ _ _ (by omega) (by omega) |>.symm

def fourthThresholds : Nat → List Nat
  | 0 => []
  | n+1 =>
    let base := 4*(n/4)
    List.range' (base-19) (base+34-(base-19))

theorem fourthThresholds_length (age : Nat) : (fourthThresholds age).length ≤ 53 := by
  cases age <;> simp [fourthThresholds] <;> omega

theorem fourthDistanceRead_congr (age l r a b : Nat)
    (left : ∀ c ∈ fourthThresholds age, c ≤ l ↔ c ≤ a)
    (right : ∀ c ∈ fourthThresholds age, c ≤ r ↔ c ≤ b) :
    fourthDistanceRead l r age = fourthDistanceRead a b age := by
  cases age with
  | zero => rfl
  | succ n =>
    let lo := 4*(n/4)-19
    let hi := 4*(n/4)+33
    have member (t : Nat) (lower : lo ≤ t) (upper : t ≤ hi) : t ∈ fourthThresholds (n+1) := by
      simp only [fourthThresholds,List.mem_range'_1]
      dsimp [lo,hi] at *
      omega
    have lowL := left lo (member lo (by omega) (by dsimp [lo,hi]; omega))
    have lowR := right lo (member lo (by omega) (by dsimp [lo,hi]; omega))
    have same (i j : Nat) (nearI : lo ≤ i) (nearJ : lo ≤ j)
        (comp : ∀ c ∈ fourthThresholds (n+1), c ≤ i ↔ c ≤ j) : min i hi = min j hi := by
      have capped (t : Nat) (lower : lo ≤ t) (upper : t ≤ hi) : t ≤ min i hi ↔ t ≤ min j hi := by
        simp only [Nat.le_min,upper,and_true]
        exact comp t (member t lower upper)
      apply Nat.le_antisymm
      · exact (capped (min i hi) (by dsimp [lo,hi] at *; omega) (Nat.min_le_right ..)).mp (Nat.le_refl _)
      · exact (capped (min j hi) (by dsimp [lo,hi] at *; omega) (Nat.min_le_right ..)).mpr (Nat.le_refl _)
    change (if l < lo ∨ r < lo then false else fourthPositive (min l hi) (min r hi) n) =
      (if a < lo ∨ b < lo then false else fourthPositive (min a hi) (min b hi) n)
    by_cases off : l < lo ∨ r < lo
    · rw [if_pos off,if_pos (by omega : a < lo ∨ b < lo)]
    · rw [if_neg off,if_neg (by omega : ¬(a < lo ∨ b < lo)),same l a (by omega) (by omega) left,
        same r b (by omega) (by omega) right]

/-- When a tight period leaves at most one extra column after the front survives,
the late fourth-line read identifies both distances exactly. -/
theorem fourthDistanceRead_tight_terminal (k l r : Nat) (left : 4*k+4 ≤ l) (right : 4*k+4 ≤ r)
    (width : l+r ≤ 8*k+9) :
    fourthDistanceRead l r (4*k+9) = decide (l = 4*k+4 ∧ r = 4*k+4) := by
  have posL : 0 < l := by omega
  have posR : 0 < r := by omega
  rw [fourthDistanceRead_exact l r _ posL posR 0]
  have ageEq : 4*k+9 = (4*k+8)+1 := by omega
  rw [ageEq,← fourthPositive_exact l r (4*k+8) posL posR 0]
  have cycle : min ((4*k+8)/4) ((l+r-4)/8) = k := by
    have spatial : (l+r-4)/8 = k := by omega
    rw [spatial,Nat.min_eq_right (by omega)]
  rw [fourthPositive,cycle]
  change (if ((4*k+2 : Nat) : Int)-l+8 ≤ (r : Int)-(4*k+2 : Nat) then _ else _) = _
  rw [if_neg (by omega)]
  let a : Int := (4*k+2 : Nat)-l
  let b : Int := (r : Int)-(4*k+2 : Nat)
  change wordAt (terminalAt (decide (0 < k)) (b-a+1).toNat (4*k+8-4*k)).2.2.2 (4-a) = _
  have phase : 4*k+8-4*k = 8 := by omega
  by_cases exactWidth : l+r = 8*k+8
  · have short : (b-a+1).toNat = 5 := by dsimp [a,b]; omega
    have atCenter : 4-a = 6 := by dsimp [a]; omega
    have fixed : l = 4*k+4 ∧ r = 4*k+4 := by omega
    rw [short,atCenter,phase,decide_eq_true fixed]
    cases decide (0 < k) <;> decide
  · have longer : (b-a+1).toNat = 6 := by dsimp [a,b]; omega
    have other : ¬(l = 4*k+4 ∧ r = 4*k+4) := by omega
    rw [longer,phase,decide_eq_false other]
    simp [terminalAt,terminalRest,wordAt]

end CVLab.PeriodicColumns
