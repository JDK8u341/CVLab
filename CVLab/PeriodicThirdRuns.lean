import CVLab.PeriodicThirdBand

namespace CVLab.PeriodicColumns

def tripleInterval (a b : Int) : InnerRows :=
  (pairedInterval a b,liveInterval a b)

theorem inner_phase_one (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (wide : a+8 ≤ b) :
    innerStep rule (liveInterval a b) (liveInterval a b) (liveInterval a b) =
      endpointPair (a-1) (b+1) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,life,highLife,bit,liveInterval,endpointPair,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] <;>
    (repeat' first | omega | split)

theorem inner_phase_two (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (wide : a+8 ≤ b) :
    innerStep rule (liveInterval (a+1) (b-1)) (endpointPair a b) (endpointPair (a-1) (b+1)) =
      liveInterval a b := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,life,highLife,bit,liveInterval,endpointPair,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] <;>
    (repeat' first | omega | split)

theorem inner_phase_three (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (wide : a+8 ≤ b) :
    innerStep rule (liveInterval (a+2) (b-2)) (liveInterval (a+1) (b-1)) (liveInterval a b) =
      endpointPair a b := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,life,highLife,bit,liveInterval,endpointPair,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] <;>
    (repeat' first | omega | split)

theorem inner_phase_four (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (wide : a+8 ≤ b) :
    innerStep rule (liveInterval (a+3) (b-3)) (endpointPair (a+1) (b-1)) (endpointPair a b) =
      liveInterval (a+4) (b-4) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,life,highLife,bit,liveInterval,endpointPair,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] <;>
    (repeat' first | omega | split)

theorem inner_four (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (wide : a+8 ≤ b) :
    iterate (innerTick rule) 4 (tripleInterval a b) = tripleInterval (a+4) (b-4) := by
  have left₂ : a+1+1 = a+2 := by omega
  have left₃ : a+2+1 = a+3 := by omega
  have left₄ : a+3+1 = a+4 := by omega
  have right₂ : b-1-1 = b-2 := by omega
  have right₃ : b-2-1 = b-3 := by omega
  have right₄ : b-3-1 = b-4 := by omega
  simp only [iterate,innerTick,movingTick,tripleInterval,pairedInterval,
    erode_interval,left₂,left₃,left₄,right₂,right₃,right₄,
    trail_from_pair _ _ wide,trail_after_pair _ _ wide,trail_after_thick _ _ wide,trail_reset _ _ wide,
    inner_phase_one rule supported _ _ wide,inner_phase_two rule supported _ _ wide,
    inner_phase_three rule supported _ _ wide,inner_phase_four rule supported _ _ wide]

private def InnerSupported (band : InnerRows) (a b : Int) : Prop :=
  SupportedOn band.1 a b ∧ ∀ x, x < a-1 ∨ b+1 < x → band.2 x = false

private theorem inner_supported (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : InnerRows) (a b : Int) (within : InnerSupported band a b) :
    InnerSupported (innerTick rule band) a b := by
  refine ⟨moving_supported _ _ _ within.1,?_⟩
  intro x out
  have ⟨fL,bL⟩ := within.1 (x-1) (by omega)
  have ⟨f0,b0⟩ := within.1 x (by omega)
  have ⟨fR,bR⟩ := within.1 (x+1) (by omega)
  change innerStep rule band.1.1 band.1.2 band.2 x = false
  have same :
      innerStep rule band.1.1 band.1.2 band.2 x = innerStep rule band.1.1 (fun _ => false) band.2 x := by
    simp only [innerStep,innerCount,bL,b0,bR]
  rw [same]
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,fL,f0,fR,within.2 x out] <;>
    cases band.2 (x-1) <;> cases band.2 (x+1) <;> decide

private theorem inner_support_replay (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : InnerRows) (a b : Int) (within : InnerSupported band a b) (t : Nat) :
    InnerSupported (iterate (innerTick rule) t band) a b := by
  induction t with
  | zero => exact within
  | succ t ih => exact inner_supported rule supported _ _ _ ih

private theorem inner_interval_supported (a b : Int) : InnerSupported (tripleInterval a b) a b := by
  constructor
  · intro x out
    have absent : ¬(a ≤ x ∧ x ≤ b) := by omega
    simp [tripleInterval,pairedInterval,liveInterval,absent]
  · intro x out
    have absent : ¬(a ≤ x ∧ x ≤ b) := by omega
    simp [tripleInterval,liveInterval,absent]

private abbrev InnerWords := Nat × Nat × Nat

/-- Terminal trajectories for the empty interval and for widths one to
eight. Each word uses ten bits, including one margin cell at each end.
The transition checker below verifies both rules. -/
private def terminalTrace : Nat → List InnerWords
  | 1 => [(2,2,2), (0,0,7), (0,0,2)]
  | 2 => [(6,6,6), (0,6,9), (0,0,6)]
  | 3 => [(14,14,14), (4,10,17), (0,4,14), (0,0,14), (0,0,4)]
  | 4 => [(30,30,30), (12,18,33), (0,12,30), (0,0,18)]
  | 5 => [(62,62,62), (28,34,65), (8,28,62), (0,28,34), (0,8,28), (0,0,28), (0,0,8)]
  | 6 => [(126,126,126), (60,66,129), (24,60,126), (0,36,66)]
  | 7 => [(254,254,254), (124,130,257), (56,124,254), (16,68,130)]
  | 8 => [(510,510,510), (252,258,513), (120,252,510), (48,132,258)]
  | _ => []

private def terminalAt (width time : Nat) : InnerWords :=
  if time < 7 then (terminalTrace width)[time]?.getD (0,0,0) else (0,0,0)

private def wordAt (word : Nat) (i : Int) : Bool :=
  decide (0 ≤ i ∧ i < 10) && word.testBit i.toNat

private def wordBand (origin : Int) (words : InnerWords) : InnerRows :=
  ((fun x => wordAt words.1 (x-origin+1),fun x => wordAt words.2.1 (x-origin+1)),
    fun x => wordAt words.2.2 (x-origin+1))

private def cellsAt (band : InnerRows) (x : Int) : Bool × Bool × Bool :=
  (band.1.1 x,band.1.2 x,band.2 x)

private theorem cells_ext {first second : InnerRows} (same : ∀ x, cellsAt first x = cellsAt second x) :
    first = second :=
  Prod.ext (Prod.ext (funext fun x => congrArg Prod.fst (same x))
    (funext fun x => congrArg (fun values => values.2.1) (same x)))
    (funext fun x => congrArg (fun values => values.2.2) (same x))

private theorem terminal_initial_check : ∀ (w : Fin 9) (i : Fin 10),
    cellsAt (wordBand 0 (terminalAt w.val 0)) ((i.val : Int)-1) =
      cellsAt (tripleInterval 0 ((w.val : Int)-1)) ((i.val : Int)-1) := by decide +kernel

private theorem terminal_transition_check : ∀ (high : Bool) (w : Fin 9) (t : Fin 7) (i : Fin 10),
    cellsAt (innerTick (planarRule high) (wordBand 0 (terminalAt w.val t.val))) ((i.val : Int)-1) =
      cellsAt (wordBand 0 (terminalAt w.val (t.val+1))) ((i.val : Int)-1) := by decide +kernel

private theorem cells_wordBand_translate (a x : Int) (word : InnerWords) :
    cellsAt (wordBand a word) x = cellsAt (wordBand 0 word) (x-a) := by
  simp [cellsAt,wordBand]

private theorem cells_tickWord_translate (rule : Rule) (a x : Int) (word : InnerWords) :
    cellsAt (innerTick rule (wordBand a word)) x =
      cellsAt (innerTick rule (wordBand 0 word)) (x-a) := by
  have l : x-1-a = x-a-1 := by omega
  have r : x+1-a = x-a+1 := by omega
  simp [cellsAt,innerTick,movingTick,rowErode,trailStep,innerStep,innerCount,wordBand,l,r]

private theorem terminalAt_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a : Int) (w : Fin 9) (t : Nat) :
    wordBand a (terminalAt w.val t) =
      iterate (innerTick rule) t (tripleInterval a (a+(w.val : Int)-1)) := by
  let b := a+(w.val : Int)-1
  have width := w.isLt
  have within (n : Nat) :=
    inner_support_replay rule supported (tripleInterval a b) a b (inner_interval_supported a b) n
  induction t with
  | zero =>
    apply cells_ext
    intro x
    by_cases inside : a-1 ≤ x ∧ x ≤ a+8
    · let i : Fin 10 := ⟨(x-a+1).toNat,by omega⟩
      have coordinate : (i.val : Int)-1 = x-a := by dsimp [i]; omega
      have checked := terminal_initial_check w i
      rw [coordinate] at checked
      have sides : (0 ≤ x-a ∧ x-a ≤ (w.val : Int)-1) ↔ (a ≤ x ∧ x ≤ a+(w.val : Int)-1) := by omega
      rw [cells_wordBand_translate]
      simpa only [cellsAt,tripleInterval,pairedInterval,liveInterval,sides,
        iterate] using checked
    · have outside : x < a-1 ∨ b+1 < x := by dsimp [b]; omega
      obtain ⟨f,g⟩ := (within 0).1 x (by omega)
      have h := (within 0).2 x outside
      have empty : ¬(0 ≤ x-a+1 ∧ x-a+1 < 10) := by omega
      dsimp only [b] at f g h
      simp only [cellsAt,wordBand,wordAt,decide_eq_false empty,Bool.false_and,f,g,h]
  | succ t ih =>
    apply cells_ext
    intro x
    by_cases inside : a-1 ≤ x ∧ x ≤ a+8
    · let i : Fin 10 := ⟨(x-a+1).toNat,by omega⟩
      have coordinate : (i.val : Int)-1 = x-a := by dsimp [i]; omega
      rw [iterate,← ih,cells_wordBand_translate,cells_tickWord_translate]
      by_cases early : t < 7
      · obtain ⟨high,hRule⟩ : ∃ high, planarRule high = rule := by
          rcases supported with rfl | rfl
          · exact ⟨false,rfl⟩
          · exact ⟨true,rfl⟩
        have checked := terminal_transition_check high w ⟨t,early⟩ i
        rw [coordinate,hRule] at checked
        exact checked.symm
      · have late : ¬ t+1 < 7 := by omega
        simp only [terminalAt,if_neg early,if_neg late]
        rcases supported with rfl | rfl <;>
          simp [cellsAt,innerTick,movingTick,rowErode,trailStep,innerStep,innerCount,
            wordBand,wordAt,bit,life,highLife]
    · have outside : x < a-1 ∨ b+1 < x := by dsimp [b]; omega
      obtain ⟨f,g⟩ := (within (t+1)).1 x (by omega)
      have h := (within (t+1)).2 x outside
      have empty : ¬(0 ≤ x-a+1 ∧ x-a+1 < 10) := by omega
      dsimp only [b] at f g h
      simp only [cellsAt,wordBand,wordAt,decide_eq_false empty,Bool.false_and,f,g,h]

private def innerPhaseRead (a b : Int) (t : Nat) (x : Int) : Bool :=
  match t with
  | 0 => liveInterval a b x
  | 1 => endpointPair (a-1) (b+1) x
  | 2 => liveInterval a b x
  | _ => endpointPair a b x

private theorem inner_wide_read (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (wide : a+8 ≤ b) (t : Nat) (early : t < 4) (x : Int) :
    innerPhaseRead a b t x =
      (iterate (innerTick rule) t (tripleInterval a b)).2 x := by
  have left₂ : a+1+1 = a+2 := by omega
  have right₂ : b-1-1 = b-2 := by omega
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [innerPhaseRead,iterate,innerTick,movingTick,tripleInterval,pairedInterval,erode_interval,left₂,right₂,
      trail_from_pair _ _ wide,trail_after_pair _ _ wide,
      inner_phase_one rule supported _ _ wide,inner_phase_two rule supported _ _ wide,
      inner_phase_three rule supported _ _ wide]

/-- Use the same four-phase checkpoint as the first two lines. -/
def TrailCheckpoint.inner (step : TrailCheckpoint) (x : Int) : Bool :=
  if step.lo+8 ≤ step.hi then innerPhaseRead step.lo step.hi step.remain x
  else wordAt (terminalAt (step.hi-step.lo+1).toNat step.remain).2.2 (x-step.lo+1)

/-- Exact third-line read of one isolated live run. Only endpoint
arithmetic and a fixed-size terminal trace are needed. -/
def readInnerRun (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  if t = 0 then false else (trailCheckpoint lo hi t).inner x

theorem readInnerRun_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (lo hi : Int) (t : Nat) (x : Int) :
    readInnerRun lo hi t x = (innerReplay rule (liveInterval lo hi) t).2 x := by
  by_cases zero : t = 0
  · simp [zero,readInnerRun,innerReplay,iterate]
  · let a := lo+1
    let b := hi-1
    let cycles := min ((t-1)/4) ((b-a).toNat/8)
    let remain := t-(1+4*cycles)
    let l := a+4*(cycles : Int)
    let r := b-4*(cycles : Int)
    have timeLimit : cycles ≤ (t-1)/4 := Nat.min_le_left ..
    have spaceLimit : cycles ≤ (b-a).toNat/8 := Nat.min_le_right ..
    have next : t = 1+4*cycles+remain := by dsimp [remain]; omega
    have enough : cycles = 0 ∨ (8 : Int)*(cycles : Int) ≤ b-a := by omega
    have first : innerReplay rule (liveInterval lo hi) 1 = tripleInterval a b := by
      rw [inner_first rule supported,erode_interval]
      rfl
    have actual : innerReplay rule (liveInterval lo hi) t =
        iterate (innerTick rule) remain (tripleInterval l r) := by
      unfold innerReplay at first ⊢
      rw [next,iterate_split (innerTick rule) (1+4*cycles) remain,
        iterate_split (innerTick rule) 1 (4*cycles),first,
        iterate_interval_cycles _ _ (inner_four rule supported) a b cycles enough]
    rw [actual]
    simp only [readInnerRun,if_neg zero]
    change (if l+8 ≤ r then innerPhaseRead l r remain x
      else wordAt (terminalAt (r-l+1).toNat remain).2.2 (x-l+1)) = _
    by_cases wide : l+8 ≤ r
    · have room : cycles < (b-a).toNat/8 := by dsimp only [l,r] at wide; omega
      have limit : cycles = (t-1)/4 := by
        dsimp only [cycles] at room ⊢
        have less : (t-1)/4 ≤ (b-a).toNat/8 := by
          apply Nat.le_of_not_gt
          intro opposite
          simp [Nat.min_eq_right (Nat.le_of_lt opposite)] at room
        exact Nat.min_eq_left less
      have early : remain < 4 := by omega
      rw [if_pos wide]
      exact inner_wide_read rule supported l r wide remain early x
    · rw [if_neg wide]
      let w : Fin 9 := ⟨(r-l+1).toNat,by omega⟩
      have same : tripleInterval l (l+(w.val : Int)-1) = tripleInterval l r := by
        have interval : liveInterval l (l+(w.val : Int)-1) = liveInterval l r := by
          funext z
          apply Bool.eq_iff_iff.mpr
          simp only [liveInterval,decide_eq_true_eq,w]
          omega
        simp only [tripleInterval,pairedInterval,interval]
      have read := terminalAt_exact rule supported l w remain
      rw [same] at read
      exact congrArg (fun band : InnerRows => band.2 x) read

def readInnerDistances (left right : Int) (t : Nat) (x : Int) : Bool :=
  if left = 0 ∨ right = 0 then false else readInnerRun (x-left+1) (x+right-1) t x

theorem readInnerDistances_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {p : Nat} (row : Row p) (x : Int) (t : Nat) (left right : Int)
    (leftNear : DeadDistance row (leftDistance x) left)
    (rightNear : DeadDistance row (rightDistance x) right) :
    readInnerDistances left right t x = (innerReplay rule (fun z => row (residue p z)) t).2 x := by
  let signal := fun z => row (residue p z)
  let a := x-left+1
  let b := x+right-1
  obtain ⟨leftDead,rightDead,clear⟩ := deadDistance_bounds row x left right leftNear rightNear
  change (if left = 0 ∨ right = 0 then false else readInnerRun a b t x) = (innerReplay rule signal t).2 x
  split
  · rename_i onHole
    have dead : signal x = false := by
      rcases onHole with isLeft | isRight
      · simpa [signal,isLeft] using leftDead
      · simpa [signal,isRight] using rightDead
    exact (inner_dead rule supported signal x dead t).symm
  · rename_i offHoles
    have l : a-1 = x-left := by dsimp [a]; omega
    have r : b+1 = x+right := by dsimp [b]; omega
    have leftNonneg := leftNear.nonneg
    have rightNonneg := rightNear.nonneg
    rw [readInnerRun_exact rule supported]
    exact (inner_isolate rule supported signal a b clear (l ▸ leftDead) (r ▸ rightDead) t x
      (by dsimp only [a]; omega) (by dsimp only [b]; omega)).symm

private theorem innerPhaseRead_shift (a b x : Int) (phase : Nat) :
    innerPhaseRead (x+a) (x+b) phase x = innerPhaseRead a b phase 0 := by
  match phase with
  | 0 | 1 | 2 | n+3 =>
    apply Bool.eq_iff_iff.mpr
    simp only [innerPhaseRead,liveInterval,endpointPair,Bool.or_eq_true,decide_eq_true_eq]
    omega

private def innerAtCycle (left right n c : Nat) : Bool :=
  let a : Int := (4*c+2 : Nat)-left
  let b : Int := (right : Int)-(4*c+2 : Nat)
  let remain := n-4*c
  if a+8 ≤ b then innerPhaseRead a b remain 0
  else wordAt (terminalAt (b-a+1).toNat remain).2.2 (1-a)

private def innerPositive (left right n : Nat) : Bool :=
  innerAtCycle left right n (min (n/4) ((left+right-4)/8))

private theorem innerPositive_exact (left right n : Nat) (lp : 0 < left) (rp : 0 < right) (x : Int) :
    innerPositive left right n = readInnerDistances left right (n+1) x := by
  have leftNZ : (left : Int) ≠ 0 := by omega
  have rightNZ : (right : Int) ≠ 0 := by omega
  simp only [readInnerDistances,leftNZ,rightNZ,or_false,if_false,readInnerRun,Nat.succ_ne_zero,
    Nat.add_one_sub_one]
  let a := x-(left : Int)+1+1
  let b := x+(right : Int)-1-1
  have width : (b-a).toNat = left+right-4 := by dsimp [a,b]; omega
  let c := min (n/4) ((left+right-4)/8)
  have age : n+1-(1+4*c) = n-4*c := by omega
  let l : Int := (4*c+2 : Nat)-left
  let r : Int := (right : Int)-(4*c+2 : Nat)
  have start : a+4*(c : Int) = x+l := by dsimp [a,l]; omega
  have stop : b-4*(c : Int) = x+r := by dsimp [b,r]; omega
  let actual := min (n/4) ((b-a).toNat/8)
  have cycles : actual = c := by simp only [actual,width,c]
  change innerAtCycle left right n c = (if a+4*(actual : Int)+8 ≤ b-4*(actual : Int) then
    innerPhaseRead (a+4*(actual : Int)) (b-4*(actual : Int)) (n+1-(1+4*actual)) x
    else wordAt (terminalAt (b-4*(actual : Int)-(a+4*(actual : Int))+1).toNat (n+1-(1+4*actual))).2.2
      (x-(a+4*(actual : Int))+1))
  rw [cycles]
  change innerAtCycle left right n c = (if (a+4*(c : Int))+8 ≤ b-4*(c : Int) then
    innerPhaseRead (a+4*(c : Int)) (b-4*(c : Int)) (n+1-(1+4*c)) x
    else wordAt (terminalAt ((b-4*(c : Int))-(a+4*(c : Int))+1).toNat (n+1-(1+4*c))).2.2
      (x-(a+4*(c : Int))+1))
  rw [start,stop,age,show x+r-(x+l)+1 = r-l+1 by omega,show x-(x+l)+1 = 1-l by omega]
  simp only [innerAtCycle,innerPhaseRead_shift]
  change (if l+8 ≤ r then _ else _) = (if x+l+8 ≤ x+r then _ else _)
  by_cases wide : l+8 ≤ r
  · rw [if_pos wide,if_pos (by omega : x+l+8 ≤ x+r)]
  · rw [if_neg wide,if_neg (by omega : ¬ x+l+8 ≤ x+r)]

private theorem innerPhaseRead_outside (a b : Int) (phase : Nat) (ordered : a ≤ b) (outside : 0 < a-1 ∨ b+1 < 0) :
    innerPhaseRead a b phase 0 = false := by
  match phase with
  | 0 | 1 | 2 | n+3 =>
    exact decide_eq_false (by omega)

private theorem innerTerminal_outside (a b : Int) (t : Nat) (short : b < a+8) (outside : 0 < a-1 ∨ b+1 < 0) :
    wordAt (terminalAt (b-a+1).toNat t).2.2 (1-a) = false := by
  by_cases empty : b < a
  · have zero : (b-a+1).toNat = 0 := by omega
    rw [zero]
    by_cases early : t < 7 <;> simp [terminalAt,early,terminalTrace,wordAt]
  · let width : Fin 9 := ⟨(b-a+1).toNat,by omega⟩
    have atEnd : a+(width.val : Int)-1 = b := by dsimp [width]; omega
    have moved := congrArg (fun band : InnerRows => band.2 0) (terminalAt_exact life (.inl rfl) a width t)
    rw [atEnd] at moved
    have off := (inner_support_replay life (.inl rfl) _ _ _ (inner_interval_supported a b) t).2 0 outside
    simpa only [wordBand,Int.zero_sub,show -a+1 = 1-a by omega,off,width] using moved

set_option maxHeartbeats 800000 in
/-- At terminal time seven the second line is already empty. -/
theorem readRun_margin_six (lo hi : Int) (t : Nat) (x : Int) (lit : readRun lo hi t x = true) :
    lo+(t : Int)-6 ≤ x ∧ x ≤ hi-(t : Int)+6 := by
  let step := trailCheckpoint lo hi t
  by_cases wt : t = 0
  · simp [readRun,wt] at lit
  have live : step.trail x = true := by simpa only [readRun,if_neg wt] using lit
  have early : step.remain < 8 := by
    by_cases late : 8 ≤ step.remain
    · simp [TrailCheckpoint.trail,late] at live
    · omega
  have strict : step.remain < 7 := by
    by_cases last : step.remain = 7
    · have narrow : step.hi < step.lo+8 := by
        apply Int.not_le.mp
        intro wide
        have bound : step.remain < 4 := trailCheckpoint_wide lo hi t wide
        omega
      let width : Fin 9 := ⟨(step.hi-step.lo+1).toNat,by omega⟩
      have same : pairedInterval step.lo (step.lo+(width.val : Int)-1) = pairedInterval step.lo step.hi := by
        have interval : liveInterval step.lo (step.lo+(width.val : Int)-1) = liveInterval step.lo step.hi := by
          funext z
          apply Bool.eq_iff_iff.mpr
          simp only [liveInterval,decide_eq_true_eq,width]
          omega
        simp only [pairedInterval,interval]
      have projected (band : InnerRows) (time : Nat) :
          (iterate (innerTick life) time band).1 = iterate movingTick time band.1 := by
        induction time with
        | zero => rfl
        | succ n ih =>
          change movingTick (iterate (innerTick life) n band).1 = movingTick (iterate movingTick n band.1)
          rw [ih]
      have no := congrArg (fun band : InnerRows => band.1.2 x)
        (terminalAt_exact life (.inl rfl) step.lo width 7)
      change wordAt (terminalAt width.val 7).2.1 (x-step.lo+1) =
        (iterate (innerTick life) 7 (tripleInterval step.lo (step.lo+(width.val : Int)-1))).1.2 x at no
      rw [projected] at no
      change _ = (iterate movingTick 7 (pairedInterval step.lo (step.lo+(width.val : Int)-1))).2 x at no
      rw [same] at no
      simp only [terminalAt,show ¬ (7 : Nat) < 7 by decide,if_false,wordAt,Nat.zero_testBit,Bool.and_false] at no
      have litAt : (iterate movingTick 7 (pairedInterval step.lo step.hi)).2 x = true := by
        simpa only [TrailCheckpoint.trail,last,show ¬ 8 ≤ (7 : Nat) by decide,if_false] using live
      exact False.elim (Bool.false_ne_true (no.trans litAt))
    · omega
  have support : SupportedOn (pairedInterval step.lo step.hi) step.lo step.hi := by
    intro z outside
    simp [pairedInterval,liveInterval,show ¬ (step.lo ≤ z ∧ z ≤ step.hi) by omega]
  have within : step.lo ≤ x ∧ x ≤ step.hi := by
    apply Classical.byContradiction
    intro outside
    have blank := (replay_supported _ _ _ support step.remain x (by omega)).2
    simp [TrailCheckpoint.trail,show ¬ 8 ≤ step.remain by omega,blank] at live
  let cycles := min ((t-1)/4) ((hi-1-(lo+1)).toNat/8)
  have time : cycles ≤ (t-1)/4 := Nat.min_le_left ..
  change lo+1+4*(cycles : Int) ≤ x ∧ x ≤ hi-1-4*(cycles : Int) at within
  change t-(1+4*cycles) < 7 at strict
  omega

set_option maxRecDepth 2048 in
private theorem last_inner_within : ∀ (w : Fin 9) (i : Fin 10),
    wordAt (terminalAt w.val 6).2.2 (i.val : Int) = true → 1 ≤ i.val ∧ i.val ≤ w.val := by
  decide +kernel

/-- A live third-line read requires the same central live interval as a
second-line read. The last terminal phase is contained within the
checkpoint, including when shorter phases extend one column past it. -/
theorem readInnerRun_margin (lo hi : Int) (t : Nat) (x : Int) (lit : readInnerRun lo hi t x = true) :
    lo+(t : Int)-6 ≤ x ∧ x ≤ hi-(t : Int)+6 := by
  let step := trailCheckpoint lo hi t
  by_cases zero : t = 0
  · simp [readInnerRun,zero] at lit
  have alive : step.inner x = true := by simpa only [readInnerRun,if_neg zero] using lit
  have inside : step.lo-1 ≤ x ∧ x ≤ step.hi+1 := by
    apply Classical.byContradiction
    intro beyond
    have outside : 0 < (step.lo-x)-1 ∨ (step.hi-x)+1 < 0 := by omega
    have blank : step.inner x = false := by
      unfold TrailCheckpoint.inner
      split
      · rename_i wide
        rw [show step.lo = x+(step.lo-x) by omega,
          show step.hi = x+(step.hi-x) by omega,innerPhaseRead_shift]
        exact innerPhaseRead_outside _ _ _ (by omega) outside
      · rename_i narrow
        have sameWidth : step.hi-step.lo+1 = (step.hi-x)-(step.lo-x)+1 := by omega
        rw [sameWidth,show x-step.lo+1 = 1-(step.lo-x) by omega]
        exact innerTerminal_outside _ _ _ (by omega) outside
    rw [blank] at alive
    contradiction
  have early : step.remain < 7 := by
    by_cases wide : step.lo+8 ≤ step.hi
    · exact Nat.lt_trans (trailCheckpoint_wide lo hi t wide) (by decide)
    · apply Nat.lt_of_not_ge
      intro late
      simp only [TrailCheckpoint.inner,if_neg wide,terminalAt,if_neg (Nat.not_lt.mpr late),
        wordAt,Nat.zero_testBit,Bool.and_false] at alive
      contradiction
  let cycles := min ((t-1)/4) ((hi-1-(lo+1)).toNat/8)
  have time : cycles ≤ (t-1)/4 := Nat.min_le_left ..
  have remains : (step.remain : Int) = (t : Int)-(1+4*(cycles : Int)) := by
    change ((t-(1+4*cycles) : Nat) : Int) = _
    omega
  have ends : step.lo = lo+1+4*(cycles : Int) ∧ step.hi = hi-1-4*(cycles : Int) := ⟨rfl,rfl⟩
  by_cases last : step.remain = 6
  · have narrow : ¬ step.lo+8 ≤ step.hi := fun wide => by
      have bound := trailCheckpoint_wide lo hi t wide
      omega
    simp only [TrailCheckpoint.inner,if_neg narrow,last] at alive
    have place : 0 ≤ x-step.lo+1 ∧ x-step.lo+1 < 10 := by
      simp only [wordAt,Bool.and_eq_true,decide_eq_true_eq] at alive
      exact alive.1
    let i : Fin 10 := ⟨(x-step.lo+1).toNat,by omega⟩
    let w : Fin 9 := ⟨(step.hi-step.lo+1).toNat,by omega⟩
    have coord : (i.val : Int) = x-step.lo+1 := Int.toNat_of_nonneg place.1
    have bit : wordAt (terminalAt w.val 6).2.2 (i.val : Int) = true := by rw [coord]; exact alive
    have bounds := last_inner_within w i bit
    change 1 ≤ (x-step.lo+1).toNat ∧ (x-step.lo+1).toNat ≤ (step.hi-step.lo+1).toNat at bounds
    omega
  · omega

private theorem innerAtCycle_outside (left right n c : Nat) (outside : left < 4*c+1 ∨ right < 4*c+1) :
    innerAtCycle left right n c = false := by
  let a : Int := (4*c+2 : Nat)-left
  let b : Int := (right : Int)-(4*c+2 : Nat)
  have off : 0 < a-1 ∨ b+1 < 0 := by dsimp [a,b]; omega
  change (if a+8 ≤ b then innerPhaseRead a b (n-4*c) 0
    else wordAt (terminalAt (b-a+1).toNat (n-4*c)).2.2 (1-a)) = false
  split
  · exact innerPhaseRead_outside _ _ _ (by omega) off
  · exact innerTerminal_outside _ _ _ (by omega) off

private theorem innerPositive_far (left right n : Nat) (outside : left < 4*(n/4)-3 ∨ right < 4*(n/4)-3) :
    innerPositive left right n = false := by
  let k := n/4
  let space := (left+right-4)/8
  let c := min k space
  have timeBound : c ≤ k := Nat.min_le_left ..
  change innerAtCycle left right n c = false
  by_cases reached : k ≤ c+1
  · exact innerAtCycle_outside _ _ _ _ (by change left < 4*k-3 ∨ right < 4*k-3 at outside; omega)
  · have exhausted : c = space := Nat.min_eq_right (by omega)
    have remain : ¬ n-4*c < 7 := by dsimp [k] at *; omega
    have short : ¬ (((4*c+2 : Nat) : Int)-(left : Int))+8 ≤ (right : Int)-((4*c+2 : Nat) : Int) := by
      dsimp [space] at exhausted
      omega
    simp only [innerAtCycle,if_neg short,terminalAt,if_neg remain,wordAt,Nat.zero_testBit,Bool.and_false]

private theorem innerPositive_wide (left right n : Nat) (wide : 8*(n/4)+12 ≤ left+right) :
    innerPositive left right n =
      innerPhaseRead ((4*(n/4)+2 : Nat)- (left : Int)) ((right : Int)-(4*(n/4)+2 : Nat)) (n%4) 0 := by
  have many : n/4 ≤ (left+right-4)/8 := by omega
  have phase : n-4*(n/4) = n%4 := by omega
  simp only [innerPositive,Nat.min_eq_left many,innerAtCycle,phase]
  exact if_pos (by omega)

private theorem innerPositive_clip (left right n : Nat) (loL : 4*(n/4)-3 ≤ left) (loR : 4*(n/4)-3 ≤ right) :
    innerPositive left right n = innerPositive (min left (4*(n/4)+16)) (min right (4*(n/4)+16)) n := by
  let base := 4*(n/4)+2
  let cap := 4*(n/4)+16
  by_cases fit : left ≤ cap ∧ right ≤ cap
  · rw [Nat.min_eq_left fit.1,Nat.min_eq_left fit.2]
  · have wide : 8*(n/4)+12 ≤ left+right := by dsimp [cap] at *; omega
    have clippedWide : 8*(n/4)+12 ≤ min left cap+min right cap := by dsimp [cap] at *; omega
    rw [innerPositive_wide _ _ _ wide,innerPositive_wide _ _ _ clippedWide]
    change innerPhaseRead ((base : Int)-left) ((right : Int)-base) (n%4) 0 =
      innerPhaseRead ((base : Int)-(min left cap : Nat)) ((min right cap : Nat)-(base : Int)) (n%4) 0
    have greater : base+1 < cap := by dsimp [base,cap]; omega
    have phase : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
    rcases phase with h | h | h | h <;> rw [h] <;>
      apply Bool.eq_iff_iff.mpr <;> simp only [innerPhaseRead,liveInterval,endpointPair,Bool.or_eq_true,decide_eq_true_eq] <;> omega

/-- The third moving line depends only on distances near its current retreating endpoints. -/
def innerDistanceRead (left right : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    if left < 4*(n/4)-3 ∨ right < 4*(n/4)-3 then false
    else innerPositive (min left (4*(n/4)+16)) (min right (4*(n/4)+16)) n

theorem innerDistanceRead_exact (left right age : Nat) (lp : 0 < left) (rp : 0 < right) (x : Int) :
    innerDistanceRead left right age = readInnerDistances left right age x := by
  cases age with
  | zero => simp [innerDistanceRead,readInnerDistances,readInnerRun]
  | succ n =>
    rw [← innerPositive_exact left right n lp rp x]
    simp only [innerDistanceRead]
    split
    · exact (innerPositive_far _ _ _ (by assumption)).symm
    · exact (innerPositive_clip _ _ _ (by omega) (by omega)).symm

/-- Age-dependent distance thresholds. The list has at most twenty entries. -/
def innerThresholds : Nat → List Nat
  | 0 => []
  | n+1 =>
    let base := 4*(n/4)
    List.range' (base-3) (base+17-(base-3))

theorem innerThresholds_length (age : Nat) : (innerThresholds age).length ≤ 20 := by
  cases age <;> simp [innerThresholds] <;> omega

theorem innerDistanceRead_congr (age l r a b : Nat)
    (left : ∀ c ∈ innerThresholds age, c ≤ l ↔ c ≤ a)
    (right : ∀ c ∈ innerThresholds age, c ≤ r ↔ c ≤ b) :
    innerDistanceRead l r age = innerDistanceRead a b age := by
  cases age with
  | zero => rfl
  | succ n =>
    let lo := 4*(n/4)-3
    let hi := 4*(n/4)+16
    have member (t : Nat) (lower : lo ≤ t) (upper : t ≤ hi) : t ∈ innerThresholds (n+1) := by
      simp only [innerThresholds,List.mem_range'_1]
      dsimp [lo,hi] at *
      omega
    have lowL := left lo (member lo (by omega) (by dsimp [lo,hi]; omega))
    have lowR := right lo (member lo (by omega) (by dsimp [lo,hi]; omega))
    have same (i j : Nat) (nearI : lo ≤ i) (nearJ : lo ≤ j)
        (comp : ∀ c ∈ innerThresholds (n+1), c ≤ i ↔ c ≤ j) : min i hi = min j hi := by
      have capped (t : Nat) (lower : lo ≤ t) (upper : t ≤ hi) : t ≤ min i hi ↔ t ≤ min j hi := by
        simp only [Nat.le_min,upper,and_true]
        exact comp t (member t lower upper)
      apply Nat.le_antisymm
      · exact (capped (min i hi) (by dsimp [lo,hi] at *; omega) (Nat.min_le_right ..)).mp (Nat.le_refl _)
      · exact (capped (min j hi) (by dsimp [lo,hi] at *; omega) (Nat.min_le_right ..)).mpr (Nat.le_refl _)
    change (if l < lo ∨ r < lo then false else innerPositive (min l hi) (min r hi) n) =
      (if a < lo ∨ b < lo then false else innerPositive (min a hi) (min b hi) n)
    by_cases off : l < lo ∨ r < lo
    · rw [if_pos off,if_pos (by omega : a < lo ∨ b < lo)]
    · rw [if_neg off,if_neg (by omega : ¬(a < lo ∨ b < lo)),same l a (by omega) (by omega) left,
        same r b (by omega) (by omega) right]

private theorem phaseThree_terminal_center (l r : Fin 8) (lp : 0 < l.val) (rp : 0 < r.val) (short : l.val+r.val < 8) :
    wordAt (terminalAt (l.val+r.val+1) 3).2.2 (1+(l.val : Int)) = decide (l.val = 1 ∧ r.val = 1) := by
  decide +revert

/-- If the outer front has survived through age `4*k+2`, a live third-line read
at age `4*k+4` identifies both nearest holes exactly. -/
theorem innerDistanceRead_terminal (k left right : Nat) (lp : 4*k+2 < left) (rp : 4*k+2 < right) :
    innerDistanceRead left right (4*k+4) = decide (left = 4*k+3 ∧ right = 4*k+3) := by
  let n := 4*k+3
  have eqn : n+1 = 4*k+4 := by rfl
  have atCycle : n/4 = k := by dsimp [n]; omega
  have cap : k ≤ (left+right-4)/8 := by omega
  have remain : n-4*k = 3 := by dsimp [n]; omega
  have reads := innerDistanceRead_exact left right (n+1) (by omega) (by omega) 0
  rw [← eqn,reads,← innerPositive_exact left right n (by omega) (by omega) 0]
  simp only [innerPositive,atCycle,Nat.min_eq_left cap,innerAtCycle,remain]
  let l := left-(4*k+2)
  let r := right-(4*k+2)
  have lPos : 0 < l := by dsimp [l]; omega
  have rPos : 0 < r := by dsimp [r]; omega
  have eqL : ((4*k+2 : Nat) : Int)-(left : Int) = -(l : Int) := by dsimp [l]; omega
  have eqR : (right : Int)-((4*k+2 : Nat) : Int) = r := by dsimp [r]; omega
  rw [eqL,eqR]
  have compare : (l = 1 ∧ r = 1) ↔ (left = 4*k+3 ∧ right = 4*k+3) := by dsimp [l,r]; omega
  by_cases wide : 8 ≤ l+r
  · rw [if_pos (by omega : -(l : Int)+8 ≤ (r : Int))]
    have blank : innerPhaseRead (-(l : Int)) r 3 0 = false := decide_eq_false (by omega)
    rw [blank,decide_eq_false (fun hit => by have := compare.mpr hit; omega)]
  · rw [if_neg (by omega : ¬ -(l : Int)+8 ≤ (r : Int))]
    have width : ((r : Int)-(-(l : Int))+1).toNat = l+r+1 := by omega
    rw [width,show 1-(-(l : Int)) = 1+(l : Int) by omega]
    have short : l+r < 8 := Nat.lt_of_not_ge wide
    have table := phaseThree_terminal_center ⟨l,by omega⟩ ⟨r,by omega⟩ lPos rPos short
    change wordAt (terminalAt (l+r+1) 3).2.2 (1+(l : Int)) = decide (l = 1 ∧ r = 1) at table
    rw [table]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using compare)

end CVLab.PeriodicColumns
