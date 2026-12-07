import CVLab.PeriodicThirdBand

namespace CVLab.PeriodicColumns

def tripleInterval (a b : Int) : InnerRows :=
  (pairedInterval a b,liveInterval a b)

private theorem inner_phase_one (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (wide : a+8 ≤ b) :
    innerStep rule (liveInterval a b) (liveInterval a b) (liveInterval a b) =
      endpointPair (a-1) (b+1) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,life,highLife,bit,liveInterval,endpointPair,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] <;>
    (repeat' first | omega | split)

private theorem inner_phase_two (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (wide : a+8 ≤ b) :
    innerStep rule (liveInterval (a+1) (b-1)) (endpointPair a b) (endpointPair (a-1) (b+1)) =
      liveInterval a b := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,life,highLife,bit,liveInterval,endpointPair,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] <;>
    (repeat' first | omega | split)

private theorem inner_phase_three (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (wide : a+8 ≤ b) :
    innerStep rule (liveInterval (a+2) (b-2)) (liveInterval (a+1) (b-1)) (liveInterval a b) =
      endpointPair a b := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rcases supported with rfl | rfl <;>
    simp only [innerStep,innerCount,life,highLife,bit,liveInterval,endpointPair,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] <;>
    (repeat' first | omega | split)

private theorem inner_phase_four (rule : Rule) (supported : rule = life ∨ rule = highLife)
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

/-- Exact third-line read of one isolated live run. Only endpoint
arithmetic and a fixed-size terminal trace are needed. -/
def readInnerRun (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  if t = 0 then false else
    let a := lo+1
    let b := hi-1
    let cycles := min ((t-1)/4) ((b-a).toNat/8)
    let remain := t-(1+4*cycles)
    let l := a+4*(cycles : Int)
    let r := b-4*(cycles : Int)
    if l+8 ≤ r then innerPhaseRead l r remain x
    else wordAt (terminalAt (r-l+1).toNat remain).2.2 (x-l+1)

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

end CVLab.PeriodicColumns
