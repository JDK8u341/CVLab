import CVLab.PeriodicFifthMemory

namespace CVLab.PeriodicColumns

private abbrev PhaseOffset := Fin 9

private def offsetValue (o : PhaseOffset) : Int := (o.val : Int)-5

private def offset (d : Int) (lo : -5 ≤ d := by decide) (hi : d ≤ 3 := by decide) :
    PhaseOffset :=
  ⟨(d+5).toNat,by omega⟩

/-- A row consists of an optional central interval and a list of symmetric
positions measured inward from its two anchors. -/
private structure PhaseRow where
  middle : Option PhaseOffset := none
  tips : List PhaseOffset := []

private def PhaseRow.read (row : PhaseRow) (left right : Int) : Bool :=
  (row.middle.any fun o => decide (offsetValue o ≤ left ∧ offsetValue o ≤ right)) ||
  row.tips.any fun o => decide (left = offsetValue o ∨ right = offsetValue o)

private def span (d : PhaseOffset) : PhaseRow := ⟨some d,[]⟩

private def tips (locations : List PhaseOffset) : PhaseRow := ⟨none,locations⟩

private structure PhaseBand where
  front : PhaseRow
  second : PhaseRow
  third : PhaseRow
  fourth : PhaseRow
  fifth : PhaseRow

private def PhaseBand.column (band : PhaseBand) (left right : Int) : FifthColumn :=
  ⟨band.front.read left right,band.second.read left right,band.third.read left right,
    band.fourth.read left right,band.fifth.read left right⟩

private def PhaseBand.decode (band : PhaseBand) (a b : Int) : FifthRows :=
  let row (r : PhaseRow) := fun x => r.read (x-a) (b-x)
  ((((row band.front,row band.second),row band.third),row band.fourth),row band.fifth)

private def fifthPhaseRow (high : Bool) (stage : Fin 3) (phase : Fin 4) : PhaseRow :=
  let outer := [offset (-5),offset (-4)]
  let top := stage.val = 0
  if high then
    match phase.val with
    | 0 => if top then tips []
        else ⟨some (offset (-1)),if stage.val = 1 then outer else []⟩
    | 1 => ⟨some (offset 1),if top then [] else
        offset (-1) :: (if stage.val = 1 then outer else [])⟩
    | 2 => span (if top then offset 0 else offset (-1))
    | _ => ⟨some (offset 2),if top then [offset (-1)] else []⟩
  else
    match phase.val with
    | 0 => tips (if top then [] else outer)
    | 1 => ⟨some (offset 1),if top then [] else outer⟩
    | 2 => span (offset 0)
    | _ => tips [offset (-1)]

private def fifthPhaseBand (high : Bool) (stage : Fin 3) (phase : Fin 4) : PhaseBand :=
  let last := fifthPhaseRow high stage phase
  match phase.val with
  | 0 =>
    let active := span (offset 0)
    ⟨active,active,active,tips (if stage.val = 0 then [] else [offset (-4)]),last⟩
  | 1 => ⟨span (offset 1),tips [offset 0],tips [offset (-1)],tips [offset 0],last⟩
  | 2 => ⟨span (offset 2),span (offset 1),span (offset 0),tips [offset 0,offset (-1)],last⟩
  | _ => ⟨span (offset 3),tips [offset 1],tips [offset 0],tips [offset (-1)],last⟩

private def nextStage (stage : Fin 3) : Fin 3 :=
  ⟨min 2 (stage.val+1),by have := Nat.min_le_left 2 (stage.val+1); omega⟩

private def nextBand (high : Bool) (stage : Fin 3) (phase : Fin 4) : PhaseBand :=
  if h : phase.val+1 < 4 then fifthPhaseBand high stage ⟨phase.val+1,h⟩
  else fifthPhaseBand high (nextStage stage) 0

private def nextShift (phase : Fin 4) : Int := if phase.val+1 < 4 then 0 else 4

private def PhaseStep (high : Bool) (stage : Fin 3) (phase : Fin 4) (left right : Int) : Prop :=
  let old := fifthPhaseBand high stage phase
  let new := nextBand high stage phase
  let shift := nextShift phase
  FifthColumn.next (planarRule high) (old.column (left-1) (right+1))
    (old.column left right) (old.column (left+1) (right-1)) =
    new.column (left-shift) (right-shift)

private instance phaseStepDecidable (high : Bool) (stage : Fin 3) (phase : Fin 4)
    (l r : Int) : Decidable (PhaseStep high stage phase l r) := by
  unfold PhaseStep
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem phaseStep_certificate (high : Bool) (stage : Fin 3) (phase : Fin 4) :
    ∀ k : Fin 17, PhaseStep high stage phase ((k.val : Int)-8) 8 ∧
      PhaseStep high stage phase 8 ((k.val : Int)-8) := by
  revert stage phase
  cases high <;> decide +kernel

private def phaseClip (n : Int) : Int := max (-8) (min 8 n)

private theorem phaseClip_compare (n d : Int) (dl : -4 ≤ d) (dh : d ≤ 1)
    (o : PhaseOffset) :
    (offsetValue o ≤ n+d ↔ offsetValue o ≤ phaseClip n+d) ∧
      (n+d = offsetValue o ↔ phaseClip n+d = offsetValue o) := by
  have low : -5 ≤ offsetValue o := by unfold offsetValue; omega
  have high : offsetValue o ≤ 3 := by unfold offsetValue; have := o.isLt; omega
  by_cases below : n < -8
  · have eq : phaseClip n = -8 := by unfold phaseClip; omega
    rw [eq]
    omega
  · by_cases above : 8 < n
    · have eq : phaseClip n = 8 := by unfold phaseClip; omega
      rw [eq]
      omega
    · have eq : phaseClip n = n := by unfold phaseClip; omega
      simp only [eq,iff_self,and_self]

private theorem PhaseRow.clip_read (row : PhaseRow) (l r dl dr : Int)
    (leftLo : -4 ≤ dl) (leftHi : dl ≤ 1) (rightLo : -4 ≤ dr) (rightHi : dr ≤ 1) :
    row.read (l+dl) (r+dr) = row.read (phaseClip l+dl) (phaseClip r+dr) := by
  obtain ⟨mid,edges⟩ := row
  unfold PhaseRow.read
  congr 1
  · cases mid with
    | none => rfl
    | some o =>
      simp only [Option.any]
      simp only [(phaseClip_compare l dl leftLo leftHi o).1,(phaseClip_compare r dr rightLo rightHi o).1]
  · induction edges with
    | nil => rfl
    | cons o rest ih =>
      simp only [List.any_cons,ih]
      simp only [(phaseClip_compare l dl leftLo leftHi o).2,(phaseClip_compare r dr rightLo rightHi o).2]

private theorem PhaseBand.clip_column (band : PhaseBand) (l r dl dr : Int)
    (leftLo : -4 ≤ dl) (leftHi : dl ≤ 1) (rightLo : -4 ≤ dr) (rightHi : dr ≤ 1) :
    band.column (l+dl) (r+dr) = band.column (phaseClip l+dl) (phaseClip r+dr) := by
  simp only [PhaseBand.column, PhaseRow.clip_read _ l r dl dr leftLo leftHi rightLo rightHi]

private theorem phaseStep_wide (high : Bool) (stage : Fin 3) (phase : Fin 4)
    (l r : Int) (gap : 16 ≤ l+r) : PhaseStep high stage phase l r := by
  have cover (n : Int) : ∃ i : Fin 17, phaseClip n = (i.val : Int)-8 := by
    have bound : -8 ≤ phaseClip n ∧ phaseClip n ≤ 8 := by unfold phaseClip; omega
    let i : Fin 17 := ⟨(phaseClip n+8).toNat,by omega⟩
    exact ⟨i,by dsimp [i]; omega⟩
  have clipFull (n : Int) (far : 8 ≤ n) : phaseClip n = 8 := by unfold phaseClip; omega
  have cert : PhaseStep high stage phase (phaseClip l) (phaseClip r) := by
    by_cases left : 8 ≤ l
    · obtain ⟨i,eq⟩ := cover r
      rw [clipFull l left,eq]
      exact (phaseStep_certificate high stage phase i).2
    · obtain ⟨i,eq⟩ := cover l
      rw [clipFull r (by omega),eq]
      exact (phaseStep_certificate high stage phase i).1
  have lo : -4 ≤ -nextShift phase := by unfold nextShift; split <;> omega
  have hi : -nextShift phase ≤ 1 := by unfold nextShift; split <;> omega
  let old := fifthPhaseBand high stage phase
  let new := nextBand high stage phase
  let d := -nextShift phase
  change FifthColumn.next (planarRule high) (old.column (l+(-1)) (r+1))
    (old.column l r) (old.column (l+1) (r+(-1))) = new.column (l+d) (r+d)
  rw [old.clip_column l r (-1) 1 (by decide) (by decide) (by decide) (by decide),
    old.clip_column l r 1 (-1) (by decide) (by decide) (by decide) (by decide),
    new.clip_column l r d d lo hi lo hi]
  have center := old.clip_column l r 0 0 (by decide) (by decide) (by decide) (by decide)
  simp only [Int.add_zero] at center
  rw [center]
  exact cert

private theorem fifthRows_ext {s t : FifthRows} (agree : ∀ x, s.column x = t.column x) : s = t :=
  Prod.ext (Prod.ext (Prod.ext
    (Prod.ext (funext fun x => congrArg FifthColumn.front (agree x))
      (funext fun x => congrArg FifthColumn.second (agree x)))
    (funext fun x => congrArg FifthColumn.third (agree x)))
    (funext fun x => congrArg FifthColumn.fourth (agree x)))
    (funext fun x => congrArg FifthColumn.fifth (agree x))

private theorem fifthPhase_tick (high : Bool) (stage : Fin 3) (phase : Fin 4)
    (a b : Int) (wide : a+16 ≤ b) :
    fifthTick (planarRule high) ((fifthPhaseBand high stage phase).decode a b) =
      (nextBand high stage phase).decode (a+nextShift phase) (b-nextShift phase) := by
  apply fifthRows_ext
  intro x
  rw [fifthTick_column]
  simp only [PhaseBand.decode,FifthRows.column]
  have lm : x-1-a = x-a-1 := by omega
  have rm : b-(x-1) = b-x+1 := by omega
  have lp : x+1-a = x-a+1 := by omega
  have rp : b-(x+1) = b-x-1 := by omega
  have lo : x-(a+nextShift phase) = x-a-nextShift phase := by omega
  have hi : b-nextShift phase-x = b-x-nextShift phase := by omega
  rw [lm,rm,lp,rp,lo,hi]
  exact phaseStep_wide high stage phase (x-a) (b-x) (by omega)

private def stageAt (steps : Nat) : Fin 3 :=
  ⟨min 2 (steps/4),by have := Nat.min_le_left 2 (steps/4); omega⟩

private def phaseAt (steps : Nat) : Fin 4 := ⟨steps%4,by omega⟩

private def phaseAnchor (steps : Nat) : Int := 4*((steps/4 : Nat) : Int)

private theorem phase_clock (high : Bool) (n : Nat) (a b : Int) :
    (nextBand high (stageAt n) (phaseAt n)).decode
        (a+phaseAnchor n+nextShift (phaseAt n)) (b-phaseAnchor n-nextShift (phaseAt n)) =
      (fifthPhaseBand high (stageAt (n+1)) (phaseAt (n+1))).decode
        (a+phaseAnchor (n+1)) (b-phaseAnchor (n+1)) := by
  by_cases step : (phaseAt n).val+1 < 4
  · have mod : n%4+1 < 4 := step
    have cycle : (n+1)/4 = n/4 := by omega
    have sameStage : stageAt (n+1) = stageAt n := by apply Fin.ext; simp [stageAt,cycle]
    have samePhase : phaseAt (n+1) = ⟨(phaseAt n).val+1,step⟩ := by
      apply Fin.ext
      change (n+1)%4 = n%4+1
      omega
    simp [nextBand,nextShift,step,sameStage,samePhase,phaseAnchor,cycle]
  · have mod : ¬ n%4+1 < 4 := step
    have cycle : (n+1)/4 = n/4+1 := by omega
    have sameStage : stageAt (n+1) = nextStage (stageAt n) := by
      apply Fin.ext
      change min 2 ((n+1)/4) = min 2 (min 2 (n/4)+1)
      rw [cycle]
      omega
    have samePhase : phaseAt (n+1) = 0 := by
      apply Fin.ext
      change (n+1)%4 = 0
      omega
    have advance : phaseAnchor (n+1) = phaseAnchor n+4 := by
      simp only [phaseAnchor,cycle,Int.natCast_add,Int.natCast_one]
      omega
    simp only [nextBand,nextShift,dif_neg step,if_neg step,sameStage,samePhase,advance]
    rw [Int.add_assoc,Int.sub_sub]

private theorem phase_first (high : Bool) (a b : Int) :
    fifthReplay (planarRule high) (liveInterval (a-1) (b+1)) 1 =
      (fifthPhaseBand high (stageAt 0) (phaseAt 0)).decode a b := by
  have supported : planarRule high = life ∨ planarRule high = highLife := by
    cases high
    · exact .inl rfl
    · exact .inr rfl
  have eroded : rowErode (liveInterval (a-1) (b+1)) = liveInterval a b := by
    rw [erode_interval,show a-1+1 = a by omega,show b+1-1 = b by omega]
  apply fifthRows_ext
  intro x
  have one := (runFifthAfterOne_exact (planarRule high) supported (liveInterval (a-1) (b+1)) 0 x).symm
  have erodeAt : ((fifthReplay (planarRule high) (liveInterval (a-1) (b+1)) 1).column x) =
      FifthColumn.eroded (liveInterval a b x) := by
    simpa [runFifthCone,runColumnCone,eroded] using one
  rw [erodeAt]
  have test : liveInterval a b x = decide (0 ≤ x-a ∧ 0 ≤ b-x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [liveInterval,decide_eq_true_eq]
    omega
  rw [test]
  have zeroOffset : offsetValue (offset 0) = 0 := rfl
  cases high <;>
    simp [FifthColumn.eroded,FifthRows.column,PhaseBand.decode,PhaseRow.read,fifthPhaseBand,fifthPhaseRow,
      stageAt,phaseAt,span,tips,zeroOffset]

private theorem phase_replay (high : Bool) (a b : Int) (n : Nat)
    (wide : a+16+2*phaseAnchor n ≤ b) :
    fifthReplay (planarRule high) (liveInterval (a-1) (b+1)) (n+1) =
      (fifthPhaseBand high (stageAt n) (phaseAt n)).decode (a+phaseAnchor n) (b-phaseAnchor n) := by
  induction n with
  | zero =>
    have zero : phaseAnchor 0 = 0 := rfl
    simpa only [zero,Int.add_zero,Int.sub_zero] using phase_first high a b
  | succ n ih =>
    have monotone : phaseAnchor n ≤ phaseAnchor (n+1) := by unfold phaseAnchor; omega
    have near : a+16+2*phaseAnchor n ≤ b := by omega
    change fifthTick (planarRule high)
      (fifthReplay (planarRule high) (liveInterval (a-1) (b+1)) (n+1)) = _
    rw [ih near,fifthPhase_tick high (stageAt n) (phaseAt n) _ _ (by omega),phase_clock]

/-- Read the fifth row directly while the current pair of anchors remains
far enough apart. The anchors are computed from the initial interval and age. -/
def readFifthWide (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Option Bool :=
  let steps := t-1
  let left := lo+1+phaseAnchor steps
  let right := hi-1-phaseAnchor steps
  if 0 < t ∧ left+16 ≤ right then
    some ((fifthPhaseBand high (stageAt steps) (phaseAt steps)).fifth.read (x-left) (right-x))
  else none

theorem readFifthWide_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int) (bit : Bool)
    (success : readFifthWide high lo hi t x = some bit) :
    bit = (fifthReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  dsimp only [readFifthWide] at success
  split at success
  · rename_i ready
    have old : t-1+1 = t := by omega
    have seedLeft : lo+1-1 = lo := by omega
    have seedRight : hi-1+1 = hi := by omega
    have exactAt := phase_replay high (lo+1) (hi-1) (t-1) (by omega)
    rw [seedLeft,seedRight,old] at exactAt
    exact (Option.some.inj success).symm.trans (congrArg (fun b : FifthRows => b.2 x) exactAt).symm
  · contradiction

/-- At the same phase-zero anchors, all cycles after the second have
identical five-row states. Thus a late query can use a shorter isolated
seed, with its clock reduced by exactly the skipped distance. -/
theorem fifthReplay_trim (high : Bool) (lo hi : Int) (cycles t : Nat)
    (wide : lo+18+8*(cycles : Int) ≤ hi) (reached : 4*cycles+1 ≤ t) :
    let skipped := 4*(cycles-min 2 cycles)
    fifthReplay (planarRule high) (liveInterval lo hi) t =
      fifthReplay (planarRule high) (liveInterval (lo+skipped) (hi-skipped)) (t-skipped) := by
  let keep := min 2 cycles
  let skipped := 4*(cycles-keep)
  let tail := t-(4*cycles+1)
  let rule := planarRule high
  have keepLe : keep ≤ cycles := Nat.min_le_right ..
  have cap : min 2 keep = keep := by dsimp [keep]; omega
  have distance : (skipped : Int)+4*(keep : Int) = 4*(cycles : Int) := by dsimp [skipped]; omega
  have bigGap : lo+1+16+2*phaseAnchor (4*cycles) ≤ hi-1 := by
    simp [phaseAnchor]
    omega
  have smallGap : lo+(skipped : Int)+1+16+2*phaseAnchor (4*keep) ≤ hi-skipped-1 := by
    simp [phaseAnchor]
    omega
  have old := phase_replay high (lo+1) (hi-1) (4*cycles) bigGap
  have shorter := phase_replay high (lo+(skipped : Int)+1) (hi-skipped-1) (4*keep) smallGap
  have reset (n : Nat) : phaseAt (4*n) = 0 := by
    apply Fin.ext
    simp [phaseAt]
  have sameStage : stageAt (4*cycles) = stageAt (4*keep) := by
    apply Fin.ext
    simpa [stageAt] using cap.symm
  have sameLeft : lo+1+phaseAnchor (4*cycles) = lo+skipped+1+phaseAnchor (4*keep) := by
    simp [phaseAnchor]
    omega
  have sameRight : hi-1-phaseAnchor (4*cycles) = hi-skipped-1-phaseAnchor (4*keep) := by
    simp [phaseAnchor]
    omega
  rw [show lo+1-1 = lo by omega,show hi-1+1 = hi by omega,
    reset,sameStage,sameLeft,sameRight] at old
  rw [show lo+skipped+1-1 = lo+(skipped : Int) by omega,
    show hi-skipped-1+1 = hi-(skipped : Int) by omega,reset] at shorter
  have agree := old.trans shorter.symm
  have oldClock : t = (4*cycles+1)+tail := by dsimp [tail]; omega
  have newClock : t-skipped = (4*keep+1)+tail := by dsimp [tail,skipped]; omega
  change fifthReplay rule (liveInterval lo hi) t =
    fifthReplay rule (liveInterval (lo+skipped) (hi-skipped)) (t-skipped)
  simp only [fifthReplay] at agree ⊢
  rw [newClock]
  conv =>
    lhs
    rw [oldClock]
  rw [iterate_split (fifthTick rule) (4*cycles+1) tail,iterate_split (fifthTick rule) (4*keep+1) tail]
  exact congrArg (iterate (fifthTick rule) tail) agree

/-- Compare a live interval with an isolated copy after its port values
have ceased to affect its readout. -/
theorem fifthRun_late_isolate (row : Int → Bool) (high : Bool) (a : Int) (width t : Nat)
    (i : Fin width) (live : ∀ x, a ≤ x → x < a+width → row x = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (late : fifthPortsSettled width ≤ t) :
    (fifthReplay (planarRule high) row t).2 (a+i.val) =
      (fifthReplay (planarRule high) (liveInterval a (a+(width : Int)-1)) t).2 (a+i.val) := by
  let isolated := liveInterval a (a+(width : Int)-1)
  have on (x : Int) (lo : a ≤ x) (hi : x < a+width) : isolated x = true :=
    decide_eq_true ⟨lo,by omega⟩
  have offLeft : isolated (a-1) = false := decide_eq_false fun h => by omega
  have offRight : isolated (a+width) = false := decide_eq_false fun h => by omega
  have original := FifthRunProgram.read_exact row high a width t i live left right
  have separate := FifthRunProgram.read_exact isolated high a width t i on offLeft offRight
  have originalQuiet := (FifthRunProgram.ofSeed row a width).read_forget high t i late
  have separateQuiet := (FifthRunProgram.ofSeed isolated a width).read_forget high t i late
  exact original.symm.trans (originalQuiet.trans (separateQuiet.symm.trans separate))

end CVLab.PeriodicColumns
