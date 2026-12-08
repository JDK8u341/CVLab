import CVLab.PeriodicFifthMemory
import CVLab.PeriodicNinthBand

namespace CVLab.PeriodicColumns

private abbrev PhaseOffset := Fin 14

private def offsetValue (o : PhaseOffset) : Int := (o.val : Int)-10

private def offset (d : Int) (lo : -10 ≤ d := by decide) (hi : d ≤ 3 := by decide) :
    PhaseOffset :=
  ⟨(d+10).toNat,by omega⟩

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

private def nextStage {cap : Nat} (stage : Fin (cap+1)) : Fin (cap+1) :=
  ⟨min cap (stage.val+1),by have := Nat.min_le_left cap (stage.val+1); omega⟩

private def nextPhaseShape {cap : Nat} (table : Fin (cap+1) → Fin 4 → α)
    (stage : Fin (cap+1)) (phase : Fin 4) : α :=
  if h : phase.val+1 < 4 then table stage ⟨phase.val+1,h⟩
  else table (nextStage stage) 0

private def nextBand (high : Bool) (stage : Fin 3) (phase : Fin 4) : PhaseBand :=
  nextPhaseShape (fifthPhaseBand high) stage phase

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
    ∀ k : Fin 21, PhaseStep high stage phase ((k.val : Int)-12) 8 ∧
      PhaseStep high stage phase 8 ((k.val : Int)-12) := by
  revert stage phase
  cases high <;> decide +kernel

private def phaseClip (n : Int) : Int := max (-12) (min 8 n)

private theorem phaseClip_compare (n d : Int) (dl : -4 ≤ d) (dh : d ≤ 1)
    (o : PhaseOffset) :
    (offsetValue o ≤ n+d ↔ offsetValue o ≤ phaseClip n+d) ∧
      (n+d = offsetValue o ↔ phaseClip n+d = offsetValue o) := by
  have low : -10 ≤ offsetValue o := by unfold offsetValue; omega
  have high : offsetValue o ≤ 3 := by unfold offsetValue; have := o.isLt; omega
  by_cases below : n < -12
  · have eq : phaseClip n = -12 := by unfold phaseClip; omega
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

private theorem wide_step (step : α → α → α → α) (old new : Int → Int → α)
    (l r shift : Int) (gap : 16 ≤ l+r) (shiftLo : 0 ≤ shift) (shiftHi : shift ≤ 4)
    (oldClip : ∀ l r dl dr : Int, -4 ≤ dl → dl ≤ 1 → -4 ≤ dr → dr ≤ 1 →
      old (l+dl) (r+dr) = old (phaseClip l+dl) (phaseClip r+dr))
    (newClip : ∀ l r dl dr : Int, -4 ≤ dl → dl ≤ 1 → -4 ≤ dr → dr ≤ 1 →
      new (l+dl) (r+dr) = new (phaseClip l+dl) (phaseClip r+dr))
    (localStep : ∀ k : Fin 21, let i := (k.val : Int)-12;
      (step (old (i-1) 9) (old i 8) (old (i+1) 7) = new (i-shift) (8-shift)) ∧
      (step (old 7 (i+1)) (old 8 i) (old 9 (i-1)) = new (8-shift) (i-shift))) :
    step (old (l-1) (r+1)) (old l r) (old (l+1) (r-1)) = new (l-shift) (r-shift) := by
  have cover (n : Int) : ∃ i : Fin 21, phaseClip n = (i.val : Int)-12 := by
    have bound : -12 ≤ phaseClip n ∧ phaseClip n ≤ 8 := by unfold phaseClip; omega
    let i : Fin 21 := ⟨(phaseClip n+12).toNat,by omega⟩
    exact ⟨i,by dsimp [i]; omega⟩
  have clipFull (n : Int) (far : 8 ≤ n) : phaseClip n = 8 := by unfold phaseClip; omega
  let L := phaseClip l
  let R := phaseClip r
  have cert : step (old (L-1) (R+1)) (old L R) (old (L+1) (R-1)) =
      new (L-shift) (R-shift) := by
    dsimp only [L,R]
    by_cases left : 8 ≤ l
    · obtain ⟨i,eq⟩ := cover r
      rw [clipFull l left,eq]
      exact (localStep i).2
    · obtain ⟨i,eq⟩ := cover l
      rw [clipFull r (by omega),eq]
      exact (localStep i).1
  simp only [Int.sub_eq_add_neg] at cert ⊢
  rw [oldClip l r (-1) 1 (by decide) (by decide) (by decide) (by decide),
    oldClip l r 1 (-1) (by decide) (by decide) (by decide) (by decide),
    newClip l r (-shift) (-shift) (by omega) (by omega) (by omega) (by omega)]
  have center := oldClip l r 0 0 (by decide) (by decide) (by decide) (by decide)
  simp only [Int.add_zero] at center
  rw [center]
  exact cert

private theorem phaseStep_wide (high : Bool) (stage : Fin 3) (phase : Fin 4)
    (l r : Int) (gap : 16 ≤ l+r) : PhaseStep high stage phase l r :=
  wide_step (FifthColumn.next (planarRule high)) (fifthPhaseBand high stage phase).column
    (nextBand high stage phase).column l r (nextShift phase) gap
    (by unfold nextShift; split <;> omega) (by unfold nextShift; split <;> omega)
    (PhaseBand.clip_column _) (PhaseBand.clip_column _) (phaseStep_certificate high stage phase)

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

private def stageAt (steps : Nat) (cap : Nat := 2) : Fin (cap+1) :=
  ⟨min cap (steps/4),by have := Nat.min_le_left cap (steps/4); omega⟩

private def phaseAt (steps : Nat) : Fin 4 := ⟨steps%4,by omega⟩

private def phaseAnchor (steps : Nat) : Int := 4*((steps/4 : Nat) : Int)

private theorem phase_clock_shape {cap : Nat} (table : Fin (cap+1) → Fin 4 → α) (decode : α → Int → Int → β)
    (n : Nat) (a b : Int) :
    decode (nextPhaseShape table (stageAt n cap) (phaseAt n))
        (a+phaseAnchor n+nextShift (phaseAt n)) (b-phaseAnchor n-nextShift (phaseAt n)) =
      decode (table (stageAt (n+1) cap) (phaseAt (n+1)))
        (a+phaseAnchor (n+1)) (b-phaseAnchor (n+1)) := by
  by_cases step : (phaseAt n).val+1 < 4
  · have mod : n%4+1 < 4 := step
    have cycle : (n+1)/4 = n/4 := by omega
    have sameStage : stageAt (n+1) cap = stageAt n cap := by apply Fin.ext; simp [stageAt,cycle]
    have samePhase : phaseAt (n+1) = ⟨(phaseAt n).val+1,step⟩ := by
      apply Fin.ext
      change (n+1)%4 = n%4+1
      omega
    simp [nextPhaseShape,nextShift,step,sameStage,samePhase,phaseAnchor,cycle]
  · have mod : ¬ n%4+1 < 4 := step
    have cycle : (n+1)/4 = n/4+1 := by omega
    have sameStage : stageAt (n+1) cap = nextStage (stageAt n cap) := by
      apply Fin.ext
      change min cap ((n+1)/4) = min cap (min cap (n/4)+1)
      rw [cycle]
      omega
    have samePhase : phaseAt (n+1) = 0 := by
      apply Fin.ext
      change (n+1)%4 = 0
      omega
    have advance : phaseAnchor (n+1) = phaseAnchor n+4 := by
      simp only [phaseAnchor,cycle,Int.natCast_add,Int.natCast_one]
      omega
    simp only [nextPhaseShape,nextShift,dif_neg step,if_neg step,sameStage,samePhase,advance]
    rw [Int.add_assoc,Int.sub_sub]

private theorem phase_clock (high : Bool) (n : Nat) (a b : Int) :
    (nextBand high (stageAt n) (phaseAt n)).decode
        (a+phaseAnchor n+nextShift (phaseAt n)) (b-phaseAnchor n-nextShift (phaseAt n)) =
      (fifthPhaseBand high (stageAt (n+1)) (phaseAt (n+1))).decode
        (a+phaseAnchor (n+1)) (b-phaseAnchor (n+1)) :=
  phase_clock_shape (fifthPhaseBand high) PhaseBand.decode n a b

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

private theorem fifthPhaseRow_offsets (high : Bool) (stage : Fin 3) (phase : Fin 4) :
    let row := fifthPhaseRow high stage phase
    row.middle.all (fun o => decide (-5 ≤ offsetValue o)) = true ∧
      row.tips.all (fun o => decide (-5 ≤ offsetValue o)) = true := by
  revert high stage phase
  decide +kernel

private theorem PhaseRow.support (row : PhaseRow) (floor a b x : Int) (edge : floor ≤ -3)
    (bounds : row.middle.all (fun o => decide (floor ≤ offsetValue o)) = true ∧
      row.tips.all (fun o => decide (floor ≤ offsetValue o)) = true)
    (wide : a ≤ b) (lit : row.read (x-a) (b-x) = true) :
    a+floor ≤ x ∧ x ≤ b-floor := by
  change (_ || _) = true at lit
  simp only [Bool.or_eq_true] at lit
  rcases lit with middle | tip
  · change row.middle.any _ = true at middle
    cases h : row.middle with
    | none => simp [h] at middle
    | some o =>
      rw [h] at middle
      have minOffset := bounds.1
      rw [h] at minOffset
      simp only [Option.any_some, Option.all_some, decide_eq_true_eq] at middle minOffset
      omega
  · change row.tips.any _ = true at tip
    obtain ⟨o, member, yes⟩ := List.any_eq_true.mp tip
    have low := List.all_eq_true.mp bounds.2 o member
    simp only [decide_eq_true_eq] at low yes
    have upper : offsetValue o ≤ 3 := by have := o.isLt; unfold offsetValue; omega
    rcases yes with l | r <;> omega

private theorem fifthPhaseBand_fifth (high : Bool) (stage : Fin 3) (phase : Fin 4) :
    (fifthPhaseBand high stage phase).fifth = fifthPhaseRow high stage phase := by
  unfold fifthPhaseBand
  split <;> rfl

/-- A wide fifth-line trajectory stays within the eight-column bound
measured from the edges of the backward cone. -/
theorem readFifthWide_support (high : Bool) (lo hi : Int) (t : Nat) (x : Int)
    (lit : readFifthWide high lo hi t x = some true) :
    lo+(t : Int)-8 ≤ x ∧ x ≤ hi-t+8 := by
  dsimp only [readFifthWide] at lit
  split at lit
  · rename_i ready
    rw [fifthPhaseBand_fifth] at lit
    have offsets := fifthPhaseRow_offsets high (stageAt (t-1)) (phaseAt (t-1))
    have support := PhaseRow.support _ (-5)
      (lo+1+phaseAnchor (t-1)) (hi-1-phaseAnchor (t-1)) x (by decide) offsets (by omega) (Option.some.inj lit)
    dsimp [phaseAnchor] at support
    omega
  · contradiction

private theorem phase_replay_trim_at {α : Type} {σ : Type} (tick : α → α) (seed : Int → Int → α)
    (stage : Nat → σ) (table : σ → Fin 4 → β) (decode : β → Int → Int → α)
    (phases : ∀ a b : Int, ∀ n : Nat, a+16+2*phaseAnchor n ≤ b →
      iterate tick (n+1) (seed (a-1) (b+1)) =
        decode (table (stage (n/4)) (phaseAt n)) (a+phaseAnchor n) (b-phaseAnchor n))
    (lo hi : Int) (cycles keep t : Nat)
    (keepLe : keep ≤ cycles) (sameStage : stage cycles = stage keep)
    (wide : lo+18+8*(cycles : Int) ≤ hi) (reached : 4*cycles+1 ≤ t) :
    let skipped := 4*(cycles-keep)
    iterate tick t (seed lo hi) = iterate tick (t-skipped) (seed (lo+skipped) (hi-skipped)) := by
  let skipped := 4*(cycles-keep)
  let tail := t-(4*cycles+1)
  have distance : (skipped : Int)+4*(keep : Int) = 4*(cycles : Int) := by dsimp [skipped]; omega
  have bigGap : lo+1+16+2*phaseAnchor (4*cycles) ≤ hi-1 := by
    simp [phaseAnchor]
    omega
  have smallGap : lo+(skipped : Int)+1+16+2*phaseAnchor (4*keep) ≤ hi-skipped-1 := by
    simp [phaseAnchor]
    omega
  have old := phases (lo+1) (hi-1) (4*cycles) bigGap
  have shorter := phases (lo+(skipped : Int)+1) (hi-skipped-1) (4*keep) smallGap
  have reset (n : Nat) : phaseAt (4*n) = 0 := by
    apply Fin.ext
    simp [phaseAt]
  have sameAtReset : stage ((4*cycles)/4) = stage ((4*keep)/4) := by
    simpa only [Nat.mul_comm 4,Nat.mul_div_cancel _ (by decide : 0 < 4)] using sameStage
  have sameLeft : lo+1+phaseAnchor (4*cycles) = lo+skipped+1+phaseAnchor (4*keep) := by
    simp [phaseAnchor]
    omega
  have sameRight : hi-1-phaseAnchor (4*cycles) = hi-skipped-1-phaseAnchor (4*keep) := by
    simp [phaseAnchor]
    omega
  rw [show lo+1-1 = lo by omega,show hi-1+1 = hi by omega,
    reset,sameAtReset,sameLeft,sameRight] at old
  rw [show lo+skipped+1-1 = lo+(skipped : Int) by omega,
    show hi-skipped-1+1 = hi-(skipped : Int) by omega,reset] at shorter
  have agree := old.trans shorter.symm
  have oldClock : t = (4*cycles+1)+tail := by dsimp [tail]; omega
  have newClock : t-skipped = (4*keep+1)+tail := by dsimp [tail,skipped]; omega
  change iterate tick t (seed lo hi) = iterate tick (t-skipped) (seed (lo+skipped) (hi-skipped))
  rw [newClock]
  conv =>
    lhs
    rw [oldClock]
  rw [iterate_split tick (4*cycles+1) tail,iterate_split tick (4*keep+1) tail]
  exact congrArg (iterate tick tail) agree

private theorem phase_replay_trim {α : Type} {cap : Nat} (tick : α → α) (seed : Int → Int → α)
    (table : Fin (cap+1) → Fin 4 → β) (decode : β → Int → Int → α)
    (phases : ∀ a b : Int, ∀ n : Nat, a+16+2*phaseAnchor n ≤ b →
      iterate tick (n+1) (seed (a-1) (b+1)) =
        decode (table (stageAt n cap) (phaseAt n)) (a+phaseAnchor n) (b-phaseAnchor n))
    (lo hi : Int) (cycles t : Nat)
    (wide : lo+18+8*(cycles : Int) ≤ hi) (reached : 4*cycles+1 ≤ t) :
    let skipped := 4*(cycles-min cap cycles)
    iterate tick t (seed lo hi) = iterate tick (t-skipped) (seed (lo+skipped) (hi-skipped)) := by
  let stage (cycle : Nat) : Fin (cap+1) := ⟨min cap cycle,by have := Nat.min_le_left cap cycle; omega⟩
  apply phase_replay_trim_at tick seed stage table decode phases lo hi cycles (min cap cycles) t
    (Nat.min_le_right ..) _ wide reached
  apply Fin.ext
  change min cap cycles = min cap (min cap cycles)
  omega

/-- At the same phase-zero anchors, all cycles after the second have
identical five-row states. Thus a late query can use a shorter isolated
seed, with its clock reduced by exactly the skipped distance. -/
theorem fifthReplay_trim (high : Bool) (lo hi : Int) (cycles t : Nat)
    (wide : lo+18+8*(cycles : Int) ≤ hi) (reached : 4*cycles+1 ≤ t) :
    let skipped := 4*(cycles-min 2 cycles)
    fifthReplay (planarRule high) (liveInterval lo hi) t =
      fifthReplay (planarRule high) (liveInterval (lo+skipped) (hi-skipped)) (t-skipped) :=
  phase_replay_trim (fifthTick (planarRule high)) (fun a b => fifthSeed (liveInterval a b))
    (fifthPhaseBand high) PhaseBand.decode (phase_replay high) lo hi cycles t wide reached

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

private def sixthPhaseRow (high : Bool) (stage : Fin 3) (phase : Fin 4) : PhaseRow :=
  let early := stage.val = 0
  let middle := stage.val = 1
  let margin := [offset (-5),offset (-4)]
  match phase.val with
  | 0 =>
    if early then tips []
    else if high then ⟨some (offset (-1)),if middle then offset (-6)::margin else []⟩
    else tips (offset (-6)::margin)
  | 1 =>
    if early then tips []
    else if high then tips (if middle then [offset (-6),offset (-3),offset (-1)] else [offset (-1)])
    else tips [offset (-6),offset (-3)]
  | 2 =>
    if early then span (offset 1)
    else if high then ⟨some (offset 1),if middle then offset (-2)::offset (-1)::margin else [offset (-1)]⟩
    else ⟨some (offset 1),margin⟩
  | _ =>
    if high && !(decide early) then tips (if middle then [] else [offset (-2)])
    else tips [offset (-1)]

private abbrev SixthPhaseShape := PhaseBand × PhaseRow

private def sixthPhaseShape (high : Bool) (stage : Fin 3) (phase : Fin 4) : SixthPhaseShape :=
  (fifthPhaseBand high stage phase,sixthPhaseRow high stage phase)

private def sixthPhaseColumn (shape : SixthPhaseShape) (l r : Int) : SixthColumn :=
  ⟨shape.1.column l r,shape.2.read l r⟩

private def decodeSixthPhase (shape : SixthPhaseShape) (a b : Int) : SixthRows :=
  (shape.1.decode a b,fun x => shape.2.read (x-a) (b-x))

private theorem sixth_clip_column (shape : SixthPhaseShape) (l r dl dr : Int)
    (leftLo : -4 ≤ dl) (leftHi : dl ≤ 1) (rightLo : -4 ≤ dr) (rightHi : dr ≤ 1) :
    sixthPhaseColumn shape (l+dl) (r+dr) =
      sixthPhaseColumn shape (phaseClip l+dl) (phaseClip r+dr) := by
  simp only [sixthPhaseColumn,PhaseBand.clip_column _ l r dl dr leftLo leftHi rightLo rightHi,
    PhaseRow.clip_read _ l r dl dr leftLo leftHi rightLo rightHi]

private def SixthPhaseStep (high : Bool) (stage : Fin 3) (phase : Fin 4) (l r : Int) : Prop :=
  let old := sixthPhaseColumn (sixthPhaseShape high stage phase)
  let new := sixthPhaseColumn (nextPhaseShape (sixthPhaseShape high) stage phase)
  let shift := nextShift phase
  SixthColumn.next (planarRule high) (old (l-1) (r+1)) (old l r) (old (l+1) (r-1)) =
    new (l-shift) (r-shift)

private instance sixthPhaseStepDecidable (high : Bool) (stage : Fin 3) (phase : Fin 4)
    (l r : Int) : Decidable (SixthPhaseStep high stage phase l r) := by
  unfold SixthPhaseStep
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
private theorem sixthPhase_certificate (high : Bool) (stage : Fin 3) (phase : Fin 4) :
    ∀ i : Fin 21, SixthPhaseStep high stage phase ((i.val : Int)-12) 8 ∧
      SixthPhaseStep high stage phase 8 ((i.val : Int)-12) := by
  revert stage phase
  cases high <;> decide +kernel

private theorem sixthPhase_tick (high : Bool) (stage : Fin 3) (phase : Fin 4)
    (a b : Int) (wide : a+16 ≤ b) :
    sixthTick (planarRule high) (decodeSixthPhase (sixthPhaseShape high stage phase) a b) =
      decodeSixthPhase (nextPhaseShape (sixthPhaseShape high) stage phase)
        (a+nextShift phase) (b-nextShift phase) := by
  have same (x : Int) :
      (sixthTick (planarRule high) (decodeSixthPhase (sixthPhaseShape high stage phase) a b)).column x =
        (decodeSixthPhase (nextPhaseShape (sixthPhaseShape high) stage phase)
          (a+nextShift phase) (b-nextShift phase)).column x := by
    rw [sixthTick_column]
    change SixthColumn.next (planarRule high)
      (sixthPhaseColumn _ (x-1-a) (b-(x-1))) (sixthPhaseColumn _ (x-a) (b-x))
      (sixthPhaseColumn _ (x+1-a) (b-(x+1))) = sixthPhaseColumn _
        (x-(a+nextShift phase)) (b-nextShift phase-x)
    rw [show x-1-a = x-a-1 by omega,show b-(x-1) = b-x+1 by omega,
      show x+1-a = x-a+1 by omega,show b-(x+1) = b-x-1 by omega,
      show x-(a+nextShift phase) = x-a-nextShift phase by omega,
      show b-nextShift phase-x = b-x-nextShift phase by omega]
    exact wide_step (SixthColumn.next (planarRule high)) (sixthPhaseColumn (sixthPhaseShape high stage phase))
      (sixthPhaseColumn (nextPhaseShape (sixthPhaseShape high) stage phase)) (x-a) (b-x)
      (nextShift phase) (by omega) (by unfold nextShift; split <;> omega)
      (by unfold nextShift; split <;> omega) (sixth_clip_column _) (sixth_clip_column _)
      (sixthPhase_certificate high stage phase)
  exact Prod.ext
    (fifthRows_ext (fun x => congrArg SixthColumn.outer (same x)))
    (funext fun x => congrArg SixthColumn.sixth (same x))

private theorem sixthPhase_replay (high : Bool) (a b : Int) (n : Nat)
    (wide : a+16+2*phaseAnchor n ≤ b) :
    sixthReplay (planarRule high) (liveInterval (a-1) (b+1)) (n+1) =
      decodeSixthPhase (sixthPhaseShape high (stageAt n) (phaseAt n))
        (a+phaseAnchor n) (b-phaseAnchor n) := by
  induction n with
  | zero =>
    have zero : phaseAnchor 0 = 0 := rfl
    simp only [zero,Int.add_zero,Int.sub_zero]
    apply Prod.ext
    · exact (sixth_prefix _ _ _).trans (phase_first high a b)
    · cases high <;> rfl
  | succ n ih =>
    have monotone : phaseAnchor n ≤ phaseAnchor (n+1) := by unfold phaseAnchor; omega
    have near : a+16+2*phaseAnchor n ≤ b := by omega
    change sixthTick (planarRule high)
      (sixthReplay (planarRule high) (liveInterval (a-1) (b+1)) (n+1)) = _
    rw [ih near,sixthPhase_tick high (stageAt n) (phaseAt n) _ _ (by omega),
      phase_clock_shape (sixthPhaseShape high) decodeSixthPhase]

/-- Direct sixth-line query when the shrinking interval remains wide. -/
def readSixthWide (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Option Bool :=
  let steps := t-1
  let left := lo+1+phaseAnchor steps
  let right := hi-1-phaseAnchor steps
  if 0 < t ∧ left+16 ≤ right then
    some ((sixthPhaseRow high (stageAt steps) (phaseAt steps)).read (x-left) (right-x))
  else none

private theorem sixthPhaseRow_offsets (high : Bool) (stage : Fin 3) (phase : Fin 4) :
    let row := sixthPhaseRow high stage phase
    let floor := (phase.val : Int)-8
    row.middle.all (fun o => decide (floor ≤ offsetValue o)) = true ∧
      row.tips.all (fun o => decide (floor ≤ offsetValue o)) = true := by
  revert high stage phase
  decide +kernel

theorem readSixthWide_support (high : Bool) (lo hi : Int) (t : Nat) (x : Int)
    (lit : readSixthWide high lo hi t x = some true) :
    lo+(t : Int)-8 ≤ x ∧ x ≤ hi-t+8 := by
  dsimp only [readSixthWide] at lit
  split at lit
  · rename_i ready
    let phase := phaseAt (t-1)
    have phaseBound := phase.isLt
    have support := PhaseRow.support _ ((phase.val : Int)-8)
      (lo+1+phaseAnchor (t-1)) (hi-1-phaseAnchor (t-1)) x (by omega)
      (sixthPhaseRow_offsets high (stageAt (t-1)) phase) (by omega) (Option.some.inj lit)
    dsimp [phase,phaseAt,phaseAnchor] at support
    omega
  · contradiction

theorem readSixthWide_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int) (bit : Bool)
    (success : readSixthWide high lo hi t x = some bit) :
    bit = (sixthReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  dsimp only [readSixthWide] at success
  split at success
  · rename_i ready
    have old : t-1+1 = t := by omega
    have seedLeft : lo+1-1 = lo := by omega
    have seedRight : hi-1+1 = hi := by omega
    have exactAt := sixthPhase_replay high (lo+1) (hi-1) (t-1) (by omega)
    rw [seedLeft,seedRight,old] at exactAt
    exact (Option.some.inj success).symm.trans (congrArg (fun b : SixthRows => b.2 x) exactAt).symm
  · contradiction

/-- Wide whole-cycle reductions preserve all six rows through the
remaining collision and terminal evolution. -/
theorem sixthReplay_trim (high : Bool) (lo hi : Int) (cycles t : Nat)
    (wide : lo+18+8*(cycles : Int) ≤ hi) (reached : 4*cycles+1 ≤ t) :
    let skipped := 4*(cycles-min 2 cycles)
    sixthReplay (planarRule high) (liveInterval lo hi) t =
      sixthReplay (planarRule high) (liveInterval (lo+skipped) (hi-skipped)) (t-skipped) :=
  phase_replay_trim (sixthTick (planarRule high)) (fun a b => sixthSeed (liveInterval a b))
    (sixthPhaseShape high) decodeSixthPhase (sixthPhase_replay high) lo hi cycles t wide reached

private def seventhPhaseRow (high : Bool) (stage : Fin 4) (phase : Fin 4) : PhaseRow :=
  let edge := [offset (-5),offset (-4)]
  let tipsSixThree := [offset (-6),offset (-3)]
  if stage.val = 0 then
    match phase.val with
    | 0 | 1 => tips []
    | 2 => span (offset 2)
    | _ => tips [offset 0]
  else if !high then
    match phase.val with
    | 0 => tips edge
    | 1 => tips tipsSixThree
    | 2 => ⟨some (offset 2),tipsSixThree⟩
    | _ => tips (offset 0 :: edge)
  else if stage.val = 1 then
    match phase.val with
    | 0 => ⟨some (offset (-1)),edge⟩
    | 1 => tips (tipsSixThree ++ [offset (-2)])
    | 2 => ⟨some (offset 2),tipsSixThree ++ [offset (-1),offset 0]⟩
    | _ => tips (edge ++ [offset (-3)])
  else
    match phase.val with
    | 0 => ⟨some (offset (-1)),if stage.val = 2 then [offset (-8)] else []⟩
    | 1 => tips [offset (-2)]
    | 2 => ⟨some (offset 2),[offset (-2),offset (-1),offset 0]⟩
    | _ => tips []

private abbrev SeventhPhaseShape := SixthPhaseShape × PhaseRow

private def seventhPhaseShape (high : Bool) (stage : Fin 4) (phase : Fin 4) : SeventhPhaseShape :=
  let outer : Fin 3 := ⟨min 2 stage.val,by have := Nat.min_le_left 2 stage.val; omega⟩
  (sixthPhaseShape high outer phase,seventhPhaseRow high stage phase)

private def seventhPhaseColumn (shape : SeventhPhaseShape) (l r : Int) : SeventhColumn :=
  ⟨sixthPhaseColumn shape.1 l r,shape.2.read l r⟩

private def decodeSeventhPhase (shape : SeventhPhaseShape) (a b : Int) : SeventhRows :=
  (decodeSixthPhase shape.1 a b,fun x => shape.2.read (x-a) (b-x))

private theorem seventh_clip_column (shape : SeventhPhaseShape) (l r dl dr : Int)
    (leftLo : -4 ≤ dl) (leftHi : dl ≤ 1) (rightLo : -4 ≤ dr) (rightHi : dr ≤ 1) :
    seventhPhaseColumn shape (l+dl) (r+dr) =
      seventhPhaseColumn shape (phaseClip l+dl) (phaseClip r+dr) := by
  simp only [seventhPhaseColumn,sixth_clip_column _ l r dl dr leftLo leftHi rightLo rightHi,
    PhaseRow.clip_read _ l r dl dr leftLo leftHi rightLo rightHi]

private def SeventhPhaseStep (high : Bool) (stage : Fin 4) (phase : Fin 4) (l r : Int) : Prop :=
  let old := seventhPhaseColumn (seventhPhaseShape high stage phase)
  let new := seventhPhaseColumn (nextPhaseShape (seventhPhaseShape high) stage phase)
  let shift := nextShift phase
  SeventhColumn.next (planarRule high) (old (l-1) (r+1)) (old l r) (old (l+1) (r-1)) =
    new (l-shift) (r-shift)

private instance seventhPhaseStepDecidable (high : Bool) (stage : Fin 4) (phase : Fin 4)
    (l r : Int) : Decidable (SeventhPhaseStep high stage phase l r) := by
  unfold SeventhPhaseStep
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem seventhPhase_certificate (high : Bool) (stage : Fin 4) (phase : Fin 4) :
    ∀ i : Fin 21, SeventhPhaseStep high stage phase ((i.val : Int)-12) 8 ∧
      SeventhPhaseStep high stage phase 8 ((i.val : Int)-12) := by
  revert stage phase
  cases high <;> decide +kernel

private theorem seventhPhase_tick (high : Bool) (stage : Fin 4) (phase : Fin 4)
    (a b : Int) (wide : a+16 ≤ b) :
    seventhTick (planarRule high) (decodeSeventhPhase (seventhPhaseShape high stage phase) a b) =
      decodeSeventhPhase (nextPhaseShape (seventhPhaseShape high) stage phase)
        (a+nextShift phase) (b-nextShift phase) := by
  have same (x : Int) :
      (seventhTick (planarRule high) (decodeSeventhPhase (seventhPhaseShape high stage phase) a b)).column x =
        (decodeSeventhPhase (nextPhaseShape (seventhPhaseShape high) stage phase)
          (a+nextShift phase) (b-nextShift phase)).column x := by
    rw [seventhTick_column]
    change SeventhColumn.next (planarRule high)
      (seventhPhaseColumn _ (x-1-a) (b-(x-1))) (seventhPhaseColumn _ (x-a) (b-x))
      (seventhPhaseColumn _ (x+1-a) (b-(x+1))) =
        seventhPhaseColumn _ (x-(a+nextShift phase)) (b-nextShift phase-x)
    rw [show x-1-a = x-a-1 by omega,show b-(x-1) = b-x+1 by omega,
      show x+1-a = x-a+1 by omega,show b-(x+1) = b-x-1 by omega,
      show x-(a+nextShift phase) = x-a-nextShift phase by omega,
      show b-nextShift phase-x = b-x-nextShift phase by omega]
    exact wide_step (SeventhColumn.next (planarRule high))
      (seventhPhaseColumn (seventhPhaseShape high stage phase))
      (seventhPhaseColumn (nextPhaseShape (seventhPhaseShape high) stage phase)) (x-a) (b-x)
      (nextShift phase) (by omega) (by unfold nextShift; split <;> omega)
      (by unfold nextShift; split <;> omega) (seventh_clip_column _) (seventh_clip_column _)
      (seventhPhase_certificate high stage phase)
  exact Prod.ext
    (Prod.ext (fifthRows_ext (fun x => congrArg (fun c : SeventhColumn => c.outer.outer) (same x)))
      (funext fun x => congrArg (fun c : SeventhColumn => c.outer.sixth) (same x)))
    (funext fun x => congrArg SeventhColumn.seventh (same x))

private theorem seventhPhase_replay (high : Bool) (a b : Int) (n : Nat)
    (wide : a+16+2*phaseAnchor n ≤ b) :
    seventhReplay (planarRule high) (liveInterval (a-1) (b+1)) (n+1) =
      decodeSeventhPhase (seventhPhaseShape high (stageAt n 3) (phaseAt n))
        (a+phaseAnchor n) (b-phaseAnchor n) := by
  induction n with
  | zero =>
    have zero : phaseAnchor 0 = 0 := rfl
    simp only [zero,Int.add_zero,Int.sub_zero]
    apply Prod.ext
    · have first := (seventh_prefix (planarRule high) (liveInterval (a-1) (b+1)) 1).trans
        (sixthPhase_replay high a b 0 wide)
      simpa only [zero,Int.add_zero,Int.sub_zero] using first
    · cases high <;> rfl
  | succ n ih =>
    have monotone : phaseAnchor n ≤ phaseAnchor (n+1) := by unfold phaseAnchor; omega
    have near : a+16+2*phaseAnchor n ≤ b := by omega
    change seventhTick (planarRule high)
      (seventhReplay (planarRule high) (liveInterval (a-1) (b+1)) (n+1)) = _
    rw [ih near,seventhPhase_tick high (stageAt n 3) (phaseAt n) _ _ (by omega),
      phase_clock_shape (seventhPhaseShape high) decodeSeventhPhase]

def readSeventhWide (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Option Bool :=
  let steps := t-1
  let left := lo+1+phaseAnchor steps
  let right := hi-1-phaseAnchor steps
  if 0 < t ∧ left+16 ≤ right then
    some ((seventhPhaseRow high (stageAt steps 3) (phaseAt steps)).read (x-left) (right-x))
  else none

theorem readSeventhWide_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int) (bit : Bool)
    (success : readSeventhWide high lo hi t x = some bit) :
    bit = (seventhReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  dsimp only [readSeventhWide] at success
  split at success
  · rename_i ready
    have old : t-1+1 = t := by omega
    have seedLeft : lo+1-1 = lo := by omega
    have seedRight : hi-1+1 = hi := by omega
    have exactAt := seventhPhase_replay high (lo+1) (hi-1) (t-1) (by omega)
    rw [seedLeft,seedRight,old] at exactAt
    exact (Option.some.inj success).symm.trans (congrArg (fun b : SeventhRows => b.2 x) exactAt).symm
  · contradiction

theorem seventhReplay_trim (high : Bool) (lo hi : Int) (cycles t : Nat)
    (wide : lo+18+8*(cycles : Int) ≤ hi) (reached : 4*cycles+1 ≤ t) :
    let skipped := 4*(cycles-min 3 cycles)
    seventhReplay (planarRule high) (liveInterval lo hi) t =
      seventhReplay (planarRule high) (liveInterval (lo+skipped) (hi-skipped)) (t-skipped) :=
  phase_replay_trim (seventhTick (planarRule high)) (fun a b => seventhSeed (liveInterval a b))
    (seventhPhaseShape high) decodeSeventhPhase (seventhPhase_replay high) lo hi cycles t wide reached

private def eighthPhaseRow (high : Bool) (stage : Fin 4) (phase : Fin 4) : PhaseRow :=
  if stage.val = 0 then
    if phase.val = 3 then tips [offset 1] else tips []
  else if high then
    match stage.val with
    | 1 =>
      match phase.val with
      | 0 => tips [offset (-4)]
      | 1 => tips [offset (-6),offset (-3),offset (-1)]
      | 2 => tips [offset (-7),offset (-6),offset (-5),offset (-4),offset (-3),offset (-1)]
      | _ => tips [offset (-7),offset (-5),offset (-4),offset (-2)]
    | 2 =>
      match phase.val with
      | 0 => tips [offset (-10),offset (-9),offset (-7)]
      | 1 => tips [offset (-9),offset (-8),offset (-1)]
      | 2 => tips [offset (-2),offset (-1)]
      | _ => tips []
    | _ =>
      match phase.val with
      | 1 => tips [offset (-1)]
      | 2 => tips [offset (-2),offset (-1)]
      | _ => tips []
  else if stage.val = 1 then
    match phase.val with
    | 0 => tips [offset (-4)]
    | 1 => tips [offset (-6),offset (-3)]
    | 2 => tips [offset (-7),offset (-6),offset (-5),offset (-4),offset (-3),offset (-2)]
    | _ => tips [offset (-7),offset (-2),offset 1]
  else
    match phase.val with
    | 0 => tips [offset (-5),offset (-4)]
    | 1 => tips [offset (-3)]
    | 2 => tips [offset (-4),offset (-3),offset (-2)]
    | _ => tips [offset (-2),offset 1]

private abbrev EighthPhaseShape := SeventhPhaseShape × PhaseRow

private def eighthPhaseShape (high : Bool) (stage : Fin 4) (phase : Fin 4) : EighthPhaseShape :=
  (seventhPhaseShape high stage phase,eighthPhaseRow high stage phase)

private def eighthPhaseColumn (shape : EighthPhaseShape) (l r : Int) : EighthColumn :=
  ⟨seventhPhaseColumn shape.1 l r,shape.2.read l r⟩

private def decodeEighthPhase (shape : EighthPhaseShape) (a b : Int) : EighthRows :=
  (decodeSeventhPhase shape.1 a b,fun x => shape.2.read (x-a) (b-x))

private theorem eighth_clip_column (shape : EighthPhaseShape) (l r dl dr : Int)
    (leftLo : -4 ≤ dl) (leftHi : dl ≤ 1) (rightLo : -4 ≤ dr) (rightHi : dr ≤ 1) :
    eighthPhaseColumn shape (l+dl) (r+dr) =
      eighthPhaseColumn shape (phaseClip l+dl) (phaseClip r+dr) := by
  simp only [eighthPhaseColumn,seventh_clip_column _ l r dl dr leftLo leftHi rightLo rightHi,
    PhaseRow.clip_read _ l r dl dr leftLo leftHi rightLo rightHi]

private def EighthPhaseStep (high : Bool) (stage : Fin 4) (phase : Fin 4) (l r : Int) : Prop :=
  let old := eighthPhaseColumn (eighthPhaseShape high stage phase)
  let new := eighthPhaseColumn (nextPhaseShape (eighthPhaseShape high) stage phase)
  let shift := nextShift phase
  EighthColumn.next (planarRule high) (old (l-1) (r+1)) (old l r) (old (l+1) (r-1)) =
    new (l-shift) (r-shift)

private instance eighthPhaseStepDecidable (high : Bool) (stage : Fin 4) (phase : Fin 4)
    (l r : Int) : Decidable (EighthPhaseStep high stage phase l r) := by
  unfold EighthPhaseStep
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem eighthPhase_certificate (high : Bool) (stage : Fin 4) (phase : Fin 4) :
    ∀ i : Fin 21, EighthPhaseStep high stage phase ((i.val : Int)-12) 8 ∧
      EighthPhaseStep high stage phase 8 ((i.val : Int)-12) := by
  revert stage phase
  cases high <;> decide +kernel

private theorem eighthPhase_tick (high : Bool) (stage : Fin 4) (phase : Fin 4)
    (a b : Int) (wide : a+16 ≤ b) :
    eighthTick (planarRule high) (decodeEighthPhase (eighthPhaseShape high stage phase) a b) =
      decodeEighthPhase (nextPhaseShape (eighthPhaseShape high) stage phase)
        (a+nextShift phase) (b-nextShift phase) := by
  have same (x : Int) :
      (eighthTick (planarRule high) (decodeEighthPhase (eighthPhaseShape high stage phase) a b)).column x =
        (decodeEighthPhase (nextPhaseShape (eighthPhaseShape high) stage phase)
          (a+nextShift phase) (b-nextShift phase)).column x := by
    rw [eighthTick_column]
    change EighthColumn.next (planarRule high)
      (eighthPhaseColumn _ (x-1-a) (b-(x-1))) (eighthPhaseColumn _ (x-a) (b-x))
      (eighthPhaseColumn _ (x+1-a) (b-(x+1))) =
        eighthPhaseColumn _ (x-(a+nextShift phase)) (b-nextShift phase-x)
    rw [show x-1-a = x-a-1 by omega,show b-(x-1) = b-x+1 by omega,
      show x+1-a = x-a+1 by omega,show b-(x+1) = b-x-1 by omega,
      show x-(a+nextShift phase) = x-a-nextShift phase by omega,
      show b-nextShift phase-x = b-x-nextShift phase by omega]
    exact wide_step (EighthColumn.next (planarRule high))
      (eighthPhaseColumn (eighthPhaseShape high stage phase))
      (eighthPhaseColumn (nextPhaseShape (eighthPhaseShape high) stage phase)) (x-a) (b-x)
      (nextShift phase) (by omega) (by unfold nextShift; split <;> omega)
      (by unfold nextShift; split <;> omega) (eighth_clip_column _) (eighth_clip_column _)
      (eighthPhase_certificate high stage phase)
  exact Prod.ext
    (Prod.ext
      (Prod.ext
        (fifthRows_ext (fun x => congrArg (fun c : EighthColumn => c.outer.outer.outer) (same x)))
        (funext fun x => congrArg (fun c : EighthColumn => c.outer.outer.sixth) (same x)))
      (funext fun x => congrArg (fun c : EighthColumn => c.outer.seventh) (same x)))
    (funext fun x => congrArg EighthColumn.eighth (same x))

private theorem eighthPhase_replay (high : Bool) (a b : Int) (n : Nat)
    (wide : a+16+2*phaseAnchor n ≤ b) :
    eighthReplay (planarRule high) (liveInterval (a-1) (b+1)) (n+1) =
      decodeEighthPhase (eighthPhaseShape high (stageAt n 3) (phaseAt n))
        (a+phaseAnchor n) (b-phaseAnchor n) := by
  induction n with
  | zero =>
    have zero : phaseAnchor 0 = 0 := rfl
    simp only [zero,Int.add_zero,Int.sub_zero]
    apply Prod.ext
    · have first := (eighth_prefix (planarRule high) (liveInterval (a-1) (b+1)) 1).trans
        (seventhPhase_replay high a b 0 wide)
      simpa only [zero,Int.add_zero,Int.sub_zero] using first
    · cases high <;> rfl
  | succ n ih =>
    have monotone : phaseAnchor n ≤ phaseAnchor (n+1) := by unfold phaseAnchor; omega
    have near : a+16+2*phaseAnchor n ≤ b := by omega
    change eighthTick (planarRule high)
      (eighthReplay (planarRule high) (liveInterval (a-1) (b+1)) (n+1)) = _
    rw [ih near,eighthPhase_tick high (stageAt n 3) (phaseAt n) _ _ (by omega),
      phase_clock_shape (eighthPhaseShape high) decodeEighthPhase]

def readEighthWide (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Option Bool :=
  let steps := t-1
  let left := lo+1+phaseAnchor steps
  let right := hi-1-phaseAnchor steps
  if 0 < t ∧ left+16 ≤ right then
    some ((eighthPhaseRow high (stageAt steps 3) (phaseAt steps)).read (x-left) (right-x))
  else none

theorem readEighthWide_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int) (bit : Bool)
    (success : readEighthWide high lo hi t x = some bit) :
    bit = (eighthReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  dsimp only [readEighthWide] at success
  split at success
  · rename_i ready
    have old : t-1+1 = t := by omega
    have seedLeft : lo+1-1 = lo := by omega
    have seedRight : hi-1+1 = hi := by omega
    have exactAt := eighthPhase_replay high (lo+1) (hi-1) (t-1) (by omega)
    rw [seedLeft,seedRight,old] at exactAt
    exact (Option.some.inj success).symm.trans (congrArg (fun b : EighthRows => b.2 x) exactAt).symm
  · contradiction

theorem eighthReplay_trim (high : Bool) (lo hi : Int) (cycles t : Nat)
    (wide : lo+18+8*(cycles : Int) ≤ hi) (reached : 4*cycles+1 ≤ t) :
    let skipped := 4*(cycles-min 3 cycles)
    eighthReplay (planarRule high) (liveInterval lo hi) t =
      eighthReplay (planarRule high) (liveInterval (lo+skipped) (hi-skipped)) (t-skipped) :=
  phase_replay_trim (eighthTick (planarRule high)) (fun a b => eighthSeed (liveInterval a b))
    (eighthPhaseShape high) decodeEighthPhase (eighthPhase_replay high) lo hi cycles t wide reached


/-- Three startup cycles followed by two alternating cycles. In HighLife
the two recurrent cycles read alike, so the same clock serves both rules. -/
private def ninthStage (cycle : Nat) : Fin 5 :=
  ⟨if cycle < 3 then cycle else 3+(cycle+1)%2,by split <;> omega⟩

private def advanceNinthStage (stage : Fin 5) : Fin 5 :=
  ⟨if stage.val < 4 then stage.val+1 else 3,by split <;> omega⟩

private theorem ninthStage_advance (cycle : Nat) :
    ninthStage (cycle+1) = advanceNinthStage (ninthStage cycle) := by
  apply Fin.ext
  simp only [ninthStage,advanceNinthStage]
  split <;> split <;> split <;> omega

private def ninthPhaseRow (high : Bool) (stage : Fin 5) (phase : Fin 4) : PhaseRow :=
  match stage.val with
  | 0 => if phase.val = 3 then span (offset 3) else tips []
  | 1 =>
    match phase.val with
    | 0 => span (offset 0)
    | 1 => ⟨some (offset 1), [offset (-5),offset (-4)] ++ if high then [offset (-1)] else []⟩
    | 2 => ⟨some (offset 2), if high then [offset (-6),offset (-3),offset (-1),offset 0]
        else [offset (-6),offset (-3)]⟩
    | _ => if high then ⟨some (offset 3),[offset (-7),offset (-3),offset (-2)]⟩
        else tips [offset (-7),offset (-2)]
  | 2 =>
    if high then
      match phase.val with
      | 0 => ⟨some (offset 0),[offset (-9),offset (-7),offset (-6)]⟩
      | 1 => ⟨some (offset 1),[offset (-10),offset (-9),offset (-7),offset (-6),offset (-1)]⟩
      | 2 => ⟨some (offset 2),[offset (-10),offset (-9),offset (-8),offset (-7),offset (-2),offset (-1),offset 0]⟩
      | _ => ⟨some (offset 3),[offset (-9),offset (-8),offset (-3)]⟩
    else
      match phase.val with
      | 0 => tips [offset (-10),offset (-7),offset (-5)]
      | 3 => ⟨some (offset 3),[offset (-4),offset (-3),offset (-2)]⟩
      | _ => tips []
  | _ =>
    if high then
      match phase.val with
      | 0 => span (offset 0)
      | 1 => ⟨some (offset 1),[offset (-1)]⟩
      | 2 => ⟨some (offset 2),[offset (-2),offset (-1),offset 0]⟩
      | _ => ⟨some (offset 3),[offset (-3)]⟩
    else
      let outer := [offset (-9),offset (-6),offset (-5)]
      let inner := [offset (-4),offset (-3),offset (-2)]
      if stage.val = 4 then
        match phase.val with
        | 0 => tips outer
        | 3 => ⟨some (offset 3),inner⟩
        | _ => tips []
      else
        match phase.val with
        | 0 => ⟨some (offset 0),outer⟩
        | 1 => span (offset 1)
        | 2 => span (offset 2)
        | _ => tips inner

private abbrev NinthPhaseShape := EighthPhaseShape × PhaseRow

private def ninthPhaseShape (high : Bool) (stage : Fin 5) (phase : Fin 4) : NinthPhaseShape :=
  (eighthPhaseShape high ⟨min 3 stage.val,by omega⟩ phase,ninthPhaseRow high stage phase)

private def nextNinthShape (high : Bool) (stage : Fin 5) (phase : Fin 4) : NinthPhaseShape :=
  if h : phase.val+1 < 4 then ninthPhaseShape high stage ⟨phase.val+1,h⟩
  else ninthPhaseShape high (advanceNinthStage stage) 0

private def ninthPhaseColumn (shape : NinthPhaseShape) (l r : Int) : NinthColumn :=
  ⟨eighthPhaseColumn shape.1 l r,shape.2.read l r⟩

private def decodeNinthPhase (shape : NinthPhaseShape) (a b : Int) : NinthRows :=
  (decodeEighthPhase shape.1 a b,fun x => shape.2.read (x-a) (b-x))

private theorem ninth_clip_column (shape : NinthPhaseShape) (l r dl dr : Int)
    (leftLo : -4 ≤ dl) (leftHi : dl ≤ 1) (rightLo : -4 ≤ dr) (rightHi : dr ≤ 1) :
    ninthPhaseColumn shape (l+dl) (r+dr) =
      ninthPhaseColumn shape (phaseClip l+dl) (phaseClip r+dr) := by
  simp only [ninthPhaseColumn,eighth_clip_column _ l r dl dr leftLo leftHi rightLo rightHi,
    PhaseRow.clip_read _ l r dl dr leftLo leftHi rightLo rightHi]

private def NinthPhaseStep (high : Bool) (stage : Fin 5) (phase : Fin 4) (l r : Int) : Prop :=
  let old := ninthPhaseColumn (ninthPhaseShape high stage phase)
  let new := ninthPhaseColumn (nextNinthShape high stage phase)
  let shift := nextShift phase
  NinthColumn.next (planarRule high) (old (l-1) (r+1)) (old l r) (old (l+1) (r-1)) =
    new (l-shift) (r-shift)

private instance ninthPhaseStepDecidable (high : Bool) (stage : Fin 5) (phase : Fin 4)
    (l r : Int) : Decidable (NinthPhaseStep high stage phase l r) := by
  unfold NinthPhaseStep
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem ninthPhase_certificate (high : Bool) (stage : Fin 5) (phase : Fin 4) :
    ∀ i : Fin 21, NinthPhaseStep high stage phase ((i.val : Int)-12) 8 ∧
      NinthPhaseStep high stage phase 8 ((i.val : Int)-12) := by
  revert stage phase
  cases high <;> decide +kernel

private theorem ninthPhase_tick (high : Bool) (stage : Fin 5) (phase : Fin 4)
    (a b : Int) (wide : a+16 ≤ b) :
    ninthTick (planarRule high) (decodeNinthPhase (ninthPhaseShape high stage phase) a b) =
      decodeNinthPhase (nextNinthShape high stage phase)
        (a+nextShift phase) (b-nextShift phase) := by
  have same (x : Int) :
      (ninthTick (planarRule high) (decodeNinthPhase (ninthPhaseShape high stage phase) a b)).column x =
        (decodeNinthPhase (nextNinthShape high stage phase)
          (a+nextShift phase) (b-nextShift phase)).column x := by
    rw [ninthTick_column]
    change NinthColumn.next (planarRule high)
      (ninthPhaseColumn _ (x-1-a) (b-(x-1))) (ninthPhaseColumn _ (x-a) (b-x))
      (ninthPhaseColumn _ (x+1-a) (b-(x+1))) =
        ninthPhaseColumn _ (x-(a+nextShift phase)) (b-nextShift phase-x)
    rw [show x-1-a = x-a-1 by omega,show b-(x-1) = b-x+1 by omega,
      show x+1-a = x-a+1 by omega,show b-(x+1) = b-x-1 by omega,
      show x-(a+nextShift phase) = x-a-nextShift phase by omega,
      show b-nextShift phase-x = b-x-nextShift phase by omega]
    exact wide_step (NinthColumn.next (planarRule high)) _ _ (x-a) (b-x)
      (nextShift phase) (by omega) (by unfold nextShift; split <;> omega)
      (by unfold nextShift; split <;> omega) (ninth_clip_column _) (ninth_clip_column _)
      (ninthPhase_certificate high stage phase)
  exact Prod.ext
    (Prod.ext
      (Prod.ext
        (Prod.ext
          (fifthRows_ext fun x => congrArg (fun c : NinthColumn => c.outer.outer.outer.outer) (same x))
          (funext fun x => congrArg (fun c : NinthColumn => c.outer.outer.outer.sixth) (same x)))
        (funext fun x => congrArg (fun c : NinthColumn => c.outer.outer.seventh) (same x)))
      (funext fun x => congrArg (fun c : NinthColumn => c.outer.eighth) (same x)))
    (funext fun x => congrArg NinthColumn.ninth (same x))


private theorem ninthPhase_clock (high : Bool) (n : Nat) (a b : Int) :
    decodeNinthPhase (nextNinthShape high (ninthStage (n/4)) (phaseAt n))
      (a+phaseAnchor n+nextShift (phaseAt n)) (b-phaseAnchor n-nextShift (phaseAt n)) =
      decodeNinthPhase (ninthPhaseShape high (ninthStage ((n+1)/4)) (phaseAt (n+1)))
        (a+phaseAnchor (n+1)) (b-phaseAnchor (n+1)) := by
  by_cases step : (phaseAt n).val+1 < 4
  · have mod : n%4+1 < 4 := step
    have cycle : (n+1)/4 = n/4 := by omega
    have phase : phaseAt (n+1) = ⟨(phaseAt n).val+1,step⟩ := by
      apply Fin.ext
      change (n+1)%4 = n%4+1
      omega
    simp [nextNinthShape,nextShift,step,phase,phaseAnchor,cycle]
  · have mod : ¬ n%4+1 < 4 := step
    have cycle : (n+1)/4 = n/4+1 := by omega
    have phase : phaseAt (n+1) = 0 := by
      apply Fin.ext
      change (n+1)%4 = 0
      omega
    have advance : phaseAnchor (n+1) = phaseAnchor n+4 := by
      simp only [phaseAnchor,cycle,Int.natCast_add,Int.natCast_one]
      omega
    simp only [nextNinthShape,nextShift,dif_neg step,if_neg step,cycle,ninthStage_advance,phase,advance]
    rw [Int.add_assoc,Int.sub_sub]

private theorem ninthPhase_replay (high : Bool) (a b : Int) (n : Nat)
    (wide : a+16+2*phaseAnchor n ≤ b) :
    ninthReplay (planarRule high) (liveInterval (a-1) (b+1)) (n+1) =
      decodeNinthPhase (ninthPhaseShape high (ninthStage (n/4)) (phaseAt n))
        (a+phaseAnchor n) (b-phaseAnchor n) := by
  induction n with
  | zero =>
    have zero : phaseAnchor 0 = 0 := rfl
    simp only [zero,Int.add_zero,Int.sub_zero]
    apply Prod.ext
    · have first := (ninth_prefix (planarRule high) (liveInterval (a-1) (b+1)) 1).trans
        (eighthPhase_replay high a b 0 wide)
      simpa only [zero,Int.add_zero,Int.sub_zero] using first
    · cases high <;> rfl
  | succ n ih =>
    have monotone : phaseAnchor n ≤ phaseAnchor (n+1) := by unfold phaseAnchor; omega
    have near : a+16+2*phaseAnchor n ≤ b := by omega
    change ninthTick (planarRule high)
      (ninthReplay (planarRule high) (liveInterval (a-1) (b+1)) (n+1)) = _
    rw [ih near,ninthPhase_tick high (ninthStage (n/4)) (phaseAt n) _ _ (by omega),ninthPhase_clock]

/-- In the wide phase, the ninth line needs just the anchors, cycle
stage and phase. The Life stage alternates on successive cycles. -/
def readNinthWide (high : Bool) (lo hi : Int) (t : Nat) (x : Int) : Option Bool :=
  let steps := t-1
  let left := lo+1+phaseAnchor steps
  let right := hi-1-phaseAnchor steps
  if 0 < t ∧ left+16 ≤ right then
    some ((ninthPhaseRow high (ninthStage (steps/4)) (phaseAt steps)).read (x-left) (right-x))
  else none

theorem readNinthWide_exact (high : Bool) (lo hi : Int) (t : Nat) (x : Int) (value : Bool)
    (success : readNinthWide high lo hi t x = some value) :
    value = (ninthReplay (planarRule high) (liveInterval lo hi) t).2 x := by
  dsimp only [readNinthWide] at success
  split at success
  · rename_i ready
    have replay := ninthPhase_replay high (lo+1) (hi-1) (t-1) (by omega)
    rw [show lo+1-1 = lo by omega,show hi-1+1 = hi by omega,show t-1+1 = t by omega] at replay
    exact (Option.some.inj success).symm.trans (congrArg (fun b : NinthRows => b.2 x) replay).symm
  · contradiction

/-- On phase zero in the wide bulk, the Life read changes on every
successive cycle. In HighLife the same bulk read stays active. -/
theorem ninthWide_bulk_on_cycle (high : Bool) (lo hi x : Int) (cycle : Nat)
    (mature : 3 ≤ cycle) (left : lo+1+4*(cycle : Int)+8 ≤ x)
    (right : x ≤ hi-1-4*(cycle : Int)-8) :
    readNinthWide high lo hi (4*cycle+1) x = some (high || (cycle%2 == 1)) := by
  have minus : (4*cycle+1)-1 = 4*cycle := by omega
  have div : 4*cycle/4 = cycle := by omega
  have mod : (4*cycle)%4 = 0 := by omega
  have phase : phaseAt (4*cycle) = 0 := by apply Fin.ext; exact mod
  let l := x-(lo+1+4*(cycle : Int))
  let r := hi-1-4*(cycle : Int)-x
  have ready : 0 < 4*cycle+1 ∧ lo+1+4*(cycle : Int)+16 ≤ hi-1-4*(cycle : Int) := by omega
  simp only [readNinthWide,minus,phaseAnchor,div,phase,if_pos ready]
  change some ((ninthPhaseRow high (ninthStage cycle) 0).read l r) = _
  have lClip : phaseClip l = 8 := by unfold phaseClip; dsimp [l]; omega
  have rClip : phaseClip r = 8 := by unfold phaseClip; dsimp [r]; omega
  have localRead := PhaseRow.clip_read (ninthPhaseRow high (ninthStage cycle) 0) l r 0 0
    (by decide) (by decide) (by decide) (by decide)
  simp only [Int.add_zero,lClip,rClip] at localRead
  rw [localRead]
  have late : ¬ cycle < 3 := by omega
  rcases (show cycle%2 = 0 ∨ cycle%2 = 1 by omega) with even | odd
  · have stage : ninthStage cycle = 4 := by
      apply Fin.ext
      change (if cycle < 3 then cycle else 3+(cycle+1)%2) = 4
      rw [if_neg late]
      omega
    cases high <;> rw [stage,even] <;> decide +kernel
  · have stage : ninthStage cycle = 3 := by
      apply Fin.ext
      change (if cycle < 3 then cycle else 3+(cycle+1)%2) = 3
      rw [if_neg late]
      omega
    cases high <;> rw [stage,odd] <;> decide +kernel

/-- Once beyond startup, retain the earliest cycle of the same parity. -/
def ninthKeptCycles (cycles : Nat) : Nat := (ninthStage cycles).val

theorem ninthKeptCycles_le (cycles : Nat) : ninthKeptCycles cycles ≤ cycles := by
  simp only [ninthKeptCycles,ninthStage]
  split <;> omega

theorem ninthKeptCycles_bound (cycles : Nat) : ninthKeptCycles cycles ≤ 4 :=
  Nat.le_of_lt_succ (ninthStage cycles).isLt

theorem ninthReplay_trim (high : Bool) (lo hi : Int) (cycles t : Nat)
    (wide : lo+18+8*(cycles : Int) ≤ hi) (reached : 4*cycles+1 ≤ t) :
    let skipped := 4*(cycles-ninthKeptCycles cycles)
    ninthReplay (planarRule high) (liveInterval lo hi) t =
      ninthReplay (planarRule high) (liveInterval (lo+skipped) (hi-skipped)) (t-skipped) := by
  apply phase_replay_trim_at (ninthTick (planarRule high)) (fun a b => ninthSeed (liveInterval a b))
    ninthStage (ninthPhaseShape high) decodeNinthPhase (ninthPhase_replay high)
    lo hi cycles (ninthKeptCycles cycles) t (ninthKeptCycles_le cycles) _ wide reached
  apply Fin.ext
  change ninthKeptCycles cycles = ninthKeptCycles (ninthKeptCycles cycles)
  simp only [ninthKeptCycles,ninthStage]
  by_cases early : cycles < 3
  · simp only [if_pos early]
  · have late : ¬ 3+(cycles+1)%2 < 3 := by omega
    simp only [if_neg early,if_neg late]
    omega

end CVLab.PeriodicColumns
