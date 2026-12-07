import CVLab.PeriodicLayerCone

namespace CVLab.PeriodicColumns

/-- On a horizontally constant plane, the two adjacent rows contribute
three neighbors each and the center row contributes two. -/
def uniformLocal (high below center above : Bool) : Bool :=
  if center then !(below || above) else
    if high then below || above else Bool.xor below above

def elementaryLocal (code : Nat) (below center above : Bool) : Bool :=
  code.testBit (4*bit below+2*bit center+bit above)

/-- The order of the three inputs is the usual order for elementary
cellular automata, with the first argument contributing the high bit. -/
theorem uniformLocal_code (high below center above : Bool) :
    uniformLocal high below center above = elementaryLocal (if high then 54 else 22) below center above := by
  revert high below center above
  decide +kernel

def uniformStep (high : Bool) (levels : Int → Bool) (y : Int) : Bool :=
  uniformLocal high (levels (y-1)) (levels y) (levels (y+1))

def uniformPlane (levels : Int → Bool) : Config := fun p => levels p.2

theorem uniformStep_planar (high : Bool) (levels : Int → Bool) :
    step (planarRule high) (uniformPlane levels) = uniformPlane (uniformStep high levels) := by
  funext ⟨x,y⟩
  rw [← innerStep_planar]
  simp only [uniformPlane,uniformStep,innerStep,innerCount]
  generalize levels (y-1) = below
  generalize levels y = center
  generalize levels (y+1) = above
  revert high below center above
  decide +kernel

theorem uniformEvolve_planar (high : Bool) (levels : Int → Bool) (t : Nat) :
    evolve (planarRule high) t (uniformPlane levels) = uniformPlane (iterate (uniformStep high) t levels) := by
  induction t with
  | zero => rfl
  | succ n ih => rw [evolve,ih,uniformStep_planar,iterate]

/-- The fully live single horizontal seed reduces to one live site in
the one-dimensional vertical rule, at every age and coordinate. -/
theorem uniformRow_planar (high : Bool) (origin : Int) (t : Nat) (x y : Int) :
    evolve (planarRule high) t (rowSeed origin (fun _ => true)) (x,y) =
      iterate (uniformStep high) t (fun z => z == origin) y := by
  have seed : rowSeed origin (fun _ => true) = uniformPlane (fun z => z == origin) := by
    funext p
    simp only [rowSeed,uniformPlane,Bool.and_true]
  rw [seed,uniformEvolve_planar]
  rfl

private def boolBlock (tick : Nat → Bool → Bool) (start : Nat) : Nat → Bool → Bool
  | 0 => id
  | n+1 => fun state => tick (start+n) (boolBlock tick start n state)

private theorem boolBlock_exact (tick : Nat → Bool → Bool) (trace : Nat → Bool)
    (step : ∀ t, trace (t+1) = tick t (trace t)) (start count : Nat) :
    trace (start+count) = boolBlock tick start count (trace start) := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Nat.add_succ,step,ih,boolBlock]

private theorem boolBlock_shift (tick : Nat → Bool → Bool) (first period : Nat)
    (repeats : ∀ t, first ≤ t → tick (t+period) = tick t)
    (start count : Nat) (late : first ≤ start) :
    boolBlock tick (start+period) count = boolBlock tick start count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    funext state
    rw [boolBlock,boolBlock,show start+period+count = start+count+period by omega,
      repeats (start+count) (by omega),ih]

private theorem boolTriple (act : Bool → Bool) (state : Bool) :
    act (act (act state)) = act state := by
  cases state <;> cases low : act false <;> cases high : act true <;> simp only [low,high]

/-- One period of a Boolean-driven recurrence acts by an endomap on
two states. After at most one block its order divides two. -/
theorem boolRecurrence_periodic (tick : Nat → Bool → Bool) (trace : Nat → Bool)
    (step : ∀ t, trace (t+1) = tick t (trace t)) (start period : Nat)
    (repeats : ∀ t, start ≤ t → tick (t+period) = tick t)
    (t : Nat) (late : start+period ≤ t) :
    trace (t+(period+period)) = trace t := by
  let before := t-period
  have mature : start ≤ before := by dsimp [before]; omega
  have ready : start ≤ before+period := by omega
  let act := boolBlock tick before period
  have one : trace (before+period) = act (trace before) :=
    boolBlock_exact tick trace step before period
  have two : trace (before+period+period) = act (trace (before+period)) := by
    rw [boolBlock_exact tick trace step (before+period) period,
      boolBlock_shift tick start period repeats before period mature]
  have three : trace (before+period+period+period) = act (trace (before+period+period)) := by
    rw [boolBlock_exact tick trace step (before+period+period) period,
      boolBlock_shift tick start period repeats (before+period) period ready,
      boolBlock_shift tick start period repeats before period mature]
  have whereAt : before+period = t := by dsimp [before]; omega
  have whereLater : before+period+period+period = t+(period+period) := by omega
  rw [← whereLater,three,two,one,boolTriple act (trace before)]
  rw [← one,whereAt]


/-- Depth zero follows the first affected vertical level on the lower
side of the initially live horizontal row. -/
def uniformMoving (high : Bool) (t : Nat) (d : Int) : Bool :=
  iterate (uniformStep high) t (fun y => y == 0) (-(t : Int)+d)

theorem uniformMoving_step (high : Bool) (t : Nat) (d : Int) :
    uniformMoving high (t+1) d = uniformLocal high
      (uniformMoving high t (d-2)) (uniformMoving high t (d-1)) (uniformMoving high t d) := by
  unfold uniformMoving
  rw [iterate]
  unfold uniformStep
  rw [show -(↑(t+1 : Nat) : Int)+d-1 = -(t : Int)+(d-2) by omega,
    show -(↑(t+1 : Nat) : Int)+d = -(t : Int)+(d-1) by omega]
  rw [show -(t : Int)+(d-1)+1 = -(t : Int)+d by omega]

theorem uniformMoving_ahead (high : Bool) (t : Nat) (d : Int) (ahead : d < 0) :
    uniformMoving high t d = false := by
  unfold uniformMoving
  rw [← uniformRow_planar high 0 t 0]
  exact beforeFront (planarRule high) (by cases high <;> rfl) 0 _ (by
    intro point low
    have absent : point.2 ≠ 0 := by omega
    simp [rowSeed,beq_eq_false_iff_ne.mpr absent]) t (0,-(t : Int)+d) (by
      change -(t : Int)+d < 0-t
      omega)

theorem uniformMoving_front (high : Bool) (t : Nat) : uniformMoving high t 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [uniformMoving_step,uniformMoving_ahead high t _ (by decide),
      uniformMoving_ahead high t _ (by decide),ih]
    cases high <;> rfl

/-- A fixed depth is eventually periodic in the moving coordinates.
The bound only depends on the queried depth, not on the age or a board. -/
theorem uniformMoving_periodic (high : Bool) (d t : Nat) (late : 2^d-1 ≤ t) :
    uniformMoving high (t+2^d) d = uniformMoving high t d := by
  induction d using Nat.strongRecOn generalizing t with
  | ind d ih =>
    cases d with
    | zero =>
      simp only [Int.ofNat_zero,uniformMoving_front]
    | succ p =>
      let period := 2^p
      let tick (n : Nat) := uniformLocal high (uniformMoving high n ((p : Int)-1))
        (uniformMoving high n p)
      let trace (n : Nat) := uniformMoving high n (p+1 : Nat)
      have step (n : Nat) : trace (n+1) = tick n (trace n) := by
        dsimp only [trace,tick]
        rw [uniformMoving_step,
          show (↑(p+1 : Nat) : Int)-2 = (p : Int)-1 by omega,
          show (↑(p+1 : Nat) : Int)-1 = (p : Int) by omega]
      have repeatsTick (n : Nat) (ready : period-1 ≤ n) : tick (n+period) = tick n := by
        have front := ih p (by omega) n ready
        have back : uniformMoving high (n+period) ((p : Int)-1) =
            uniformMoving high n ((p : Int)-1) := by
          cases p with
          | zero => rw [uniformMoving_ahead high _ _ (by decide),uniformMoving_ahead high _ _ (by decide)]
          | succ q =>
            have count : period = 2^q+2^q := by dsimp [period]; rw [Nat.pow_succ,Nat.mul_two]
            have nonzero : 0 < 2^q := Nat.two_pow_pos q
            have pq : 2^q-1 ≤ n := by omega
            have older := ih q (by omega)
            rw [show (↑(q+1 : Nat) : Int)-1 = (q : Int) by omega,
              count,← Nat.add_assoc,older _ (by omega : 2^q-1 ≤ n+2^q),older _ pq]
        simp only [tick,period] at *
        rw [back,front]
      have twice : (2^(p+1) : Nat) = period+period := by dsimp [period]; rw [Nat.pow_succ,Nat.mul_two]
      have positive : 0 < period := Nat.two_pow_pos p
      have endClock : period-1+period ≤ t := by omega
      rw [twice]
      exact boolRecurrence_periodic tick trace step (period-1) period repeatsTick t endClock


/-- A large age reduces into one fixed period after the transient. -/
def uniformReducedAge (d t : Nat) : Nat :=
  let p := 2^d
  if t < p-1 then t else p-1+(t-(p-1))%p

theorem uniformReducedAge_bound (d t : Nat) : uniformReducedAge d t < 2^d+2^d-1 := by
  unfold uniformReducedAge
  dsimp only
  have positive := Nat.two_pow_pos d
  split
  · omega
  · have bound := Nat.mod_lt (t-(2^d-1)) positive
    omega

theorem uniformReducedAge_exact (high : Bool) (d t : Nat) :
    uniformMoving high (uniformReducedAge d t) d = uniformMoving high t d := by
  unfold uniformReducedAge
  dsimp only
  split
  · rfl
  · rename_i after
    let p := 2^d
    let start := p-1
    let base := start+(t-start)%p
    have ready : p-1 ≤ base := by dsimp [base,start]; omega
    have cut : base+(t-start)/p*p = t := by
      dsimp only [base]
      rw [Nat.add_assoc,Nat.mul_comm ((t-start)/p) p,Nat.mod_add_div]
      change start + (t-start) = t
      dsimp [start,p] at *
      omega
    have repeatBlocks (n : Nat) :
        uniformMoving high (base+n*p) d = uniformMoving high base d := by
      induction n with
      | zero => rw [Nat.zero_mul,Nat.add_zero]
      | succ n ih =>
        rw [Nat.succ_mul,← Nat.add_assoc,uniformMoving_periodic high d (base+n*p) (by omega),ih]
    change uniformMoving high base d = uniformMoving high t d
    rw [← cut]
    exact (repeatBlocks ((t-start)/p)).symm

private theorem uniformColumns_same (high : Bool) (width time : Nat) (x : Int) :
    movingLayerColumn high (fun _ => true) 0 width time x =
      movingLayerColumn high (fun _ => true) 0 width time 0 := by
  apply Vector.ext
  intro d fits
  let i : Fin width := ⟨d,fits⟩
  rw [movingLayerColumn_read high _ 0 width time x i,
    movingLayerColumn_read high _ 0 width time 0 i,
    uniformRow_planar,uniformRow_planar]

private def uniformColumns (high : Bool) (width time : Nat) : Vector Bool width :=
  Nat.repeat (fun col => layerColumnStep high col col col) time
    (Vector.ofFn fun i => i.val == 0)

private theorem uniformColumns_exact (high : Bool) (width time : Nat) :
    uniformColumns high width time = movingLayerColumn high (fun _ => true) 0 width time 0 := by
  induction time with
  | zero =>
    apply Vector.ext
    intro d fits
    rw [movingLayerColumn_read high _ 0 width 0 0 ⟨d,fits⟩]
    by_cases front : d = 0
    · subst d
      simp [uniformColumns,Nat.repeat,evolve,rowSeed]
    · have other : (0-(0 : Nat)+(d : Nat) : Int) ≠ 0 := by omega
      simp only [uniformColumns,Nat.repeat,Vector.getElem_ofFn,evolve,rowSeed,beq_eq_false_iff_ne.mpr other,
        beq_eq_false_iff_ne.mpr front,Bool.and_true]
  | succ t ih =>
    unfold uniformColumns at ih ⊢
    rw [Nat.repeat,ih,movingLayerColumn_step,uniformColumns_same high width t (0-1),
      uniformColumns_same high width t (0+1)]

/-- The evaluator stores one Boolean per depth and performs no updates
beyond the reduced age, even for a very large requested time. -/
def readUniformMoving (high : Bool) (d t : Nat) : Bool :=
  (uniformColumns high (d+1) (uniformReducedAge d t))[d]

theorem readUniformMoving_planar (high : Bool) (d t : Nat) (x : Int) :
    readUniformMoving high d t =
      evolve (planarRule high) t (rowSeed 0 (fun _ => true)) (x,-(t : Int)+d) := by
  unfold readUniformMoving
  rw [uniformColumns_exact,movingLayerColumn_read high _ 0 (d+1) _ 0 ⟨d,by omega⟩,
    uniformRow_planar,uniformRow_planar]
  simp only [Int.zero_sub]
  exact uniformReducedAge_exact high d t


private theorem uniformNine_repeat (high : Bool) (base period : Nat)
    (cycleStart : uniformColumns high 9 (base+period) = uniformColumns high 9 base) (offset : Nat) :
    uniformColumns high 9 (base+period+offset) = uniformColumns high 9 (base+offset) := by
  induction offset with
  | zero => exact cycleStart
  | succ n ih =>
    unfold uniformColumns at ih ⊢
    rw [Nat.add_succ,Nat.add_succ,Nat.repeat,Nat.repeat,ih]

/-- The ninth uniform line admits a direct read, with only a residue
test in Life and a transient threshold in HighLife. -/
def readUniformNinth (high : Bool) (t : Nat) : Bool :=
  if high then decide (4 ≤ t) else decide (4 ≤ t%8)

private theorem readUniformNinth_column (high : Bool) (t : Nat) :
    readUniformNinth high t = (uniformColumns high 9 t)[8] := by
  cases high with
  | false =>
    have cycle : uniformColumns false 9 (0+8) = uniformColumns false 9 0 := by decide +kernel
    have small : ∀ i : Fin 8, readUniformNinth false i.val = (uniformColumns false 9 i.val)[8] := by decide +kernel
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases early : t < 8
      · exact small ⟨t,early⟩
      · have shift := uniformNine_repeat false 0 8 cycle (t-8)
        have eq : 0+8+(t-8) = t := by omega
        rw [eq,Nat.zero_add] at shift
        rw [shift,← ih (t-8) (by omega)]
        unfold readUniformNinth
        have same : t%8 = (t-8)%8 := by omega
        simp only [Bool.false_eq_true,if_false,same]
  | true =>
    have cycle : uniformColumns true 9 (4+2) = uniformColumns true 9 4 := by decide +kernel
    have small : ∀ i : Fin 6, readUniformNinth true i.val = (uniformColumns true 9 i.val)[8] := by decide +kernel
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases early : t < 6
      · exact small ⟨t,early⟩
      · have shift := uniformNine_repeat true 4 2 cycle (t-6)
        rw [show 4+2+(t-6) = t by omega,show 4+(t-6) = t-2 by omega] at shift
        rw [shift,← ih (t-2) (by omega)]
        simp only [readUniformNinth,if_true,decide_eq_true (show 4 ≤ t by omega),
          decide_eq_true (show 4 ≤ t-2 by omega)]

theorem readUniformNinth_planar (high : Bool) (t : Nat) (x : Int) :
    readUniformNinth high t = evolve (planarRule high) t (rowSeed 0 (fun _ => true)) (x,-(t : Int)+8) := by
  rw [readUniformNinth_column,uniformColumns_exact,
    movingLayerColumn_read high _ 0 9 t 0 ⟨8,by decide⟩,uniformRow_planar,uniformRow_planar]
  simp only [Int.zero_sub,Fin.val_mk,show ((8 : Nat) : Int) = 8 by rfl]


end CVLab.PeriodicColumns
