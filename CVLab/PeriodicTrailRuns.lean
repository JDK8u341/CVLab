import CVLab.PeriodicFrontBand

namespace CVLab.PeriodicColumns

/-- Both moving rows, viewed as signals on the integer line. -/
abbrev MovingRows := (Int → Bool) × (Int → Bool)

def movingTick (band : MovingRows) : MovingRows :=
  (rowErode band.1,trailStep band.1 band.2)

def movingSeed (row : Int → Bool) : MovingRows := (row,fun _ => false)

def movingReplay (row : Int → Bool) (t : Nat) : MovingRows :=
  iterate movingTick t (movingSeed row)

def liveInterval (lo hi : Int) (x : Int) : Bool := decide (lo ≤ x ∧ x ≤ hi)

def endpointPair (lo hi : Int) (x : Int) : Bool := decide (x = lo ∨ x = hi)

@[simp] theorem erode_interval (a b : Int) :
    rowErode (liveInterval a b) = liveInterval (a+1) (b-1) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [rowErode,liveInterval,Bool.and_eq_true,decide_eq_true_eq]
  omega

private theorem trail_from_seed (a b : Int) :
    trailStep (liveInterval a b) (fun _ => false) = liveInterval (a+1) (b-1) := by
  rw [blankBack_trailStep,erode_interval]

theorem trail_from_pair (a b : Int) (wide : a+8 ≤ b) :
    trailStep (liveInterval a b) (liveInterval a b) = endpointPair a b := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [trailStep,life,bit,liveInterval,endpointPair,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true,if_false,Nat.add_zero]
  repeat' first | omega | split

theorem trail_after_pair (a b : Int) (wide : a+8 ≤ b) :
    trailStep (liveInterval (a+1) (b-1)) (endpointPair a b) = liveInterval (a+1) (b-1) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [trailStep,life,bit,liveInterval,endpointPair,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true,if_false,Nat.add_zero]
  repeat' first | omega | split

theorem trail_after_thick (a b : Int) (wide : a+8 ≤ b) :
    trailStep (liveInterval (a+2) (b-2)) (liveInterval (a+1) (b-1)) = endpointPair (a+1) (b-1) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [trailStep,life,bit,liveInterval,endpointPair,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true,if_false,Nat.add_zero]
  repeat' first | omega | split

theorem trail_reset (a b : Int) (wide : a+8 ≤ b) :
    trailStep (liveInterval (a+3) (b-3)) (endpointPair (a+1) (b-1)) = liveInterval (a+4) (b-4) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [trailStep,life,bit,liveInterval,endpointPair,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true,if_false,Nat.add_zero]
  repeat' first | omega | split

/-- In the wide phase, four ticks translate both interval ends inwards by
four and restore identical leading and trailing rows. -/
theorem moving_four (a b : Int) (wide : a+8 ≤ b) :
    iterate movingTick 4 (liveInterval a b,liveInterval a b) =
      (liveInterval (a+4) (b-4),liveInterval (a+4) (b-4)) := by
  have left₂ : a+1+1 = a+2 := by omega
  have left₃ : a+2+1 = a+3 := by omega
  have left₄ : a+3+1 = a+4 := by omega
  have right₂ : b-1-1 = b-2 := by omega
  have right₃ : b-2-1 = b-3 := by omega
  have right₄ : b-3-1 = b-4 := by omega
  simp only [iterate,movingTick,erode_interval,left₂,left₃,left₄,right₂,right₃,right₄,
    trail_from_pair _ _ wide,trail_after_pair _ _ wide,trail_after_thick _ _ wide,trail_reset _ _ wide]

theorem iterate_split {α : Type} (f : α → α) (u v : Nat) (seed : α) :
    iterate f (u+v) seed = iterate f v (iterate f u seed) := by
  induction v with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,iterate,iterate,ih]

def pairedInterval (a b : Int) : MovingRows := (liveInterval a b,liveInterval a b)

theorem iterate_interval_cycles {α : Type} (tick : α → α) (interval : Int → Int → α)
    (four : ∀ a b, a+8 ≤ b → iterate tick 4 (interval a b) = interval (a+4) (b-4))
    (a b : Int) (n : Nat) (wide : n = 0 ∨ (8 : Int)*(n : Int) ≤ b-a) :
    iterate tick (4*n) (interval a b) =
      interval (a+4*(n : Int)) (b-4*(n : Int)) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    have next : (8 : Int)*((n+1 : Nat) : Int) ≤ b-a := wide.resolve_left (by omega)
    have oldWide : n = 0 ∨ (8 : Int)*(n : Int) ≤ b-a := .inr (by omega)
    have room : (a+4*(n : Int))+8 ≤ b-4*(n : Int) := by omega
    rw [Nat.mul_succ,iterate_split,ih oldWide,four _ _ room]
    have lo : a+4*(n : Int)+4 = a+4*((n+1 : Nat) : Int) := by omega
    have hi : b-4*(n : Int)-4 = b-4*((n+1 : Nat) : Int) := by omega
    rw [lo,hi]

private theorem moving_cycles (a b : Int) (n : Nat) (wide : n = 0 ∨ (8 : Int)*(n : Int) ≤ b-a) :
    iterate movingTick (4*n) (pairedInterval a b) =
      pairedInterval (a+4*(n : Int)) (b-4*(n : Int)) :=
  iterate_interval_cycles movingTick pairedInterval moving_four a b n wide

def SupportedOn (band : MovingRows) (a b : Int) : Prop :=
  ∀ x, x < a ∨ b < x → band.1 x = false ∧ band.2 x = false

theorem moving_supported (band : MovingRows) (a b : Int) (h : SupportedOn band a b) :
    SupportedOn (movingTick band) a b := by
  intro x outside
  obtain ⟨f0,b0⟩ := h x outside
  refine ⟨by simp [movingTick,rowErode,f0],?_⟩
  change trailStep band.1 band.2 x = false
  rcases outside with below | above
  · obtain ⟨f1,b1⟩ := h (x-1) (.inl (by omega))
    simp only [trailStep,f0,b0,f1,b1]
    cases band.1 (x+1) <;> cases band.2 (x+1) <;> decide
  · obtain ⟨f1,b1⟩ := h (x+1) (.inr (by omega))
    simp only [trailStep,f0,b0,f1,b1]
    cases band.1 (x-1) <;> cases band.2 (x-1) <;> decide

/-- Replay cannot introduce live sites outside an initial interval on the moving rows. -/
theorem replay_supported (band : MovingRows) (a b : Int) (within : SupportedOn band a b) (t : Nat) :
    SupportedOn (iterate movingTick t band) a b := by
  induction t with
  | zero => exact within
  | succ n ih => exact moving_supported _ a b ih

private theorem leading_iterate (band : MovingRows) (t : Nat) :
    (iterate movingTick t band).1 = iterate rowErode t band.1 := by
  induction t with
  | zero => rfl
  | succ n ih => rw [iterate,iterate]; exact congrArg rowErode ih

private theorem blank_iterate (back : Int → Bool) (t : Nat) :
    iterate movingTick t (fun _ => false,back) = (fun _ => false,iterate rowErode t back) := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [iterate,ih,iterate]
    simp only [movingTick,blankFront_trailStep]
    rfl

theorem narrow_dies (a b : Int) (n : Nat) (short : b < a+8) (late : 8 ≤ n) :
    iterate movingTick n (pairedInterval a b) = (fun _ => false,fun _ => false) := by
  let seed := pairedInterval a b
  let half := iterate movingTick 4 seed
  have extent : SupportedOn seed a b := by
    intro x outside
    have absent : ¬(a ≤ x ∧ x ≤ b) := by omega
    simp [seed,pairedInterval,liveInterval,absent]
  have first : half.1 = fun _ => false := by
    funext x
    apply Bool.eq_false_iff.mpr
    intro yes
    rw [show half = iterate movingTick 4 seed by rfl,leading_iterate,iterate_rowErode] at yes
    have l := yes (x-4) (by omega) (by omega)
    have r := yes (x+4) (by omega) (by omega)
    simp only [seed,pairedInterval,liveInterval,decide_eq_true_eq] at l r
    omega
  have both : half = (fun _ => false,half.2) := Prod.ext first rfl
  have size : n = 4+(n-4) := by omega
  rw [size,iterate_split]
  change iterate movingTick (n-4) half = _
  rw [both,blank_iterate]
  refine Prod.ext rfl ?_
  change iterate rowErode (n-4) half.2 = fun _ => false
  funext x
  apply Bool.eq_false_iff.mpr
  intro yes
  rw [iterate_rowErode] at yes
  have within := replay_supported seed a b extent 4
  have disjoint : x-4 < a ∨ b < x+4 := by omega
  rcases disjoint with below | above
  · have contradicts := (within (x-4) (.inl below)).2
    rw [yes (x-4) (by omega) (by omega)] at contradicts
    contradiction
  · have contradicts := (within (x+4) (.inr above)).2
    rw [yes (x+4) (by omega) (by omega)] at contradicts
    contradiction

structure TrailCheckpoint where
  lo : Int
  hi : Int
  remain : Nat
  cycles : Nat

/-- The interval left after the first tick and the maximal safe four-tick jump. -/
def trailCheckpoint (lo hi : Int) (t : Nat) : TrailCheckpoint :=
  let a := lo+1
  let b := hi-1
  let cycles := min ((t-1)/4) ((b-a).toNat/8)
  ⟨a+4*(cycles : Int),b-4*(cycles : Int),t-(1+4*cycles),cycles⟩

theorem trailCheckpoint_wide (lo hi : Int) (t : Nat)
    (wide : (trailCheckpoint lo hi t).lo+8 ≤ (trailCheckpoint lo hi t).hi) :
    (trailCheckpoint lo hi t).remain < 4 := by
  let a := lo+1
  let b := hi-1
  let cycles := min ((t-1)/4) ((b-a).toNat/8)
  change a+4*(cycles : Int)+8 ≤ b-4*(cycles : Int) at wide
  change t-(1+4*cycles) < 4
  have extra : cycles < (b-a).toNat/8 := by omega
  have timeBound : cycles = (t-1)/4 := by
    dsimp only [cycles] at extra ⊢
    omega
  omega

/-- Replay the bounded suffix of a second-line checkpoint. -/
def TrailCheckpoint.trail (step : TrailCheckpoint) (x : Int) : Bool :=
  if 8 ≤ step.remain then false else
    (iterate movingTick step.remain (pairedInterval step.lo step.hi)).2 x

/-- Read one isolated run using a closed four-phase jump followed by a
short replay. A remainder of at least eight is already extinct. -/
def readRun (lo hi : Int) (t : Nat) (x : Int) : Bool :=
  if t = 0 then false else (trailCheckpoint lo hi t).trail x

theorem readRun_exact (lo hi : Int) (t : Nat) (x : Int) :
    readRun lo hi t x = (movingReplay (liveInterval lo hi) t).2 x := by
  by_cases zero : t = 0
  · simp [zero,readRun,movingReplay,movingSeed,iterate]
  · let a := lo+1
    let b := hi-1
    let cycles := min ((t-1)/4) ((b-a).toNat/8)
    let remain := t-(1+4*cycles)
    have timeLimit : cycles ≤ (t-1)/4 := Nat.min_le_left ..
    have spaceLimit : cycles ≤ (b-a).toNat/8 := Nat.min_le_right ..
    have next : t = 1+4*cycles+remain := by dsimp [remain]; omega
    have enough : cycles = 0 ∨ (8 : Int)*(cycles : Int) ≤ b-a := by omega
    have first : iterate movingTick 1 (movingSeed (liveInterval lo hi)) = pairedInterval a b := by
      unfold movingSeed pairedInterval
      simp only [iterate,movingTick,erode_interval,trail_from_seed,a,b]
    have actual : movingReplay (liveInterval lo hi) t =
        iterate movingTick remain (pairedInterval (a+4*(cycles : Int)) (b-4*(cycles : Int))) := by
      unfold movingReplay
      rw [next,iterate_split movingTick (1+4*cycles) remain,iterate_split movingTick 1 (4*cycles),
        first,moving_cycles a b cycles enough]
    simp only [readRun,if_neg zero]
    change (if 8 ≤ remain then false else
      (iterate movingTick remain
        (pairedInterval (a+4*(cycles : Int)) (b-4*(cycles : Int)))).2 x) = _
    rw [actual]
    by_cases late : 8 ≤ remain
    · have maxCycles : cycles = (b-a).toNat/8 := by
        have moreTime : (b-a).toNat/8 ≤ (t-1)/4 := by
          apply Nat.le_of_not_gt
          intro forbidden
          have least : cycles = (t-1)/4 := Nat.min_eq_left (by omega)
          omega
        exact Nat.min_eq_right moreTime
      have terminal : b-4*(cycles : Int) < a+4*(cycles : Int)+8 := by omega
      rw [if_pos late,narrow_dies _ _ remain terminal late]
    · rw [if_neg late]

/-- A live trailing read is at least `t-7` columns from both original run ends. -/
theorem readRun_margin (lo hi : Int) (t : Nat) (x : Int) (lit : readRun lo hi t x = true) :
    lo+(t : Int)-7 ≤ x ∧ x ≤ hi-(t : Int)+7 := by
  unfold readRun at lit
  split at lit
  · contradiction
  · unfold TrailCheckpoint.trail at lit
    split at lit
    · contradiction
    · rename_i within
      let step := trailCheckpoint lo hi t
      have support : SupportedOn (pairedInterval step.lo step.hi) step.lo step.hi := by
        intro z outside
        simp [pairedInterval,liveInterval,show ¬ (step.lo ≤ z ∧ z ≤ step.hi) by omega]
      have inside : step.lo ≤ x ∧ x ≤ step.hi := by
        apply Classical.byContradiction
        intro out
        have off := (replay_supported _ _ _ support step.remain x (by omega)).2
        change (iterate movingTick step.remain (pairedInterval step.lo step.hi)).2 x = true at lit
        rw [off] at lit
        contradiction
      let cycles := min ((t-1)/4) ((hi-1-(lo+1)).toNat/8)
      have time : cycles ≤ (t-1)/4 := Nat.min_le_left ..
      have short : ¬ 8 ≤ t-(1+4*cycles) := within
      change lo+1+4*(cycles : Int) ≤ x ∧ x ≤ hi-1-4*(cycles : Int) at inside
      omega

theorem moving_front_dead (row : Int → Bool) (t : Nat) (x z : Int)
    (dead : row z = false) (lo : x-t ≤ z) (hi : z ≤ x+t) :
    (movingReplay row t).1 x = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  rw [movingReplay,leading_iterate,iterate_rowErode] at live
  have atHole := live z lo hi
  simp [movingSeed,dead] at atHole

/-- A hole of the seed line stays dead on both moving rows at every age.
In particular one hole suffices to separate adjacent live runs. -/
theorem moving_dead (row : Int → Bool) (z : Int) (dead : row z = false) (t : Nat) :
    (movingReplay row t).1 z = false ∧ (movingReplay row t).2 z = false := by
  refine ⟨moving_front_dead row t z z dead (by omega) (by omega),?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    change trailStep (movingReplay row t).1 (movingReplay row t).2 z = false
    cases t with
    | zero =>
      change trailStep row (fun _ => false) z = false
      simp only [trailStep,dead]
      cases row (z-1) <;> cases row (z+1) <;> decide
    | succ t =>
      have f0 := moving_front_dead row (t+1) z z dead (by omega) (by omega)
      have fL := moving_front_dead row (t+1) (z-1) z dead (by omega) (by omega)
      have fR := moving_front_dead row (t+1) (z+1) z dead (by omega) (by omega)
      simp only [trailStep,f0,fL,fR,ih]
      cases (movingReplay row (t+1)).2 (z-1) <;>
        cases (movingReplay row (t+1)).2 (z+1) <;> decide

/-- After the first tick, the separating hole also erases its two
neighbors on both outward moving rows. -/
theorem moving_near_dead (row : Int → Bool) (z : Int) (dead : row z = false) (t : Nat)
    (x : Int) (lo : z-1 ≤ x) (hi : x ≤ z+1) :
    (movingReplay row (t+1)).1 x = false ∧ (movingReplay row (t+1)).2 x = false := by
  have front (n : Nat) (pos : 0 < n) (y : Int) (lower : z-1 ≤ y) (upper : y ≤ z+1) :=
    moving_front_dead row n y z dead (by omega) (by omega)
  refine ⟨front _ (by omega) x lo hi,?_⟩
  induction t with
  | zero =>
    change trailStep row (fun _ => false) x = false
    rw [blankBack_trailStep]
    exact front 1 (by omega) x lo hi
  | succ t ih =>
    change trailStep (movingReplay row (t+1)).1 (movingReplay row (t+1)).2 x = false
    have f0 := front (t+1) (by omega) x lo hi
    have fz := (moving_dead row z dead (t+1)).1
    have bz := (moving_dead row z dead (t+1)).2
    rcases (show x = z-1 ∨ x = z ∨ x = z+1 by omega) with edge | edge | edge
    · have adj : x+1 = z := by omega
      simp only [trailStep,f0,ih,adj,fz,bz]
      cases (movingReplay row (t+1)).1 (x-1) <;>
        cases (movingReplay row (t+1)).2 (x-1) <;> decide
    · have later := (moving_dead row z dead (t+2)).2
      subst x
      exact later
    · have adj : x-1 = z := by omega
      simp only [trailStep,f0,ih,adj,fz,bz]
      cases (movingReplay row (t+1)).1 (x+1) <;>
        cases (movingReplay row (t+1)).2 (x+1) <;> decide

theorem moving_front_seed (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (movingReplay row t).1 x = evolve rule t (rowSeed origin row) (x,origin-t) := by
  apply Bool.eq_iff_iff.mpr
  rw [movingReplay,leading_iterate,iterate_rowErode,rowSeed_front rule supported]
  rfl

theorem moving_trail_seed (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (origin : Int) (t : Nat) (x : Int) :
    (movingReplay row t).2 x = evolve rule t (rowSeed origin row) (x,origin-t+1) := by
  induction t generalizing x with
  | zero =>
    have different : origin+1 ≠ origin := by omega
    simp [movingReplay,iterate,movingSeed,evolve,rowSeed,beq_eq_false_iff_ne.mpr different]
  | succ t ih =>
    have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> rfl
    have blank (site : Point) (outside : site.2 < origin) : rowSeed origin row site = false := by
      simp [rowSeed,beq_eq_false_iff_ne.mpr (by omega : site.2 ≠ origin)]
    have outside (z : Int) : evolve rule t (rowSeed origin row) (z,origin-t-1) = false :=
      beforeFront rule quiet origin _ blank t _ (by change origin-t-1 < origin-t; omega)
    change trailStep (movingReplay row t).1 (movingReplay row t).2 x = _
    rw [show origin-((t+1 : Nat) : Int)+1 = origin-t by omega,evolve,step_trail rule supported _ _ _ outside]
    rw [funext (moving_front_seed rule supported row origin t),funext ih]

/-- Both moving rows over an isolated live run are determined by the
endpoints of that run. The initial row beyond its two holes is arbitrary. -/
theorem moving_isolate (row : Int → Bool) (a b : Int)
    (live : ∀ x, a ≤ x → x ≤ b → row x = true)
    (left : row (a-1) = false) (right : row (b+1) = false)
    (t : Nat) (x : Int) (lo : a ≤ x) (hi : x ≤ b) :
    (movingReplay row t).1 x = (movingReplay (liveInterval a b) t).1 x ∧
    (movingReplay row t).2 x = (movingReplay (liveInterval a b) t).2 x := by
  induction t generalizing x with
  | zero =>
    exact ⟨by simpa [movingReplay,movingSeed,iterate,liveInterval,lo,hi] using live x lo hi,rfl⟩
  | succ t ih =>
    let run := liveInterval a b
    have agrees (z : Int) (l : a-1 ≤ z) (r : z ≤ b+1) :
        (movingReplay row t).1 z = (movingReplay run t).1 z ∧
        (movingReplay row t).2 z = (movingReplay run t).2 z := by
      by_cases inRun : a ≤ z ∧ z ≤ b
      · exact ih z inRun.1 inRun.2
      · have edge : z = a-1 ∨ z = b+1 := by omega
        have actual : row z = false := by rcases edge with rfl | rfl <;> assumption
        have isolated : run z = false := by
          simp [run,liveInterval,inRun]
        obtain ⟨f,b⟩ := moving_dead row z actual t
        obtain ⟨g,c⟩ := moving_dead run z isolated t
        exact ⟨f.trans g.symm,b.trans c.symm⟩
    obtain ⟨fL,bL⟩ := agrees (x-1) (by omega) (by omega)
    obtain ⟨f0,b0⟩ := agrees x (by omega) (by omega)
    obtain ⟨fR,bR⟩ := agrees (x+1) (by omega) (by omega)
    change rowErode (movingReplay row t).1 x = rowErode (movingReplay run t).1 x ∧
      trailStep (movingReplay row t).1 (movingReplay row t).2 x =
        trailStep (movingReplay run t).1 (movingReplay run t).2 x
    simp only [rowErode,trailStep,fL,f0,fR,bL,b0,bR,and_self]

theorem moving_periodic_trail {p : Nat} (row : Row p) (t : Nat) :
    (movingReplay (fun z => row (residue p z)) t).2 = trailingRow row (fun _ => false) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have front : (movingReplay (fun z => row (residue p z)) t).1 = leadingRow row t := by
      funext x
      rw [movingReplay,leading_iterate]
      exact Bool.eq_iff_iff.mpr ((iterate_rowErode t _ x).trans (leadingRow_iff row t x).symm)
    change trailStep (movingReplay (fun z => row (residue p z)) t).1
      (movingReplay (fun z => row (residue p z)) t).2 = _
    rw [trailingRow,front,ih]

theorem moving_full (t : Nat) :
    movingReplay (fun _ => true) t = (fun _ => true,fun _ => t % 2 == 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change movingTick (movingReplay (fun _ => true) t) = _
    rw [ih]
    refine Prod.ext rfl ?_
    funext x
    change trailStep (fun _ => true) (fun _ => t % 2 == 1) x = ((t+1) % 2 == 1)
    by_cases odd : t % 2 = 1
    · have even : (t+1) % 2 = 0 := by omega
      simp [trailStep,odd,even,life,bit]
    · have even : t % 2 = 0 := by omega
      have next : (t+1) % 2 = 1 := by omega
      simp [trailStep,even,next,life,bit]

def leftDistance {p : Nat} (x : Int) (i : Fin (p+1)) : Int :=
  (x-(i.val : Int)) % ((p+1 : Nat) : Int)

def rightDistance {p : Nat} (x : Int) (i : Fin (p+1)) : Int :=
  ((i.val : Int)-x) % ((p+1 : Nat) : Int)

theorem residue_leftDistance {p : Nat} (x : Int) (i : Fin (p+1)) :
    residue p (x-leftDistance x i) = i := by
  apply Fin.ext
  apply Int.ofNat.inj
  change ((residue p (x-leftDistance x i)).val : Int) = (i.val : Int)
  rw [residue_value,leftDistance,Int.sub_emod_emod,
    show x-(x-(i.val : Int)) = i.val by omega,Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]

theorem residue_rightDistance {p : Nat} (x : Int) (i : Fin (p+1)) :
    residue p (x+rightDistance x i) = i := by
  apply Fin.ext
  apply Int.ofNat.inj
  change ((residue p (x+rightDistance x i)).val : Int) = (i.val : Int)
  rw [residue_value,rightDistance,Int.add_emod_emod,
    show x+((i.val : Int)-x) = i.val by omega,Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]

theorem nonneg_emod_le (a n : Int) (nonneg : 0 ≤ a) (pos : 0 < n) : a%n ≤ a := by
  have q := Int.ediv_nonneg nonneg (by omega : 0 ≤ n)
  have product := Int.mul_nonneg (by omega : 0 ≤ n) q
  have division := Int.emod_add_ediv a n
  omega

structure DeadDistance {p : Nat} (row : Row p) (measure : Fin (p+1) → Int) (distance : Int) : Prop where
  nonneg : 0 ≤ distance
  attained : ∃ i, row i = false ∧ distance = measure i
  least : ∀ i, row i = false → distance ≤ measure i

def readTrailDistances (left right : Int) (t : Nat) (x : Int) : Bool :=
  if left = 0 ∨ right = 0 then false else readRun (x-left+1) (x+right-1) t x

theorem deadDistance_bounds {p : Nat} (row : Row p) (x left right : Int)
    (leftNear : DeadDistance row (leftDistance x) left)
    (rightNear : DeadDistance row (rightDistance x) right) :
    row (residue p (x-left)) = false ∧ row (residue p (x+right)) = false ∧
    (∀ z, x-left+1 ≤ z → z ≤ x+right-1 → row (residue p z) = true) := by
  let signal := fun z => row (residue p z)
  let a := x-left+1
  let b := x+right-1
  let period : Int := (p+1 : Nat)
  have pos : 0 < period := by dsimp [period]; omega
  obtain ⟨i,leftHole,atLeft⟩ := leftNear.attained
  obtain ⟨j,rightHole,atRight⟩ := rightNear.attained
  have leftDead : signal (x-left) = false := by
    simpa only [signal,atLeft,residue_leftDistance] using leftHole
  have rightDead : signal (x+right) = false := by
    simpa only [signal,atRight,residue_rightDistance] using rightHole
  have clear (z : Int) (lo : a ≤ z) (hi : z ≤ b) : signal z = true := by
    cases dead : signal z with
    | true => rfl
    | false =>
      exfalso
      have zMod := residue_value p z
      change ((residue p z).val : Int) = z % period at zMod
      by_cases side : z ≤ x
      · have near := leftNear.least (residue p z) dead
        change left ≤ (x-((residue p z).val : Int))%period at near
        rw [zMod,Int.sub_emod_emod] at near
        have fit := nonneg_emod_le (x-z) period (by omega) pos
        dsimp only [a] at lo
        omega
      · have near := rightNear.least (residue p z) dead
        change right ≤ (((residue p z).val : Int)-x)%period at near
        rw [zMod,Int.emod_sub_emod] at near
        have fit := nonneg_emod_le (z-x) period (by omega) pos
        dsimp only [b] at hi
        omega
  exact ⟨leftDead,rightDead,clear⟩

/-- A pair of nearest-hole certificates suffices for a sparse trail read. -/
theorem readTrailDistances_exact {p : Nat} (row : Row p) (x : Int) (t : Nat) (left right : Int)
    (leftNear : DeadDistance row (leftDistance x) left)
    (rightNear : DeadDistance row (rightDistance x) right) :
    readTrailDistances left right t x = trailingRow row (fun _ => false) t x := by
  rw [← moving_periodic_trail]
  let signal := fun z => row (residue p z)
  let a := x-left+1
  let b := x+right-1
  obtain ⟨leftDead,rightDead,clear⟩ := deadDistance_bounds row x left right leftNear rightNear
  change (if left = 0 ∨ right = 0 then false else readRun a b t x) = (movingReplay signal t).2 x
  split
  · rename_i onHole
    have dead : signal x = false := by
      rcases onHole with isLeft | isRight
      · simpa [signal,isLeft] using leftDead
      · simpa [signal,isRight] using rightDead
    exact (moving_dead signal x dead t).2.symm
  · rename_i offHoles
    have l : a-1 = x-left := by dsimp [a]; omega
    have r : b+1 = x+right := by dsimp [b]; omega
    have leftNonneg := leftNear.nonneg
    have rightNonneg := rightNear.nonneg
    rw [readRun_exact]
    exact (moving_isolate signal a b clear (l ▸ leftDead) (r ▸ rightDead) t x
      (by dsimp only [a]; omega) (by dsimp only [b]; omega)).2.symm

theorem trailingRow_full {p : Nat} (row : Row p) (full : ∀ i, row i = true) (t : Nat) (x : Int) :
    (t % 2 == 1) = trailingRow row (fun _ => false) t x := by
  rw [← moving_periodic_trail]
  have lifted : (fun z => row (residue p z)) = fun _ => true := funext fun z => full (residue p z)
  rw [lifted,moving_full]

end CVLab.PeriodicColumns
