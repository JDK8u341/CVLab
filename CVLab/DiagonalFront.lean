import CVLab.GliderAbsorption

namespace CVLab

/-- A support bound in the southeast direction, valid also for infinite configurations. -/
def DiagonalBound (level : Int) (input : Config) : Prop :=
  ∀ site, input site = true → longitudinal site ≤ level

private def tip (a b c d e f : Bool) (site : Point) : Bool :=
  if site = (-2,-2) then a else if site = (-2,-1) then b else if site = (-2,0) then c else
  if site = (-1,-2) then d else if site = (-1,-1) then e else if site = (0,-2) then f else false

private theorem tip_dead (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c d e f : Bool) :
    evolve rule 1 (tip a b c d e f) (0,0) = false ∧
      evolve rule 2 (tip a b c d e f) (0,0) = false := by
  have both : ∀ (high a b c d e f : Bool),
      evolve (if high then highLife else life) 1 (tip a b c d e f) (0,0) = false ∧
      evolve (if high then highLife else life) 2 (tip a b c d e f) (0,0) = false := by decide +kernel
  rcases supported with rfl | rfl
  · exact both false a b c d e f
  · exact both true a b c d e f

private theorem tip_near {input : Config} {level : Int} (bound : DiagonalBound level input)
    (target : Point) (ahead : level+1 < longitudinal target) :
    let value := fun q => input (add target q)
    agreeWithin 2 (0,0) (fun q => input (add target q))
      (tip (value (-2,-2)) (value (-2,-1)) (value (-2,0)) (value (-1,-2)) (value (-1,-1)) (value (0,-2))) := by
  dsimp
  rintro ⟨x,y⟩ near
  by_cases deep : x+y ≤ -2
  · have sites : (x = -2 ∧ y = -2) ∨ (x = -2 ∧ y = -1) ∨ (x = -2 ∧ y = 0) ∨
        (x = -1 ∧ y = -2) ∨ (x = -1 ∧ y = -1) ∨ (x = 0 ∧ y = -2) := by
      simp only [within,Prod.fst,Prod.snd] at near
      omega
    rcases sites with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [tip]
  · have dead : input (add target (x,y)) = false := by
      apply Bool.eq_false_iff.mpr
      intro live
      have behind := bound _ live
      simp only [longitudinal,add,Prod.fst,Prod.snd] at behind ahead
      omega
    change input (add target (x,y)) = _
    rw [dead]
    symm
    unfold tip
    repeat' split
    all_goals first | rfl | simp_all [Prod.mk.injEq]

/-- Starting below a diagonal level, both the first and second update stay
    below the next level. Only six entries of the two-step cone can be live. -/
theorem diagonalBound_one_two (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {input : Config} {level : Int} (bound : DiagonalBound level input) :
    DiagonalBound (level+1) (evolve rule 1 input) ∧ DiagonalBound (level+1) (evolve rule 2 input) := by
  have cut (ticks : Nat) (length : ticks = 1 ∨ ticks = 2) : DiagonalBound (level+1) (evolve rule ticks input) := by
    intro target alive
    by_cases ahead : level+1 < longitudinal target
    · let read := fun q => input (add target q)
      let localState := tip (read (-2,-2)) (read (-2,-1)) (read (-2,0)) (read (-1,-2)) (read (-1,-1)) (read (0,-2))
      have locality : agreeWithin ticks (0,0) read localState := by
        intro site near
        exact tip_near bound target ahead site (by rcases length with rfl | rfl <;> omega)
      have reindex : read = shift (-target.1,-target.2) input := by
        funext site
        simp only [read,shift]
        congr 1
        apply Prod.ext <;> simp [add,sub] <;> omega
      have gone : evolve rule ticks localState (0,0) = false := by
        have checked := tip_dead rule supported (read (-2,-2)) (read (-2,-1)) (read (-2,0))
          (read (-1,-2)) (read (-1,-1)) (read (0,-2))
        rcases length with rfl | rfl
        · exact checked.1
        · exact checked.2
      have zero := (evolve_local rule ticks locality).trans gone
      rw [reindex,evolve_shift] at zero
      have atTarget : sub (0,0) (-target.1,-target.2) = target := by
        apply Prod.ext <;> simp [sub]
      change evolve rule ticks input (sub (0,0) (-target.1,-target.2)) = false at zero
      rw [atTarget,alive] at zero
      contradiction
    · omega
  exact ⟨cut 1 (Or.inl rfl),cut 2 (Or.inr rfl)⟩

/-- The diagonal leading edge advances by at most one lattice level per
    two generations, with one extra level at odd times. -/
theorem DiagonalBound.evolve {rule : Rule} (supported : rule = life ∨ rule = highLife)
    {input : Config} {level : Int} (bound : DiagonalBound level input) (time : Nat) :
    DiagonalBound (level+↑((time+1)/2 : Nat)) (evolve rule time input) := by
  have even (cycles : Nat) : DiagonalBound (level+cycles) (CVLab.evolve rule (2*cycles) input) := by
    induction cycles with
    | zero =>
      simpa [CVLab.evolve] using bound
    | succ n prior =>
      rw [Nat.mul_succ,evolve_add,Int.natCast_succ,← Int.add_assoc]
      exact (diagonalBound_one_two rule supported prior).2
  let cycles := time/2
  have split : time = 2*cycles+time%2 := by dsimp [cycles]; omega
  by_cases zero : time%2 = 0
  · have count : (time+1)/2 = cycles := by dsimp [cycles]; omega
    have elapsed : time = 2*cycles := by omega
    rw [count,elapsed]
    exact even cycles
  · have count : (time+1)/2 = cycles+1 := by dsimp [cycles]; omega
    have elapsed : time = 2*cycles+1 := by omega
    rw [count,elapsed,evolve_add,Int.natCast_succ,← Int.add_assoc]
    exact (diagonalBound_one_two rule supported (even cycles)).1

/-- A leading trajectory can be evolved independently of arbitrary trailing
    data when it stays four diagonal levels ahead of the latter's bound. -/
theorem evolve_configOr_diagonalFront (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {level : Int} {left right : Config} (behind : DiagonalBound level left) (time : Nat)
    (ahead : ∀ tick < time, ∀ site, evolve rule tick right site = true →
      level+↑((tick+1)/2 : Nat)+4 ≤ longitudinal site) :
    evolve rule time (configOr left right) = configOr (evolve rule time left) (evolve rule time right) := by
  induction time with
  | zero => rfl
  | succ tick prev =>
    rw [evolve,prev (fun n early => ahead n (by omega)),step_configOr_longitudinal rule supported
      (by omega : level+↑((tick+1)/2 : Nat)+4 ≤ level+↑((tick+1)/2 : Nat)+4)
      _ _ (behind.evolve supported tick) (ahead tick (by omega))]
    rfl

private def leadingCell : Fin 4 → Point
  | 0 => (1,3)
  | 1 => (2,3)
  | 2 => (2,3)
  | _ => (3,3)

/-- The phase-one glider reaches the diagonal bound at every generation. -/
theorem diagonalBound_sharp (rule : Rule) (supported : rule = life ∨ rule = highLife) (time : Nat) :
    DiagonalBound 4 (finitePattern glider1) ∧
      ∃ p, evolve rule time (finitePattern glider1) p = true ∧
        longitudinal p = 4+↑((time+1)/2 : Nat) := by
  obtain ⟨s₀,s₁,s₂,s₃⟩ := shared_glider_steps supported
  constructor
  · have base : glider1.all (fun p => decide (longitudinal p ≤ 4)) = true := by decide +kernel
    exact fun site live => of_decide_eq_true (List.all_eq_true.mp base site (List.contains_iff_mem.mp live))
  have returns : evolve rule 4 (finitePattern glider1) = shift (1,1) (finitePattern glider1) := by
    simp only [evolve,s₁,s₂,s₃,step_shift,s₀]
  have cycles (n : Nat) : evolve rule (4*n) (finitePattern glider1) = shift (n,n) (finitePattern glider1) := by
    induction n with
    | zero =>
      funext site
      simp [evolve,shift,sub]
    | succ n prev =>
      rw [Nat.mul_succ,evolve_add,prev,evolve_shift,returns,← shift_add]
      simp [add,Int.natCast_succ]
  have atPhase (phase : Fin 4) : evolve rule phase (finitePattern glider1) (leadingCell phase) = true := by
    have small := phase.isLt
    have cases : phase.val = 0 ∨ phase.val = 1 ∨ phase.val = 2 ∨ phase.val = 3 := by omega
    rcases cases with h | h | h | h
    · rw [show phase = 0 from Fin.ext h]; simp only [evolve]; decide +kernel
    · rw [show phase = 1 from Fin.ext h]; simp only [evolve,s₁]; decide +kernel
    · rw [show phase = 2 from Fin.ext h]; simp only [evolve,s₁,s₂]; decide +kernel
    · rw [show phase = 3 from Fin.ext h]; simp only [evolve,s₁,s₂,s₃]; decide +kernel
  let count := time/4
  let phase : Fin 4 := ⟨time%4,by omega⟩
  let site := add (leadingCell phase) (count,count)
  refine ⟨site,?_,?_⟩
  · have clock : time = 4*count+(phase : Nat) := by dsimp [count,phase]; omega
    rw [clock,evolve_add,cycles,evolve_shift]
    have same : sub site (count,count) = leadingCell phase := by
      apply Prod.ext <;> simp [site,add,sub]
    change evolve rule phase (finitePattern glider1) (sub site (count,count)) = true
    rw [same]
    exact atPhase phase
  · have heights : ∀ phase : Fin 4, longitudinal (leadingCell phase) = 4+↑(((phase : Nat)+1)/2 : Nat) := by
      decide +kernel
    have height := heights phase
    simp only [longitudinal,site,add,Prod.fst,Prod.snd] at height ⊢
    dsimp [count,phase] at height ⊢
    omega

end CVLab
