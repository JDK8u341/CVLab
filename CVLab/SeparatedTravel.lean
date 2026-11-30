import CVLab.LocalLinearLifting

namespace CVLab

/-- The two live supports never meet the same Moore stencil. -/
def StencilSeparate (left right : Config) : Prop :=
  ∀ a b, left a = true → right b = true → ¬ within 2 a b

theorem StencilSeparate.symm {left right : Config} (h : StencilSeparate left right) : StencilSeparate right left := by
  intro a b ha hb near
  exact h b a hb ha (by omega)

theorem step_configOr_of_separate {rule : Rule} (quiet : rule false 0 = false)
    {left right : Config} (apart : StencilSeparate left right) :
    step rule (configOr left right) = configOr (step rule left) (step rule right) := by
  classical
  funext center
  have absent (source : Config) (h : ¬ ∃ a, within 1 center a ∧ source a = true) :
      agreeWithin 1 center source emptyConfig := by
    intro a near
    exact Bool.eq_false_iff.mpr (fun alive => h ⟨a,near,alive⟩)
  by_cases readsLeft : ∃ a, within 1 center a ∧ left a = true
  · obtain ⟨a,nearA,ha⟩ := readsLeft
    have absentRight : agreeWithin 1 center right emptyConfig := absent right (by
      rintro ⟨b,nearB,hb⟩
      exact apart a b ha hb (by omega))
    have same : agreeWithin 1 center (configOr left right) left := by
      intro site near
      simp [configOr,absentRight site near,emptyConfig]
    have dead := step_local rule absentRight
    rw [step_empty rule quiet] at dead
    rw [step_local rule same]
    simp [configOr,dead,emptyConfig]
  · have absentLeft := absent left readsLeft
    have same : agreeWithin 1 center (configOr left right) right := by
      intro site near
      simp [configOr,absentLeft site near,emptyConfig]
    have dead := step_local rule absentLeft
    rw [step_empty rule quiet] at dead
    rw [step_local rule same]
    simp [configOr,dead,emptyConfig]

/-- Independently computed traces can be joined through a finite cut when
    their live supports stay stencil-separated before that cut. -/
theorem evolve_configOr_until {rule : Rule} (quiet : rule false 0 = false)
    (left right : Config) (time : Nat)
    (apart : ∀ tick < time, StencilSeparate (evolve rule tick left) (evolve rule tick right)) :
    evolve rule time (configOr left right) = configOr (evolve rule time left) (evolve rule time right) := by
  induction time with
  | zero => rfl
  | succ tick prev =>
    rw [evolve,prev (fun n before => apart n (by omega)),step_configOr_of_separate quiet (apart tick (by omega))]
    rfl

def overlay (pieces : List Config) : Config := pieces.foldr configOr emptyConfig

theorem overlay_live {pieces : List Config} {site : Point} :
    overlay pieces site = true ↔ ∃ piece ∈ pieces, piece site = true := by
  induction pieces with
  | nil => simp [overlay,emptyConfig]
  | cons head rest ih =>
    change (head site || overlay rest site) = true ↔ _
    rw [Bool.or_eq_true_iff,ih]
    constructor
    · rintro (alive | ⟨piece,listed,alive⟩)
      · exact ⟨head,List.mem_cons_self,alive⟩
      · exact ⟨piece,List.mem_cons_of_mem _ listed,alive⟩
    · rintro ⟨piece,listed,alive⟩
      rcases List.mem_cons.mp listed with rfl | inside
      · exact Or.inl alive
      · exact Or.inr ⟨piece,inside,alive⟩

theorem step_overlay {rule : Rule} (quiet : rule false 0 = false) (pieces : List Config)
    (apart : pieces.Pairwise StencilSeparate) : step rule (overlay pieces) = overlay (pieces.map (step rule)) := by
  induction pieces with
  | nil => exact step_empty rule quiet
  | cons piece rest ih =>
    have ⟨first,others⟩ := List.pairwise_cons.mp apart
    have separate : StencilSeparate piece (overlay rest) := by
      intro a b ha hb
      obtain ⟨child,member,live⟩ := overlay_live.mp hb
      exact first child member a b ha live
    change step rule (configOr piece (overlay rest)) = configOr (step rule piece) (overlay (rest.map (step rule)))
    rw [step_configOr_of_separate quiet separate,ih others]

/-- Each finite piece may drift by a different integer displacement after
    a shared period. A spatial probe can drift independently of the pieces. -/
structure PeriodicPiece where
  cells : List Point
  drift : Point

namespace PeriodicPiece

def displacement (drift : Point) (cycles : Nat) : Point := ((cycles : Int)*drift.1,(cycles : Int)*drift.2)

def view (drift : Point) (cycles : Nat) (site : Point) : Point := add site (displacement drift cycles)

theorem view_succ (drift : Point) (cycles : Nat) (site : Point) :
    view drift (cycles+1) site = add (view drift cycles site) drift := by
  apply Prod.ext <;> simp [view,displacement,add,Int.natCast_succ,Int.add_mul,Int.add_assoc]

def atPhase (rule : Rule) (cycles phase : Nat) (piece : PeriodicPiece) : Config :=
  shift (displacement piece.drift cycles) (evolve rule phase (finitePattern piece.cells))

def Returns (rule : Rule) (period : Nat) (piece : PeriodicPiece) : Prop :=
  evolve rule period (finitePattern piece.cells) = shift piece.drift (finitePattern piece.cells)

theorem atPhase_zeroCycle (rule : Rule) (phase : Nat) (piece : PeriodicPiece) :
    piece.atPhase rule 0 phase = evolve rule phase (finitePattern piece.cells) := by
  funext site
  simp [atPhase,displacement,shift,sub]

theorem atPhase_step (rule : Rule) (cycles phase : Nat) (piece : PeriodicPiece) :
    step rule (piece.atPhase rule cycles phase) = piece.atPhase rule cycles (phase+1) := by
  rw [atPhase,step_shift]
  rfl

theorem atPhase_period {rule : Rule} {period : Nat} {piece : PeriodicPiece} (returns : piece.Returns rule period)
    (cycles : Nat) : piece.atPhase rule cycles period = piece.atPhase rule (cycles+1) 0 := by
  unfold atPhase Returns at *
  rw [returns,← shift_add]
  have geometric : add (displacement piece.drift cycles) piece.drift = displacement piece.drift (cycles+1) := by
    apply Prod.ext <;> simp [displacement,add,Int.natCast_succ,Int.add_mul]
  rw [geometric]
  rfl

/-- A strict gap of at least `margin` with a nondecreasing signed relative
    displacement suffices for all later cycles on the chosen axis. -/
def axisAway (margin : Int) (a b d e : Int) : Bool :=
  decide ((a+margin < b ∧ d ≤ e) ∨ (b+margin < a ∧ e ≤ d))

def movingApart (margin : Int) (a b d e : Point) : Bool :=
  axisAway margin a.1 b.1 d.1 e.1 || axisAway margin a.2 b.2 d.2 e.2

private theorem axisAway_later {margin a b d e : Int} (checked : axisAway margin a b d e = true) (cycles : Nat) :
    a+(cycles : Int)*d+margin < b+(cycles : Int)*e ∨ b+(cycles : Int)*e+margin < a+(cycles : Int)*d := by
  rcases of_decide_eq_true checked with ⟨gap,rate⟩ | ⟨gap,rate⟩
  · have grows := Int.mul_le_mul_of_nonneg_left rate (by omega : 0 ≤ (cycles : Int))
    exact Or.inl (by omega)
  · have grows := Int.mul_le_mul_of_nonneg_left rate (by omega : 0 ≤ (cycles : Int))
    exact Or.inr (by omega)

theorem movingApart_later {margin : Nat} {a b d e : Point} (check : movingApart margin a b d e = true)
    (cycles : Nat) : ¬ within margin (view d cycles a) (view e cycles b) := by
  intro near
  rcases Bool.or_eq_true_iff.mp check with x | y
  · have exceeds := axisAway_later x cycles
    simp only [view,displacement,add,Prod.fst,Prod.snd] at near
    omega
  · have exceeds := axisAway_later y cycles
    simp only [view,displacement,add,Prod.fst,Prod.snd] at near
    omega

end PeriodicPiece

/-- Local periodic certificates and separation in every phase imply that
    we may advance all tracks by one arithmetic displacement per cycle. -/
theorem evolve_periodic_overlay {rule : Rule} (quiet : rule false 0 = false)
    (period : Nat) (pieces : List PeriodicPiece) (returns : ∀ piece ∈ pieces, piece.Returns rule period)
    (apart : ∀ cycles phase, phase < period → (pieces.map (PeriodicPiece.atPhase rule cycles phase)).Pairwise StencilSeparate)
    (cycles phase : Nat) (inCycle : phase ≤ period) :
    evolve rule (period*cycles+phase) (overlay (pieces.map fun piece => finitePattern piece.cells)) =
      overlay (pieces.map (PeriodicPiece.atPhase rule cycles phase)) := by
  let start := overlay (pieces.map fun piece => finitePattern piece.cells)
  have next (cycle : Nat) (base : evolve rule (period*cycle) start = overlay (pieces.map (PeriodicPiece.atPhase rule cycle 0))) :
      ∀ tick ≤ period,
        evolve rule (period*cycle+tick) start = overlay (pieces.map (PeriodicPiece.atPhase rule cycle tick)) := by
    intro tick bound
    induction tick with
    | zero => exact base
    | succ n ih =>
      change step rule (evolve rule (period*cycle+n) start) = _
      rw [ih (by omega),step_overlay quiet _ (apart cycle n (by omega)),List.map_map]
      apply congrArg overlay
      apply List.map_congr_left
      intro piece _
      exact piece.atPhase_step rule cycle n
  have bases (cycle : Nat) : evolve rule (period*cycle) start = overlay (pieces.map (PeriodicPiece.atPhase rule cycle 0)) := by
    induction cycle with
    | zero =>
      change overlay (pieces.map fun piece => finitePattern piece.cells) = _
      apply congrArg overlay
      apply List.map_congr_left
      intro piece _
      exact (piece.atPhase_zeroCycle rule 0).symm
    | succ n ih =>
      rw [Nat.mul_succ,next n ih period (Nat.le_refl _)]
      apply congrArg overlay
      apply List.map_congr_left
      intro piece listed
      exact PeriodicPiece.atPhase_period (returns piece listed) n
  exact next cycles (bases cycles) phase inCycle

end CVLab
