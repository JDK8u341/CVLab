import CVLab.MovingBandExtinction

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns

abbrev Line := Int → Bool

def paired (west east : Line) : MovingBand 1 :=
  fun y => Fin.cases (west y) (fun _ => east y)

def inner (west east : Line) (y : Int) : Bool :=
  life (east y) (tripleCount (west (y-1)) (west y) (west (y+1)) +
    (bit (east (y-1)) + bit (east (y+1))))

def outer (east : Line) (y : Int) : Bool :=
  (east (y-1) && east y) && east (y+1)

private theorem advance_inner (west east : Line) (y : Int) :
    (paired west east).advance life y 0 = inner west east y := by rfl

private theorem outer_exact (a b c : Bool) : life false (tripleCount a b c) = ((a && b) && c) := by
  revert a b c
  decide +kernel

private theorem advance_outer (west east : Line) (y : Int) :
    (paired west east).advance life y 1 = outer east y :=
  outer_exact (east (y-1)) (east y) (east (y+1))

theorem paired_advance (west east : Line) :
    (paired west east).advance life = paired (inner west east) (outer east) := by
  funext y x
  cases x using Fin.cases with
  | zero => exact advance_inner _ _ _
  | succ x =>
    have only : x = 0 := Fin.ext (by have := x.isLt; omega)
    subst x
    exact advance_outer _ _ _

private theorem first_values (a b c : Bool) :
    life b (bit a + bit c) = ((a && b) && c) := by
  revert a b c
  decide +kernel

theorem blank_inner_first (east : Line) : inner (fun _ => false) east = outer east := by
  funext y
  simp only [inner,outer,show tripleCount false false false = 0 from rfl,Nat.zero_add]
  exact first_values (east (y-1)) (east y) (east (y+1))

def QuietNear (west east : Line) (cut : Int) : Prop :=
  west cut = false ∧ east (cut-1) = false ∧ east cut = false ∧ east (cut+1) = false

private theorem outer_near (east : Line) (cut : Int) (dark : east cut = false) :
    outer east (cut-1) = false ∧ outer east cut = false ∧ outer east (cut+1) = false := by
  have left : cut-1+1 = cut := by omega
  have right : cut+1-1 = cut := by omega
  simp only [outer,left,right,dark,Bool.false_and,Bool.and_false,and_self]

theorem quiet_first (east : Line) (cut : Int) (dark : east cut = false) :
    QuietNear (inner (fun _ => false) east) (outer east) cut := by
  rw [blank_inner_first]
  have same := outer_near east cut dark
  exact ⟨same.2.1,same⟩

private theorem empty_sides (a c : Bool) : life false (tripleCount a false c) = false := by
  revert a c
  decide +kernel

theorem quiet_preserved (west east : Line) (cut : Int) (quiet : QuietNear west east cut) :
    QuietNear (inner west east) (outer east) cut := by
  obtain ⟨left,darkLow,darkCenter,darkHigh⟩ := quiet
  refine ⟨?_,outer_near east cut darkCenter⟩
  simp only [inner,left,darkLow,darkCenter,darkHigh,bit,Nat.zero_add,Nat.add_zero]
  exact empty_sides _ _


/-- Exact two-column evolution in the east-moving frame. -/
def run : Nat → Line → Line → Line × Line
  | 0, west, east => (west,east)
  | time+1, west, east =>
    let previous := run time west east
    (inner previous.1 previous.2,outer previous.2)

theorem run_paired (time : Nat) (west east : Line) :
    (paired west east).run life time = paired (run time west east).1 (run time west east).2 := by
  induction time with
  | zero => rfl
  | succ t ih => rw [MovingBand.run,ih,paired_advance]; rfl

theorem quiet_from_first (time : Nat) (west east : Line) (cut : Int)
    (darkEast : east cut = false) (darkFirst : inner west east cut = false) :
    QuietNear (run (time+1) west east).1 (run (time+1) west east).2 cut := by
  induction time with
  | zero => exact ⟨darkFirst,outer_near east cut darkEast⟩
  | succ time prior => exact quiet_preserved _ _ _ prior

theorem separator_at_all_times (time : Nat) (east : Line) (cut : Int) (dark : east cut = false) :
    QuietNear (run (time+1) (fun _ => false) east).1 (run (time+1) (fun _ => false) east).2 cut :=
  quiet_from_first time _ east cut dark (quiet_first east cut dark).1

/-- A dead row initially sees at most these four side neighbors. -/
def sideNeighbors (west east : Line) (cut : Int) : Nat :=
  bit (west (cut-1)) + bit (west (cut+1)) + (bit (east (cut-1)) + bit (east (cut+1)))

private theorem inner_dead_row (west east : Line) (cut : Int)
    (darkWest : west cut = false) (darkEast : east cut = false) :
    inner west east cut = (sideNeighbors west east cut == 3) := by
  simp only [inner,darkWest,darkEast,tripleCount,bit,Nat.add_zero,life,sideNeighbors,
    Bool.false_and,Bool.or_false,Bool.false_eq_true,if_false]

/-- With an arbitrary initial west, a double-dark row is permanent exactly when
    the first step does not see three active side neighbors. -/
theorem permanent_row_iff (west east : Line) (cut : Int) :
    (∀ t, (run t west east).1 cut = false ∧ (run t west east).2 cut = false) ↔
      west cut = false ∧ east cut = false ∧ sideNeighbors west east cut ≠ 3 := by
  constructor
  · intro permanent
    have ⟨westDark,eastDark⟩ := permanent 0
    have first : inner west east cut = false := (permanent 1).1
    rw [inner_dead_row west east cut westDark eastDark] at first
    exact ⟨westDark,eastDark,beq_eq_false_iff_ne.mp first⟩
  · rintro ⟨westDark,eastDark,noBirth⟩ t
    cases t with
    | zero => exact ⟨westDark,eastDark⟩
    | succ t =>
      have first : inner west east cut = false := by
        rw [inner_dead_row west east cut westDark eastDark]
        exact beq_eq_false_iff_ne.mpr noBirth
      have quiet := quiet_from_first t west east cut eastDark first
      exact ⟨quiet.1,quiet.2.2.1⟩

private theorem same_local (w e w' e' : Line) (y : Int)
    (same : ∀ j, y-1 ≤ j → j ≤ y+1 → w j = w' j ∧ e j = e' j) :
    inner w e y = inner w' e' y ∧ outer e y = outer e' y := by
  have ⟨wa,ea⟩ := same (y-1) (by omega) (by omega)
  have ⟨wb,eb⟩ := same y (by omega) (by omega)
  have ⟨wc,ec⟩ := same (y+1) (by omega) (by omega)
  simp only [inner,outer,wa,ea,wb,eb,wc,ec,and_self]

/-- A permanent dead row is a sufficient local interface between the two half-lines. -/
theorem barrier_permanent (lower : Bool) (west east otherWest otherEast : Line) (cut : Int)
    (permanent : ∀ t, (run t west east).1 cut = false ∧ (run t west east).2 cut = false)
    (otherPermanent : ∀ t, (run t otherWest otherEast).1 cut = false ∧ (run t otherWest otherEast).2 cut = false)
    (initial : ∀ y, (if lower then y ≤ cut else cut ≤ y) → west y = otherWest y ∧ east y = otherEast y) :
    ∀ t y, (if lower then y ≤ cut else cut ≤ y) →
      (run t west east).1 y = (run t otherWest otherEast).1 y ∧
      (run t west east).2 y = (run t otherWest otherEast).2 y := by
  intro t
  induction t with
  | zero => exact initial
  | succ t prior =>
    intro y within
    by_cases on : y = cut
    · subst y
      have left := permanent (t+1)
      have right := otherPermanent (t+1)
      exact ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩
    · apply same_local
      intro j fromLow fromHigh
      apply prior
      cases lower <;> simp only [if_true,if_false,Bool.false_eq_true] at within ⊢ <;> omega

def empty : Line := fun _ => false

theorem dead_row (east : Line) (cut : Int) (dark : east cut = false) (time : Nat) :
    (run time empty east).1 cut = false ∧ (run time empty east).2 cut = false := by
  cases time with
  | zero => exact ⟨rfl,dark⟩
  | succ time =>
    have quiet := separator_at_all_times time east cut dark
    exact ⟨quiet.1,quiet.2.2.1⟩

/-- A dead eastern row separates the two vertical half-lines for every generation
    when the initial inner column is empty. -/
theorem barrier (lower : Bool) (a b : Line) (cut : Int)
    (darkA : a cut = false) (darkB : b cut = false)
    (initial : ∀ y, (if lower then y ≤ cut else cut ≤ y) → a y = b y) :
    ∀ t y, (if lower then y ≤ cut else cut ≤ y) →
      (run t empty a).1 y = (run t empty b).1 y ∧ (run t empty a).2 y = (run t empty b).2 y :=
  barrier_permanent lower empty a empty b cut (dead_row a cut darkA) (dead_row b cut darkB)
    (fun y inside => ⟨rfl,initial y inside⟩)

theorem run_add (before after : Nat) (west east : Line) :
    run (before+after) west east = run after (run before west east).1 (run before west east).2 := by
  induction after with
  | zero => rw [Nat.add_zero]; cases run before west east <;> rfl
  | succ after prior =>
    rw [Nat.add_succ]
    simp only [run]
    rw [prior]

theorem empty_fixed (time : Nat) : run time empty empty = (empty,empty) := by
  induction time with
  | zero => rfl
  | succ time prior => rw [run,prior]; rfl

def interval (lo hi : Int) : Line := fun y => decide (lo ≤ y ∧ y ≤ hi)

theorem interval_empty (lo hi : Int) (reversed : hi < lo) : interval lo hi = empty := by
  funext y
  exact decide_eq_false (by omega)

theorem outer_interval (lo hi : Int) : outer (interval lo hi) = interval (lo+1) (hi-1) := by
  funext y
  apply Bool.eq_iff_iff.mpr
  simp only [outer,interval,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem first_interval (lo hi : Int) :
    run 1 empty (interval lo hi) = (interval (lo+1) (hi-1),interval (lo+1) (hi-1)) := by
  change (inner empty (interval lo hi),outer (interval lo hi)) = _
  unfold empty
  rw [blank_inner_first,outer_interval]

def isolateSide (east : Line) (cut : Int) (lower : Bool) : Line :=
  fun y => if (if lower then y ≤ cut else cut ≤ y) then east y else false

/-- Pieces on either side of a single dead row have independent trajectories. -/
theorem isolateSide_exact (east : Line) (cut : Int) (lower : Bool) (dark : east cut = false)
    (time : Nat) (y : Int) (inside : if lower then y ≤ cut else cut ≤ y) :
    (run time empty east).1 y = (run time empty (isolateSide east cut lower)).1 y ∧
      (run time empty east).2 y = (run time empty (isolateSide east cut lower)).2 y := by
  apply barrier lower _ _ cut dark _ _ time y inside
  · cases lower <;> simp [isolateSide,dark]
  · intro row known
    exact (if_pos known).symm

/-- Two dead neighbors are enough to replace a complete live run by its isolated interval. -/
theorem isolateRun_exact (east : Line) (lo hi : Int)
    (live : ∀ y, lo ≤ y → y ≤ hi → east y = true)
    (darkLow : east (lo-1) = false) (darkHigh : east (hi+1) = false)
    (time : Nat) (y : Int) (whereLow : lo ≤ y) (whereHigh : y ≤ hi) :
    (run time empty east).1 y = (run time empty (interval lo hi)).1 y ∧
      (run time empty east).2 y = (run time empty (interval lo hi)).2 y := by
  let clipped := isolateSide east (hi+1) true
  have first := isolateSide_exact east (hi+1) true darkHigh time y (by simp; omega)
  have dry : clipped (lo-1) = false := by
    have inRange : lo-1 ≤ hi+1 := by omega
    simp [clipped,isolateSide,inRange,darkLow]
  have second := isolateSide_exact clipped (lo-1) false dry time y (by simp; omega)
  have same : isolateSide clipped (lo-1) false = interval lo hi := by
    funext row
    change (if lo-1 ≤ row then (if row ≤ hi+1 then east row else false) else false) =
      decide (lo ≤ row ∧ row ≤ hi)
    by_cases loFit : lo ≤ row
    · by_cases hiFit : row ≤ hi
      · rw [if_pos (by omega),if_pos (by omega),live row loFit hiFit,decide_eq_true ⟨loFit,hiFit⟩]
      · have none : ¬(lo ≤ row ∧ row ≤ hi) := by omega
        rw [decide_eq_false none,if_pos (by omega)]
        by_cases edge : row = hi+1
        · subst row
          simpa using darkHigh
        · rw [if_neg (by omega)]
    · have none : ¬(lo ≤ row ∧ row ≤ hi) := by omega
      rw [decide_eq_false none]
      by_cases edge : row = lo-1
      · subst row
        rw [if_pos (by omega),if_pos (by omega),darkLow]
      · rw [if_neg (by omega)]
  rw [same] at second
  exact ⟨first.1.trans second.1,first.2.trans second.2⟩

private theorem quiet_rule (high : Bool) : probeRule high false 0 = false := by
  cases high <;> decide

/-- The pair solver reads the physical ray and its next column. Cells strictly west
    of the initial cut may be arbitrary. -/
theorem physical_exact (high : Bool) (grid : Config) (column : Int)
    (blankRight : ∀ p, column+1 < p.1 → grid p = false)
    (time : Nat) (y : Int) (offset : Fin 2) :
    CVLab.evolve (probeRule high) time grid (column+(time : Int)+(offset.val : Int),y) =
      paired (run time (fun j => grid (column,j)) (fun j => grid (column+1,j))).1
        (run time (fun j => grid (column,j)) (fun j => grid (column+1,j))).2 y offset := by
  have projected : MovingBand.project (width := 1) grid column =
      paired (fun j => grid (column,j)) (fun j => grid (column+1,j)) := by
    funext j x
    cases x using Fin.cases with
    | zero => simp [MovingBand.project,paired]
    | succ x =>
      have only : x = 0 := Fin.ext (by have := x.isLt; omega)
      subst x
      rfl
  have actual := congrFun (congrFun
    (MovingBand.project_run (width := 1) (probeRule high) (quiet_rule high) grid column blankRight time) y) offset
  change ((MovingBand.project (width := 1) grid column).run (probeRule high) time) y offset = _ at actual
  rw [projected] at actual
  cases high
  · simpa only [probeRule,if_false,Bool.false_eq_true,run_paired,MovingBand.project] using actual.symm
  · change (_ : MovingBand 1).run highLife time y offset = _ at actual
    rw [← MovingBand.run_agrees_outer _ time y offset (by have := offset.isLt; omega),run_paired] at actual
    exact actual.symm

theorem physical_permanent_row_iff (high : Bool) (grid : Config) (column cut : Int)
    (blankRight : ∀ p, column+1 < p.1 → grid p = false) :
    (∀ (time : Nat) (offset : Fin 2), CVLab.evolve (probeRule high) time grid
        (column+(time : Int)+(offset.val : Int),cut) = false) ↔
      grid (column,cut) = false ∧ grid (column+1,cut) = false ∧
        sideNeighbors (fun j => grid (column,j)) (fun j => grid (column+1,j)) cut ≠ 3 := by
  rw [← permanent_row_iff (fun j => grid (column,j)) (fun j => grid (column+1,j)) cut]
  constructor
  · intro quiet time
    have left := quiet time (0 : Fin 2)
    have right := quiet time (1 : Fin 2)
    rw [physical_exact high grid column blankRight] at left right
    exact ⟨left,right⟩
  · intro quiet time offset
    rw [physical_exact high grid column blankRight]
    cases offset using Fin.cases
    · exact (quiet time).1
    · exact (quiet time).2

theorem physical_separator (high : Bool) (grid : Config) (column cut : Int)
    (blankRight : ∀ p, column+1 < p.1 → grid p = false)
    (blankWest : ∀ y, grid (column,y) = false)
    (dark : grid (column+1,cut) = false) (time : Nat) (offset : Fin 2) :
    CVLab.evolve (probeRule high) time grid (column+(time : Int)+(offset.val : Int),cut) = false := by
  have west : (fun y => grid (column,y)) = empty := funext blankWest
  rw [physical_exact high grid column blankRight,west]
  let east := fun y => grid (column+1,y)
  have onCell := dead_row east cut dark time
  change paired (run time empty east).1 (run time empty east).2 cut offset = false
  cases offset using Fin.cases
  · exact onCell.1
  · exact onCell.2

/-- Any initially live maximal run can be evolved as a terminal fragment. -/
theorem physical_isolateRun (high : Bool) (grid : Config) (column lo hi : Int)
    (blankRight : ∀ p, column+1 < p.1 → grid p = false)
    (blankWest : ∀ y, grid (column,y) = false)
    (live : ∀ y, lo ≤ y → y ≤ hi → grid (column+1,y) = true)
    (darkLow : grid (column+1,lo-1) = false) (darkHigh : grid (column+1,hi+1) = false)
    (time : Nat) (y : Int) (whereLow : lo ≤ y) (whereHigh : y ≤ hi) (offset : Fin 2) :
    CVLab.evolve (probeRule high) time grid (column+(time : Int)+(offset.val : Int),y) =
      paired (run time empty (interval lo hi)).1 (run time empty (interval lo hi)).2 y offset := by
  have west : (fun y => grid (column,y)) = empty := funext blankWest
  rw [physical_exact high grid column blankRight,west]
  have onRun := isolateRun_exact (fun j => grid (column+1,j)) lo hi live darkLow darkHigh time y whereLow whereHigh
  cases offset using Fin.cases
  · exact onRun.1
  · exact onRun.2

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns
