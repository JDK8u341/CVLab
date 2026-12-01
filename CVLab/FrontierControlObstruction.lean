import CVLab.FrontierExterior

namespace CVLab.CausalColumnSeam

def erodeColumn (line : Int → Bool) (y : Int) : Bool :=
  line (y-1) && line y && line (y+1)

def dilateColumn (line : Int → Bool) (y : Int) : Bool :=
  line (y-1) || line y || line (y+1)

private theorem zero_vertical (f : Int → Bool) (y : Int) (none : verticalCount f y = 0) :
    f y = false := by
  unfold verticalCount tripleCount at none
  cases live : f y with
  | false => rfl
  | true => simp only [live,bit,if_true] at none; omega

def ZeroInitialSupply (seed : Config) : Prop :=
  ∀ y, frontierSupply (fun _ => seed) 0 y = (false,0)

private theorem zero_initial_columns (seed : Config) (quiet : ZeroInitialSupply seed) :
    (∀ y, seed (1,y) = false) ∧ (∀ y, seed (2,y) = false) := by
  constructor
  · intro y
    have yes := quiet y
    rw [supply_two_columns] at yes
    exact congrArg Prod.fst yes
  · intro y
    have yes := quiet y
    rw [supply_two_columns] at yes
    have gone := congrArg Prod.snd yes
    change sideCount (fun j => seed (1,j)) y + verticalCount (fun j => seed (2,j)) y = 0 at gone
    exact zero_vertical (fun j => seed (2,j)) y (by omega)

private theorem birth_three (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : Bool) : rule false (tripleCount a b c) = (a && b && c) := by
  rcases supported with rfl | rfl <;> cases a <;> cases b <;> cases c <;> decide +kernel

/-- Once both adjacent columns are empty, the next center column can
    only be a three-cell erosion of the following initial column. -/
theorem after_zero_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (seed : Config) (quiet : ZeroInitialSupply seed) (y : Int) :
    (frontierSupply (fun t => evolve rule t seed) 1 y).1 =
      erodeColumn (fun j => seed (3,j)) y := by
  obtain ⟨near,far⟩ := zero_initial_columns seed quiet
  rw [supply_two_columns]
  change step rule seed (2,y) = _
  rw [step_three_columns]
  simp only [show (2 : Int)-1 = 1 by decide,show (2 : Int)+1 = 3 by decide,near,far,
    verticalCount,sideCount]
  have zeroTriple : tripleCount false false false = 0 := rfl
  simp only [zeroTriple,show bit false = 0 from rfl,Nat.zero_add]
  exact birth_three rule supported _ _ _

theorem realize_erosion (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (line : Int → Bool) : ∃ seed, ZeroInitialSupply seed ∧
    ∀ y, (frontierSupply (fun t => evolve rule t seed) 1 y).1 = erodeColumn line y := by
  let seed : Config := fun p => decide (p.1 = 3) && line p.2
  have quiet : ZeroInitialSupply seed := by
    intro y
    rw [supply_two_columns]
    simp [seed,sideCount,verticalCount,tripleCount,bit]
  refine ⟨seed,quiet,fun y => ?_⟩
  rw [after_zero_exact rule supported seed quiet y]
  simp [seed]

private theorem erosion_mono (a b : Int → Bool) (implies : ∀ y, a y = true → b y = true)
    (y : Int) : erodeColumn a y = true → erodeColumn b y = true := by
  simp only [erodeColumn,Bool.and_eq_true_iff]
  exact fun h => ⟨⟨implies _ h.1.1,implies _ h.1.2⟩,implies _ h.2⟩

private theorem each_live_forces (desired : Int → Bool) (y : Int) :
    desired y = true → erodeColumn (dilateColumn desired) y = true := by
  intro yes
  have a : dilateColumn desired (y-1) = true := by
    simp [dilateColumn,show y-1+1 = y by omega,yes]
  have b : dilateColumn desired y = true := by simp [dilateColumn,yes]
  have c : dilateColumn desired (y+1) = true := by
    simp [dilateColumn,show y+1-1 = y by omega,yes]
  simp [erodeColumn,a,b,c]

private theorem forced_outer (desired outer : Int → Bool)
    (erosion : erodeColumn outer = desired) (y : Int) :
    dilateColumn desired y = true → outer y = true := by
  simp only [dilateColumn,Bool.or_eq_true_iff,← erosion,erodeColumn,Bool.and_eq_true_iff,
    show y-1+1 = y by omega,show y+1-1 = y by omega]
  exact fun h => h.elim (fun side => side.elim (fun a => a.2) (fun b => b.1.2)) (fun c => c.1.1)

/-- Dilation gives the least possible supporting column for the
    requested live centers, so testing its erosion is exact. -/
theorem erosion_range (desired : Int → Bool) :
    (∃ outer, erodeColumn outer = desired) ↔ erodeColumn (dilateColumn desired) = desired := by
  constructor
  · rintro ⟨outer,eq⟩
    funext y
    apply Bool.eq_iff_iff.mpr
    refine ⟨fun yes => ?_,each_live_forces desired y⟩
    rw [← eq]
    exact erosion_mono (dilateColumn desired) outer (forced_outer desired outer eq) y yes
  · intro eq
    exact ⟨_,eq⟩

def NoShortHoles (line : Int → Bool) : Prop :=
  (∀ y, line (y-1) = true → line y = false → line (y+1) = false) ∧
  (∀ y, line (y-1) = true → line y = false → line (y+1) = false → line (y+2) = false)

private theorem closing_local (desired : Int → Bool) (y : Int) (empty : desired y = false) :
    erodeColumn (dilateColumn desired) y =
      ((desired (y-1) && desired (y+1)) ||
       (desired (y-2) && desired (y+1)) || (desired (y-1) && desired (y+2))) := by
  simp only [erodeColumn,dilateColumn,show y-1-1 = y-2 by omega,show y-1+1 = y by omega,
    show y+1-1 = y by omega,show y+1+1 = y+2 by omega,empty,Bool.or_false,Bool.false_or]
  generalize desired (y-2) = a
  generalize desired (y-1) = b
  generalize desired (y+1) = c
  generalize desired (y+2) = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem closing_iff_no_short_holes (desired : Int → Bool) :
    erodeColumn (dilateColumn desired) = desired ↔ NoShortHoles desired := by
  constructor
  · intro eq
    constructor
    · intro y before empty
      have collapse := congrFun eq y
      rw [closing_local desired y empty,before,empty] at collapse
      cases later : desired (y+1)
      · rfl
      · simp [later] at collapse
    · intro y before empty later
      have collapse := congrFun eq y
      rw [closing_local desired y empty,before,empty,later] at collapse
      simpa using collapse
  · rintro ⟨noOne,noTwo⟩
    funext y
    cases live : desired y
    · rw [closing_local desired y live]
      by_cases before : desired (y-1) = true
      · simp [before,noOne y before live,noTwo y before live (noOne y before live)]
      · by_cases farBefore : desired (y-2) = true
        · have absent : desired (y-1) = false := Bool.eq_false_iff.mpr before
          have after := noTwo (y-1) (by simpa only [show y-1-1 = y-2 by omega] using farBefore)
            absent (by simpa only [show y-1+1 = y by omega] using live)
          have drop : desired (y+1) = false := by simpa only [show y-1+2 = y+1 by omega] using after
          simp [absent,drop]
        · simp [Bool.eq_false_iff.mpr before,Bool.eq_false_iff.mpr farBefore]
    · exact each_live_forces desired y live

/-- Full realizability of the next center profile following zero initial
    supply. The only forbidden words are 101 and 1001. -/
theorem next_centers_after_zero_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (desired : Int → Bool) :
    (∃ seed, ZeroInitialSupply seed ∧ ∀ y, (frontierSupply (fun t => evolve rule t seed) 1 y).1 = desired y) ↔
      NoShortHoles desired := by
  rw [← closing_iff_no_short_holes,← erosion_range]
  constructor
  · rintro ⟨seed,quiet,yes⟩
    exact ⟨fun y => seed (3,y),funext fun y => (after_zero_exact rule supported seed quiet y).symm.trans (yes y)⟩
  · rintro ⟨outer,rfl⟩
    exact realize_erosion rule supported outer

private def pulseWindow (center : Int) (y : Int) : Bool := decide (center-1 ≤ y ∧ y ≤ center+1)

private theorem pulse_reaches_only (center y : Int) :
    erodeColumn (pulseWindow center) y = true ↔ y = center := by
  simp only [erodeColumn,pulseWindow,Bool.and_eq_true_iff,decide_eq_true_eq]
  omega

/-- Any two distinct requested centers can be pinned after the empty
    first layer. This is minimal in the number of later pins. -/
theorem two_pins_after_zero (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : Int) (distinct : a ≠ b) (x y : Bool) :
    ∃ seed, ZeroInitialSupply seed ∧
      (frontierSupply (fun t => evolve rule t seed) 1 a).1 = x ∧
      (frontierSupply (fun t => evolve rule t seed) 1 b).1 = y := by
  suffices has : ∃ line, erodeColumn line a = x ∧ erodeColumn line b = y by
    obtain ⟨line,left,right⟩ := has
    obtain ⟨seed,quiet,reads⟩ := realize_erosion rule supported line
    exact ⟨seed,quiet,(reads a).trans left,(reads b).trans right⟩
  cases x <;> cases y
  · exact ⟨fun _ => false,rfl,rfl⟩
  · exact ⟨pulseWindow b,Bool.eq_false_iff.mpr (fun h => distinct ((pulse_reaches_only ..).mp h)),
      (pulse_reaches_only ..).mpr rfl⟩
  · exact ⟨pulseWindow a,(pulse_reaches_only ..).mpr rfl,
      Bool.eq_false_iff.mpr (fun h => distinct ((pulse_reaches_only ..).mp h).symm)⟩
  · exact ⟨fun _ => true,rfl,rfl⟩

theorem three_pins_after_zero_conflict (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (center : Int) :
    ¬ ∃ seed, ZeroInitialSupply seed ∧
      (frontierSupply (fun t => evolve rule t seed) 1 (center-1)).1 = true ∧
      (frontierSupply (fun t => evolve rule t seed) 1 center).1 = false ∧
      (frontierSupply (fun t => evolve rule t seed) 1 (center+1)).1 = true := by
  rintro ⟨seed,quiet,first,middle,last⟩
  let desired (q : Int) := (frontierSupply (fun t => evolve rule t seed) 1 q).1
  have fits : NoShortHoles desired := (next_centers_after_zero_iff rule supported desired).mp ⟨seed,quiet,fun _ => rfl⟩
  exact Bool.noConfusion (last.symm.trans (fits.1 center first middle))

end CVLab.CausalColumnSeam
