import CVLab.ExteriorCutPinned

namespace CVLab.CausalColumnSeam.ExteriorCut

def threeTime (stage : Fin 3) : Fin 4 := ⟨stage.val+1,by have fit := stage.isLt; omega⟩

def threeQuery (stage : Fin 3) : QuietProbe.Observation 3 :=
  Fin.cases ⟨0,0,true,by decide,by decide⟩ (Fin.cases ⟨0,0,false,by decide,by decide⟩
    (fun _ => ⟨1,0,false,by decide,by decide⟩)) stage

def threeBank : Bank 3 2 3 := ⟨threeTime,fun stage => [threeQuery stage]⟩

def threeLine (y : Int) : Bool := y == -2 || y == 0 || y == 4

def threeBoundary : ConditionalRanks.State 4 6 :=
  fun i => (#v[1,2,3,3,2,1] : Vector (Row 2) 6).get i

private def threeExample : PinnedBank 3 2 3 := ⟨threeBank,threeLine,threeBoundary⟩

def threePinned (rows : Int → Row 2) : Prop := threeExample.pinned rows

def threePhysical (high : Bool) (rows : Int → Row 2) (stage : Fin 3) : Prop :=
  physical (threeQuery stage) high (threeTime stage).val 0 threeLine rows

private theorem three_holds (high : Bool) (rows : Int → Row 2) (stage : Fin 3) :
    threeExample.holds high rows stage ↔ threePhysical high rows stage := by
  simp only [PinnedBank.holds,threeExample,threeBank,List.mem_singleton,forall_eq,threePhysical]

private def prefixRows (a b c : Row 2) : Fin 3 → Row 2 :=
  Fin.cases a (Fin.cases b (fun _ => c))

private theorem prefix_complete (before : Fin 3 → Row 2) :
    prefixRows (before 0) (before 1) (before 2) = before := by
  funext i
  have tag := i.isLt
  have ways : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases ways with atZero|atOne|atTwo
  · rw [show i = 0 from Fin.ext atZero]; rfl
  · rw [show i = 1 from Fin.ext atOne]; rfl
  · rw [show i = 2 from Fin.ext atTwo]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem no_three_prefixes : ∀ (high : Bool) (a b c : Row 2),
    ¬ ∀ stage, 0 < threeExample.rank high (threeExample.stream (prefixRows a b c)) stage := by
  decide +kernel

private def threeWitness (drop : Fin 3) : Fin 3 → Row 2 :=
  Fin.cases (prefixRows 0 0 3) (Fin.cases (prefixRows 0 0 0) (fun _ => prefixRows 0 1 0)) drop

private theorem three_witnesses : ∀ (high : Bool) (drop stage : Fin 3), stage ≠ drop →
    0 < threeExample.rank high (threeExample.stream (threeWitness drop)) stage := by
  decide +kernel

/-- At the fixed six-row boundary, every pair of slots can be realized
    with its own clearance condition, while the triple is impossible. -/
theorem three_way_obstruction (high : Bool) :
    (∃ rows, threePinned rows ∧ threePhysical high rows 0 ∧ threePhysical high rows 1) ∧
    (∃ rows, threePinned rows ∧ threePhysical high rows 0 ∧ threePhysical high rows 2) ∧
    (∃ rows, threePinned rows ∧ threePhysical high rows 1 ∧ threePhysical high rows 2) ∧
    ¬ (∃ rows, threePinned rows ∧ ∀ stage, threePhysical high rows stage) := by
  have pair (drop a b : Fin 3) (first : a ≠ drop) (second : b ≠ drop) :
      ∃ rows, threePinned rows ∧ threePhysical high rows a ∧ threePhysical high rows b := by
    obtain ⟨rows,pin,passes⟩ := threeExample.realize high (threeWitness drop) (· ≠ drop) (three_witnesses high drop)
    exact ⟨rows,pin,(three_holds high rows a).mp (passes a first),(three_holds high rows b).mp (passes b second)⟩
  refine ⟨pair 2 0 1 (by decide) (by decide),pair 1 0 2 (by decide) (by decide),pair 0 1 2 (by decide) (by decide),?_⟩
  rintro ⟨rows,pin,all⟩
  apply threeExample.exclude high _ ⟨rows,pin,fun stage => (three_holds high rows stage).mpr (all stage)⟩
  intro before
  rw [← prefix_complete before]
  exact no_three_prefixes high _ _ _

/-- For a six-row boundary and a phase-one first group, through two
    scanned rows the first coordinate can be taken from any history. -/
theorem combine_three_through_two (bank : Bank 3 2 span) (phaseOne : (bank.time 0).val = 1)
    (high : Bool) (origin : Int) (line : Int → Bool) (rows other : Nat → Row width) (n : Nat)
    (short : n ≤ 2) (same : ConditionalRanks.boundary rows 6 n = ConditionalRanks.boundary other 6 n) :
    ∃ together : Nat → Row width, ConditionalRanks.boundary together 6 n = ConditionalRanks.boundary rows 6 n ∧
      rankAt (ConditionalRanks.run (bank.script high origin line width) together n) 0 =
        rankAt (ConditionalRanks.run (bank.script high origin line width) rows n) 0 ∧
      rankAt (ConditionalRanks.run (bank.script high origin line width) together n) 1 =
        rankAt (ConditionalRanks.run (bank.script high origin line width) other n) 1 ∧
      rankAt (ConditionalRanks.run (bank.script high origin line width) together n) 2 =
        rankAt (ConditionalRanks.run (bank.script high origin line width) other n) 2 := by
  refine ⟨other,same.symm,?_,rfl,rfl⟩
  exact (rankAt_fixed_short_prefix bank high origin line rows other 0 n (by omega) same).symm

end CVLab.CausalColumnSeam.ExteriorCut
