import CVLab.PeriodicFront
import CVLab.PackedPlanarReplay

namespace CVLab.PeriodicColumns

private def eighthWitnessSites : List Int :=
  [-11,-10,-9,-8,-7,-4,-3,-2,-1,2,3,4,5,6,7,8,9,10,11,12,13]

def eighthWitnessSeed (x : Int) : Bool := eighthWitnessSites.contains x

theorem finiteRowPattern_exact (sites : List Int) :
    finitePattern (sites.map (fun x => (x,0))) = rowSeed 0 sites.contains := by
  funext site
  obtain ⟨x,y⟩ := site
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern,List.contains_iff_mem,rowSeed,Bool.and_eq_true,beq_iff_eq,
    List.mem_map,Prod.mk.injEq]
  exact ⟨fun ⟨z,member,hx,hy⟩ => ⟨hy.symm,hx ▸ member⟩,
    fun ⟨hy,member⟩ => ⟨x,member,rfl,hy.symm⟩⟩

private def eighthWitnessBox : PlanarRaster := ⟨(-28,-16),59,33⟩

/-- A seed hole on the eighth moving line can still be live in
HighLife at age fourteen. -/
theorem eighth_highlife_hole_at_fourteen :
    eighthWitnessSeed 0 = false ∧ evolve highLife 14 (rowSeed 0 eighthWitnessSeed) (0,-7) = true := by
  refine ⟨rfl,?_⟩
  unfold eighthWitnessSeed
  rw [← finiteRowPattern_exact]
  have checked : eighthWitnessBox.checksReading true 14
      (eighthWitnessSites.map (fun x => (x,0))) (0,-7) true = true := by decide +kernel
  exact @PlanarRaster.checksReading_sound eighthWitnessBox true 14 _ (0,-7) true checked

private def eighthLifeSites : List Int := [-7,-6,-5,-4,-3,-2,1,2,3,4]

def eighthLifeWitnessSeed (x : Int) : Bool := eighthLifeSites.contains x

theorem eighth_life_hole_at_ten :
    eighthLifeWitnessSeed 0 = false ∧ evolve life 10 (rowSeed 0 eighthLifeWitnessSeed) (0,-3) = true := by
  let box : PlanarRaster := ⟨(-19,-12),36,25⟩
  refine ⟨rfl,?_⟩
  unfold eighthLifeWitnessSeed
  rw [← finiteRowPattern_exact]
  have checked : box.checksReading false 10
      (eighthLifeSites.map (fun x => (x,0))) (0,-3) true = true := by
    dsimp only [box]
    decide +kernel
  exact @PlanarRaster.checksReading_sound box false 10 _ (0,-3) true checked

theorem eighth_highlife_uniform_cutoff_lower (clock : Nat)
    (cuts : ∀ (seed : Int → Bool) (age : Nat) (x : Int), clock ≤ age → seed x = false →
      evolve highLife age (rowSeed 0 seed) (x,7-(age : Int)) = false) :
    15 ≤ clock := by
  apply Nat.le_of_not_gt
  intro early
  have dark := cuts eighthWitnessSeed 14 0 (by omega) eighth_highlife_hole_at_fourteen.1
  have live := eighth_highlife_hole_at_fourteen.2
  have vertical : (7-((14 : Nat) : Int) : Int) = -7 := by decide
  rw [vertical,live] at dark
  contradiction

end CVLab.PeriodicColumns
