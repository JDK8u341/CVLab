import CVLab.PeriodicFront
import CVLab.PackedPlanarReplay

namespace CVLab.PeriodicColumns

private def eighthWitnessSites : List Int :=
  [-11,-10,-9,-8,-7,-4,-3,-2,-1,2,3,4,5,6,7,8,9,10,11,12,13]

def eighthWitnessSeed (x : Int) : Bool := eighthWitnessSites.contains x

private def eighthWitnessBox : PlanarRaster := ⟨(-28,-16),59,33⟩

/-- A seed hole on the eighth moving line can still be live in
HighLife at age fourteen. -/
theorem eighth_highlife_hole_at_fourteen :
    eighthWitnessSeed 0 = false ∧ evolve highLife 14 (rowSeed 0 eighthWitnessSeed) (0,-7) = true := by
  let input : List Point := eighthWitnessSites.map (fun x => (x,0))
  have seedExact : finitePattern input = rowSeed 0 eighthWitnessSeed := by
    funext site
    obtain ⟨x,y⟩ := site
    apply Bool.eq_iff_iff.mpr
    simp only [finitePattern,List.contains_iff_mem,rowSeed,Bool.and_eq_true,beq_iff_eq,
      eighthWitnessSeed,input,List.mem_map,Prod.mk.injEq]
    exact ⟨fun ⟨z,member,hx,hy⟩ => ⟨hy.symm,hx ▸ member⟩,
      fun ⟨hy,member⟩ => ⟨x,member,rfl,hy.symm⟩⟩
  refine ⟨rfl,?_⟩
  rw [← seedExact]
  have checked : eighthWitnessBox.checksReading true 14 input (0,-7) true = true := by
    dsimp only [input]
    decide +kernel
  exact @PlanarRaster.checksReading_sound eighthWitnessBox true 14 input (0,-7) true checked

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
