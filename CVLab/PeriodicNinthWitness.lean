import CVLab.PeriodicEighthWitness

namespace CVLab.PeriodicColumns

private def ninthWitnessSites : List Int :=
  [-13,-12,-11,-10,-9,-8,-7,-6,-5,-4,-3,-2,1,2,3,4,7,8,9,10,11]

def ninthWitnessSeed (x : Int) : Bool := ninthWitnessSites.contains x

private def ninthWitnessBox : PlanarRaster := ⟨(-31,-18),62,37⟩

/-- The eighth-line separator cannot be used for the ninth moving line.
This witness remains live over a seed hole at age sixteen in HighLife. -/
theorem ninth_highlife_hole_at_sixteen :
    ninthWitnessSeed 0 = false ∧ evolve highLife 16 (rowSeed 0 ninthWitnessSeed) (0,-8) = true := by
  refine ⟨rfl,?_⟩
  unfold ninthWitnessSeed
  rw [← finiteRowPattern_exact]
  have checked : ninthWitnessBox.checksReading true 16
      (ninthWitnessSites.map (fun x => (x,0))) (0,-8) true = true := by decide +kernel
  exact @PlanarRaster.checksReading_sound ninthWitnessBox true 16 _ (0,-8) true checked

theorem ninth_highlife_uniform_cutoff_lower (clock : Nat)
    (cuts : ∀ (seed : Int → Bool) (age : Nat) (x : Int), clock ≤ age → seed x = false →
      evolve highLife age (rowSeed 0 seed) (x,8-(age : Int)) = false) :
    17 ≤ clock := by
  apply Nat.le_of_not_gt
  intro early
  have dark := cuts ninthWitnessSeed 16 0 (by omega) ninth_highlife_hole_at_sixteen.1
  have coordinate : (8-((16 : Nat) : Int) : Int) = -8 := by decide
  rw [coordinate,ninth_highlife_hole_at_sixteen.2] at dark
  contradiction

private def ninthLifeWitnessSites : List Int :=
  [-9,-8,-7,-5,-4,-3,-2,-1,1,2,3,4,6,7,8,9,10,11,12]

def ninthLifeWitnessSeed (x : Int) : Bool := ninthLifeWitnessSites.contains x

theorem ninth_life_hole_at_thirteen :
    ninthLifeWitnessSeed 0 = false ∧ evolve life 13 (rowSeed 0 ninthLifeWitnessSeed) (0,-5) = true := by
  let box : PlanarRaster := ⟨(-24,-15),52,31⟩
  refine ⟨rfl,?_⟩
  unfold ninthLifeWitnessSeed
  rw [← finiteRowPattern_exact]
  have checked : box.checksReading false 13
      (ninthLifeWitnessSites.map (fun x => (x,0))) (0,-5) true = true := by
    dsimp only [box]
    decide +kernel
  exact @PlanarRaster.checksReading_sound box false 13 _ (0,-5) true checked

end CVLab.PeriodicColumns
