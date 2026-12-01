import CVLab.DelayedBlockOrbits
import CVLab.SeparatedTravel

namespace CVLab.DelayedBlocks

def translatedCells (distance : Nat) (glyph : Glyph) : List Point :=
  glyph.cells.map (fun p => add p ((distance : Int),0))

def pairSeed (distance : Nat) (left right : Glyph) : Config :=
  finitePattern (left.cells ++ translatedCells distance right)

private theorem translatedCells_exact (distance : Nat) (glyph : Glyph) :
    finitePattern (translatedCells distance glyph) = shift ((distance : Int),0) glyph.seed :=
  translate_finitePattern glyph.cells _

theorem pairSeed_exact (distance : Nat) (left right : Glyph) :
    pairSeed distance left right = configOr left.seed (shift ((distance : Int),0) right.seed) := by
  rw [← translatedCells_exact]
  funext p
  change (left.cells ++ translatedCells distance right).contains p =
    (left.cells.contains p || (translatedCells distance right).contains p)
  apply Bool.eq_iff_iff.mpr
  simp [List.contains_iff_mem,List.mem_append,Bool.or_eq_true]

/-- Uniform two-block superposition along the horizontal axis. -/
def IndependentAt (high : Bool) (distance : Nat) : Prop :=
  ∀ left right : Glyph, ∀ time : Nat,
    evolve (rule high) time (pairSeed distance left right) =
      configOr (evolve (rule high) time left.seed)
        (evolve (rule high) time (shift ((distance : Int),0) right.seed))

theorem independent_of_spacing (high : Bool) (distance : Nat) (safe : bandWidth high+2 ≤ distance) :
    IndependentAt high distance := by
  intro left right time
  rw [pairSeed_exact]
  apply evolve_configOr_until (quiescent high)
  intro tick _
  rw [evolve_shift]
  intro p q a b near
  have x := (live_in_strip high left tick p a).2
  have y := (live_in_strip high right tick (sub q ((distance : Int),0)) b).1
  change leftAt high tick ≤ q.1-(distance : Int) at y
  omega

private structure BirthWitness where
  left : Glyph
  right : Glyph
  time : Nat
  site : Point

private def low : Glyph := ⟨true,false⟩
private def up : Glyph := ⟨false,true⟩
private def both : Glyph := ⟨true,true⟩

private def sharedPrefix : Array BirthWitness := #[
  ⟨low,low,2,(1,-3)⟩,⟨low,low,1,(2,-3)⟩,⟨low,low,1,(2,-3)⟩,⟨up,up,1,(3,1)⟩,
  ⟨up,both,4,(4,1)⟩,⟨up,both,6,(4,1)⟩,⟨both,both,7,(4,-1)⟩,⟨both,both,12,(5,1)⟩]

private def births : (high : Bool) → Vector BirthWitness (bandWidth high+1)
  | false => ⟨sharedPrefix ++ #[⟨up,both,17,(4,1)⟩,⟨up,both,20,(4,1)⟩,⟨up,both,23,(4,2)⟩],rfl⟩
  | true => ⟨sharedPrefix ++ #[⟨both,both,18,(4,1)⟩,⟨both,both,19,(5,1)⟩,⟨both,both,20,(5,1)⟩,
      ⟨both,both,21,(6,1)⟩,⟨both,both,25,(6,0)⟩],rfl⟩

private def verificationBox : PlanarRaster := ⟨(-8,-6),31,16⟩

private def BirthWitness.checked (w : BirthWitness) (high : Bool) (distance : Nat) : Bool :=
  let isolated := translatedCells distance w.right
  verificationBox.checksReading high w.time w.left.cells w.site false &&
  verificationBox.checksReading high w.time isolated w.site false &&
  verificationBox.checksReading high w.time (w.left.cells ++ isolated) w.site true

set_option maxHeartbeats 12000000 in
private theorem witnessTable (high : Bool) :
    ((List.finRange (bandWidth high+1)).all fun i => ((births high).get i).checked high (i.val+1)) = true := by
  cases high <;> decide +kernel

theorem smaller_spacing_birth (high : Bool) (distance : Nat) (positive : 0 < distance)
    (small : distance < bandWidth high+2) :
    ∃ left right : Glyph, ∃ time : Nat, ∃ site : Point,
      evolve (rule high) time left.seed site = false ∧
      evolve (rule high) time (shift ((distance : Int),0) right.seed) site = false ∧
      evolve (rule high) time (pairSeed distance left right) site = true := by
  let i : Fin (bandWidth high+1) := ⟨distance-1,by omega⟩
  let w := (births high).get i
  have included : i ∈ List.finRange (bandWidth high+1) := List.mem_ofFn.mpr ⟨i,rfl⟩
  have accepted : w.checked high distance = true := by
    have exactDistance : i.val+1 = distance := by dsimp [i]; omega
    simpa only [exactDistance] using List.all_eq_true.mp (witnessTable high) i included
  obtain ⟨⟨a,b⟩,c⟩ := Bool.and_eq_true_iff.mp accepted |>.imp Bool.and_eq_true_iff.mp id
  exact ⟨w.left,w.right,w.time,w.site,PlanarRaster.checksReading_sound a,
    by rw [← translatedCells_exact]; exact PlanarRaster.checksReading_sound b,
    PlanarRaster.checksReading_sound c⟩

/-- Twelve and fourteen columns are the exact minimum universal spacings
    for Life and HighLife respectively, on this family. -/
theorem independent_iff (high : Bool) (distance : Nat) (positive : 0 < distance) :
    IndependentAt high distance ↔ bandWidth high+2 ≤ distance := by
  constructor
  · intro independent
    by_cases enough : bandWidth high+2 ≤ distance
    · exact enough
    · obtain ⟨l,r,t,p,a,b,c⟩ := smaller_spacing_birth high distance positive (by omega)
      have actual := congrFun (independent l r t) p
      simp [configOr,a,b,c] at actual
  · exact independent_of_spacing high distance

end CVLab.DelayedBlocks
