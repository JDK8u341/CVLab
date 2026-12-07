import CVLab.PeriodicNinthIsolation
import CVLab.PeriodicUniformLayer
import CVLab.PeriodicFrontProgram

namespace CVLab.PeriodicColumns

private def readNinthDistances (seed : Int → Bool) (high : Bool) (t : Nat) (x left right : Int) : Bool :=
  if left = 0 ∨ right = 0 then
    if ninthCutClock high 8 ≤ t then false else readNinthLocal high seed t x
  else
    let width := (left+right-1).toNat
    if 17 ≤ t ∧ 34 ≤ width then readNinthIsolated high (x-left+1) (x+right-1) t x
    else readNinthRun high seed width t x

private theorem readNinthDistances_exact {p : Nat} (row : Row p) (high : Bool) (settled : NinthGuardsSettle high)
    (t : Nat) (x left right : Int)
    (leftNear : DeadDistance row (leftDistance x) left)
    (rightNear : DeadDistance row (rightDistance x) right) :
    readNinthDistances (fun z => row (residue p z)) high t x left right =
      evolve (planarRule high) t (rowSeed 0 (fun z => row (residue p z))) (x,-(t : Int)+8) := by
  let seed := fun z => row (residue p z)
  have height : (0-(t : Int)+8 : Int) = -(t : Int)+8 := by omega
  obtain ⟨leftDead,rightDead,clear⟩ := deadDistance_bounds row x left right leftNear rightNear
  unfold readNinthDistances
  split
  · next found =>
    have hole : seed x = false := by
      rcases found with h | h
      · simpa [seed,h] using leftDead
      · simpa [seed,h] using rightDead
    split
    · next late =>
      have blank := settled seed 0 x hole t late 8 (by decide)
      have same : (0-(t : Int)+(8 : Nat) : Int) = -(t : Int)+8 := by omega
      rw [same] at blank
      exact blank.symm
    · simpa only [height] using readNinthLocal_exact high seed 0 t x
  · next off =>
    let a := x-left+1
    let b := x+right-1
    let width := (left+right-1).toNat
    have l := leftNear.nonneg
    have r := rightNear.nonneg
    have edges : a-1 = x-left ∧ b+1 = x+right := by dsimp [a,b]; omega
    have inside : a ≤ x ∧ x ≤ b := by dsimp [a,b]; omega
    have count : a+(width : Int) = b+1 := by dsimp [width,a,b]; omega
    have on (z : Int) (lo : a ≤ z) (hi : z ≤ b) : seed z = true := clear z lo hi
    change (if 17 ≤ t ∧ 34 ≤ width then readNinthIsolated high a b t x
      else readNinthRun high seed width t x) = _
    split
    · next usable =>
      have iso := ninth_run_isolate high settled seed 0 a b (by omega) on
        (edges.1 ▸ leftDead) (edges.2 ▸ rightDead) t usable.1 x inside.1 inside.2
      exact (readNinthIsolated_planar high settled 0 a b t x (by omega)).trans
        (by simpa only [height] using iso.symm)
    · simpa only [height] using readNinthRun_exact high settled seed 0 a width t
        (fun z lo hi => on z lo (by omega)) (edges.1 ▸ leftDead)
        (count ▸ edges.2 ▸ rightDead) x inside.1 (by omega)

/-- Query the ninth line through the nearest initial holes, with the
uniform reader for a period containing no holes. -/
def SparseRow.ninth (row : SparseRow p) (high : Bool) (t : Nat) (x : Int) : Bool :=
  row.readSeparated x (readUniformNinth high t)
    (readNinthDistances (fun z => row.alive (residue p z)) high t x)

theorem SparseRow.ninth_exact (row : SparseRow p) (high : Bool) (settled : NinthGuardsSettle high)
    (t : Nat) (x : Int) :
    row.ninth high t x = (ninthReplay (planarRule high) (fun z => row.alive (residue p z)) t).2 x := by
  rw [CVLab.PeriodicColumns.ninth_exact _ (ruleChoice high) _ 0]
  simp only [Int.zero_sub]
  apply row.readSeparated_exact x
  · intro all
    have full : (fun z => row.alive (residue p z)) = fun _ => true := funext fun z => all (residue p z)
    rw [full]
    exact readUniformNinth_planar high t x
  · exact readNinthDistances_exact row.alive high settled t x

def FrontProgram.ninth (program : FrontProgram p) (high : Bool) (x : Int) : Bool :=
  program.row.ninth high program.time x

theorem FrontProgram.ninth_exact (program : FrontProgram p) (high : Bool) (settled : NinthGuardsSettle high)
    (x : Int) :
    program.ninth high x = evolve (planarRule high) program.time program.initial (x,program.origin-program.time+8) := by
  unfold FrontProgram.ninth
  rw [SparseRow.ninth_exact _ _ settled,CVLab.PeriodicColumns.ninth_exact _ (ruleChoice high)]
  rfl

theorem FrontProgram.ninth_above (program : FrontProgram p) (high : Bool) (settled : NinthGuardsSettle high)
    (x : Int) :
    program.ninth high x = evolve (planarRule high) program.time program.initial (x,program.origin+program.time-8) := by
  let seed := fun x => program.row.alive (residue p x)
  unfold FrontProgram.ninth
  rw [SparseRow.ninth_exact _ _ settled,CVLab.PeriodicColumns.ninth_exact _ (ruleChoice high) _ (-program.origin)]
  change evolve (planarRule high) program.time (rowSeed (-program.origin) seed) (x,-program.origin-program.time+8) =
    evolve (planarRule high) program.time (rowSeed program.origin seed) (x,program.origin+program.time-8)
  rw [rowSeed_evolve_reflect _ program.origin]
  change _ = evolve (planarRule high) program.time (rowSeed (-program.origin) seed) (x,-(program.origin+program.time-8))
  rw [show -(program.origin+(program.time : Int)-8) = -program.origin-program.time+8 by omega]

end CVLab.PeriodicColumns
