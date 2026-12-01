import CVLab.DelayedBlockRows

namespace CVLab.DelayedBlocks

def rowPairSeed (distance : Nat) (lower upper : Glyph) : Config :=
  finitePattern (lower.cells ++ shiftedRowCells distance upper)

theorem rowPairSeed_exact (distance : Nat) (lower upper : Glyph) :
    rowPairSeed distance lower upper = configOr lower.seed (shift (0,(distance : Int)) upper.seed) := by
  rw [← shiftedRowCells_exact]
  funext p
  apply Bool.eq_iff_iff.mpr
  change (lower.cells ++ shiftedRowCells distance upper).contains p = true ↔
    (lower.cells.contains p || (shiftedRowCells distance upper).contains p) = true
  simp [List.contains_iff_mem,List.mem_append,Bool.or_eq_true]

def RowIndependentAt (high : Bool) (distance : Nat) : Prop :=
  ∀ lower upper : Glyph, ∀ time : Nat,
    evolve (rule high) time (rowPairSeed distance lower upper) =
      configOr (evolve (rule high) time lower.seed)
        (evolve (rule high) time (shift (0,(distance : Int)) upper.seed))

theorem rowIndependent_of_spacing (high : Bool) (distance : Nat) (safe : rowPeriod high ≤ distance) :
    RowIndependentAt high distance := by
  intro lower upper time
  rw [rowPairSeed_exact]
  induction time with
  | zero => rfl
  | succ n previous =>
    rw [evolve,previous]
    have next := row_pair_step high distance safe lower upper n
    rw [← evolve_shift] at next
    exact next

private structure Crossing where
  lower : Glyph
  upper : Glyph
  time : Nat
  site : Point
  a : Bool
  b : Bool
  joined : Bool

private def low : Glyph := ⟨true,false⟩
private def up : Glyph := ⟨false,true⟩
private def both : Glyph := ⟨true,true⟩

private def begins : Array Crossing := #[⟨low,low,1,(0,-2),false,false,true⟩]

private def common : Array Crossing := #[
  ⟨up,low,1,(0,1),false,false,true⟩,⟨up,low,2,(1,2),false,true,false⟩,
  ⟨up,low,1,(0,2),false,false,true⟩]

private def later : Array Crossing := #[
  ⟨up,low,2,(0,3),false,false,true⟩,⟨up,low,2,(1,4),false,false,true⟩,
  ⟨both,low,10,(1,5),false,false,true⟩]

private def crossings : (high : Bool) → Vector Crossing (rowPeriod high-1)
  | false => ⟨begins ++ #[⟨low,low,1,(1,-1),true,true,false⟩] ++ common ++
      #[⟨up,low,1,(1,3),true,true,false⟩] ++ later ++ #[
        ⟨both,low,18,(0,6),true,false,false⟩,⟨both,low,20,(0,7),false,false,true⟩,
        ⟨both,low,26,(0,8),false,false,true⟩],rfl⟩
  | true => ⟨begins ++ #[⟨up,low,1,(2,1),true,false,false⟩] ++ common ++
      #[⟨up,low,1,(2,3),true,false,false⟩] ++ later ++ #[⟨both,both,15,(0,5),false,false,true⟩],rfl⟩

private def verificationBox : PlanarRaster := ⟨(-8,-6),15,23⟩

private def Crossing.checked (w : Crossing) (high : Bool) (distance : Nat) : Bool :=
  let displaced := shiftedRowCells distance w.upper
  verificationBox.checksReading high w.time w.lower.cells w.site w.a &&
  verificationBox.checksReading high w.time displaced w.site w.b &&
  verificationBox.checksReading high w.time (w.lower.cells ++ displaced) w.site w.joined &&
  w.joined != (w.a || w.b)

set_option maxHeartbeats 12000000 in
private theorem crossingTable (high : Bool) :
    ((List.finRange (rowPeriod high-1)).all fun i => ((crossings high).get i).checked high (i.val+1)) = true := by
  cases high <;> decide +kernel

/-- Every smaller positive vertical period has a certified pointwise
    disagreement with the independently evolved pair. -/
theorem smaller_row_spacing_crosses (high : Bool) (distance : Nat) (positive : 0 < distance)
    (small : distance < rowPeriod high) :
    ∃ lower upper : Glyph, ∃ t : Nat, ∃ p : Point,
      evolve (rule high) t (rowPairSeed distance lower upper) p ≠
        (evolve (rule high) t lower.seed p ||
          evolve (rule high) t (shift (0,(distance : Int)) upper.seed) p) := by
  let i : Fin (rowPeriod high-1) := ⟨distance-1,by omega⟩
  let w := (crossings high).get i
  have included : i ∈ List.finRange (rowPeriod high-1) := List.mem_ofFn.mpr ⟨i,rfl⟩
  have accepted : w.checked high distance = true := by
    have exactDistance : i.val+1 = distance := by dsimp [i]; omega
    simpa only [exactDistance] using List.all_eq_true.mp (crossingTable high) i included
  simp only [Crossing.checked,Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨a,b⟩,c⟩,differs⟩ := accepted
  refine ⟨w.lower,w.upper,w.time,w.site,?_⟩
  have isolated : evolve (rule high) w.time (shift (0,(distance : Int)) w.upper.seed) w.site = w.b := by
    rw [← shiftedRowCells_exact]
    exact PlanarRaster.checksReading_sound b
  have alone : evolve (rule high) w.time w.lower.seed w.site = w.a :=
    PlanarRaster.checksReading_sound a
  have together : evolve (rule high) w.time (rowPairSeed distance w.lower w.upper) w.site = w.joined :=
    PlanarRaster.checksReading_sound c
  rw [alone,isolated,together]
  exact bne_iff_ne.mp differs

/-- Thirteen rows for Life and eleven for HighLife are both necessary
    and sufficient for universal vertical superposition in this family. -/
theorem rowIndependent_iff (high : Bool) (distance : Nat) (positive : 0 < distance) :
    RowIndependentAt high distance ↔ rowPeriod high ≤ distance := by
  constructor
  · intro passes
    by_cases enough : rowPeriod high ≤ distance
    · exact enough
    · obtain ⟨l,r,t,p,crossed⟩ := smaller_row_spacing_crosses high distance positive (by omega)
      exact False.elim (crossed (congrFun (passes l r t) p))
  · exact rowIndependent_of_spacing high distance

end CVLab.DelayedBlocks
