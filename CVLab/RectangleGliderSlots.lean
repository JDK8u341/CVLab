import CVLab.DelayedBlockRectangleGlider

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider

def slotPoint (time : Nat) (lane row : Int) (q : Point) : Point :=
  let d : Int := ↑(time/4)
  (7*lane+4*row+d+q.1,4*row+d+q.2)

private theorem transverse_bounds (phase : Fin 4) (q : Point) (hit : q ∈ pulsePhase phase) :
    -2 ≤ transverse q ∧ transverse q ≤ 1 := by
  have check : ∀ t : Fin 4, (pulsePhase t).all (fun p => decide (-2 ≤ transverse p ∧ transverse p ≤ 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (check phase) q hit)

theorem key_slotPoint (t : Nat) (lane row : Int) (q : Point)
    (localLive : q ∈ pulsePhase ⟨t%4,Nat.mod_lt _ (by decide)⟩) :
    DiagonalGliderGrid.observationKey (fun _ => 0) (t,slotPoint t lane row q) = some (lane,row) := by
  let phase : Fin 4 := ⟨t%4,Nat.mod_lt _ (by decide)⟩
  let base : Point := (7*lane+4*row+q.1,4*row+q.2)
  have delta : sub (slotPoint t lane row q) ((t/4 : Nat),(t/4 : Nat)) = base := by
    apply Prod.ext <;> dsimp [sub,slotPoint,base] <;> omega
  change DiagonalGliderGrid.phaseKey (fun _ => 0) phase
    (sub (slotPoint t lane row q) ((t/4 : Nat),(t/4 : Nat))) = _
  rw [delta]
  have transverseOk := transverse_bounds phase q localLive
  have localBool : finitePattern (pulsePhase phase) q = true := List.contains_iff_mem.mpr localLive
  have along := pulsePhase_long phase q localBool
  have la : laneAt base = lane := by
    dsimp [laneAt,transverse,base]; unfold transverse at transverseOk; omega
  have ro : (longitudinal base - (7*lane+2*0+phaseStart phase))/8 = row := by
    dsimp [longitudinal,base]; unfold longitudinal at along; omega
  unfold DiagonalGliderGrid.phaseKey
  dsimp only
  rw [la]
  let rowAt := (longitudinal base - (7*lane+2*0+phaseStart phase))/8
  change (if finitePattern (pulsePhase phase) (sub base (7*lane+(0+4*rowAt),0+4*rowAt)) then some (lane,rowAt) else none) = _
  dsimp only [rowAt]
  rw [ro]
  have localEq : sub base (7*lane+(0+4*row),0+4*row) = q := by
    apply Prod.ext <;> dsimp [sub,base] <;> omega
  simp only [localEq,localBool,if_true]

theorem read_iff_slotPoint (c : Cover l r) (time : Nat) (p : Point) :
    (prepare c time).read p = true ↔ ∃ (lane row : Int) (q : Point), slot c lane row = true ∧
      q ∈ pulsePhase ⟨time%4,Nat.mod_lt _ (by decide)⟩ ∧ p = slotPoint time lane row q := by
  let phase : Fin 4 := ⟨time%4,Nat.mod_lt _ (by decide)⟩
  constructor
  · let d : Int := ↑(time/4)
    let base := sub p (d,d)
    let lane := laneAt base
    let row := (longitudinal base - (7*lane+2*0+phaseStart phase))/8
    let q := sub base (7*lane+(0+4*row),0+4*row)
    change ((if finitePattern (pulsePhase phase) q then some (lane,row) else none) : Option (Int × Int)).elim false _ = true → _
    split
    next localBool =>
      intro bit
      refine ⟨lane,row,q,bit,List.contains_iff_mem.mp localBool,?_⟩
      apply Prod.ext <;> dsimp only [q,base,sub,slotPoint,Prod.fst,Prod.snd,d] <;> omega
    next => simp
  · rintro ⟨lane,row,q,bit,hit,rfl⟩
    change (DiagonalGliderGrid.observationKey (fun _ => 0) (time,slotPoint time lane row q)).elim false _ = true
    rw [key_slotPoint time lane row q hit]
    exact bit

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider
