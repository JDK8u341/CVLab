import CVLab.DelayedBlockRectangleGlider

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider

/-- Signed row displacement when comparing time s to time t. Four diagonal
    translations correspond to one slot. -/
def rowShift (s t : Nat) : Int := ((↑(s/4) : Int) - ↑(t/4))/4

private theorem aligned_drift (s t : Nat) (sync : s%16 = t%16) :
    (↑(s/4) : Int) = ↑(t/4) + 4*rowShift s t := by
  unfold rowShift
  omega

private theorem phaseKey_add_rows (phase : Fin 4) (p : Point) (h : Int) :
    DiagonalGliderGrid.phaseKey (fun _ => 0) phase (add p (4*h,4*h)) =
      (DiagonalGliderGrid.phaseKey (fun _ => 0) phase p).map (fun ij => (ij.1,ij.2+h)) := by
  let q := add p (4*h,4*h)
  let row (site : Point) := (longitudinal site - (7*laneAt site+2*0+phaseStart phase))/8
  let offset (site : Point) := sub site (7*laneAt site+(0+4*row site),0+4*row site)
  have laneEq : laneAt q = laneAt p := by
    dsimp [laneAt,transverse,q,add]
    omega
  have rowEq : row q = row p + h := by
    dsimp only [row]
    rw [laneEq]
    dsimp [q,add,longitudinal]
    omega
  have offsetEq : offset q = offset p := by
    dsimp only [offset]
    rw [laneEq,rowEq]
    apply Prod.ext <;> dsimp [q,add,sub] <;> omega
  change (if finitePattern (pulsePhase phase) (offset q) then some (laneAt q,row q) else none) =
    (if finitePattern (pulsePhase phase) (offset p) then some (laneAt p,row p) else none).map _
  rw [offsetEq,laneEq,rowEq]
  split <;> rfl

/-- At congruent clocks every observation, including a geometrically blank
    cell, selects the translated slot or the same absence of a slot. -/
theorem observationKey_shift (s t : Nat) (sync : s%16 = t%16) (p : Point) :
    DiagonalGliderGrid.observationKey (fun _ => 0) (t,p) =
      (DiagonalGliderGrid.observationKey (fun _ => 0) (s,p)).map
        (fun ij => (ij.1,ij.2 + rowShift s t)) := by
  let ds : Int := ↑(s/4)
  let dt : Int := ↑(t/4)
  have drift : ds = dt + 4*rowShift s t := aligned_drift s t sync
  have shiftEq : sub p (dt,dt) = add (sub p (ds,ds)) (4*rowShift s t,4*rowShift s t) := by
    apply Prod.ext <;> dsimp only [sub,add,Prod.fst,Prod.snd] <;> omega
  let ps : Fin 4 := ⟨s%4,Nat.mod_lt _ (by decide)⟩
  let pt : Fin 4 := ⟨t%4,Nat.mod_lt _ (by decide)⟩
  have phaseEq : pt = ps := Fin.ext (show t%4 = s%4 by omega)
  change DiagonalGliderGrid.phaseKey _ pt (sub p (dt,dt)) = (DiagonalGliderGrid.phaseKey _ ps _).map _
  rw [phaseEq,shiftEq,phaseKey_add_rows]

/-- An exact payload comparison on the entire integer slot lattice, also
    when the two finite rectangles have different sizes or are empty. -/
theorem plane_eq_iff_slot_shift (a : Cover l r) (b : Cover l' r') (s t : Nat) (sync : s%16 = t%16) :
    (prepare a s).read = (prepare b t).read ↔
      ∀ lane row, slot a lane row = slot b lane (row + rowShift s t) := by
  constructor
  · intro same lane row
    have atMarker := congrFun same (marker s lane row)
    rw [marker_slot] at atMarker
    change slot a lane row =
      (DiagonalGliderGrid.observationKey (fun _ => 0) (t,marker s lane row)).elim false _ at atMarker
    simpa only [observationKey_shift s t sync,marker_key,Option.map_some,Option.elim_some] using atMarker
  · intro agree
    funext p
    change (DiagonalGliderGrid.observationKey (fun _ => 0) (s,p)).elim false _ =
      (DiagonalGliderGrid.observationKey (fun _ => 0) (t,p)).elim false _
    rw [observationKey_shift s t sync]
    cases h : DiagonalGliderGrid.observationKey (fun _ => 0) (s,p) with
    | none => rfl
    | some ij => exact agree ij.1 ij.2

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider
