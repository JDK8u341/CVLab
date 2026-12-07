import CVLab.PeriodicColumnCone
import CVLab.PeriodicThirdBand
import CVLab.PackedPlanarReplay

namespace CVLab.PeriodicColumns

private def preceding (blank : α) (col : Vector α depth) (p : Fin depth) (delta : Nat) : α :=
  if h : delta ≤ p.val then col[p.val-delta]'(by have := p.isLt; omega) else blank

private def layerNeighbors (blank : α) (l m r : Vector α depth) (p : Fin depth) : List α :=
  [preceding blank l p 2, preceding blank m p 2, preceding blank r p 2,
   preceding blank l p 1, preceding blank r p 1, l[p.val], m[p.val], r[p.val]]

private def layerStep (blank : α) (update : α → List α → α)
    (l m r : Vector α depth) : Vector α depth :=
  Vector.ofFn fun p => update (preceding blank m p 1) (layerNeighbors blank l m r p)

/-- Each depth uses the same neighborhood. The old lines below the
leading line are supplied as zero. -/
def layerColumnStep (high : Bool) (l m r : Vector Bool depth) : Vector Bool depth :=
  layerStep false (fun c ns => planarRule high c (ns.countP id)) l m r

def packedLayerStep (high : Bool) (l m r : Vector (BitVec lanes) depth) : Vector (BitVec lanes) depth :=
  layerStep 0 (PlanarRaster.packedLifeLike high) l m r

theorem packedLayerStep_read (high : Bool) (i : Nat) (fits : i < lanes) (l m r : Vector (BitVec lanes) depth) :
    (packedLayerStep high l m r).map (·.getLsbD i) =
      layerColumnStep high (l.map (·.getLsbD i)) (m.map (·.getLsbD i)) (r.map (·.getLsbD i)) := by
  have blank : (0 : BitVec lanes).getLsbD i = false := BitVec.getLsbD_zero
  have earlier (col : Vector (BitVec lanes) depth) (p : Fin depth) (delta : Nat) :
      (preceding 0 col p delta).getLsbD i = preceding false (col.map (·.getLsbD i)) p delta := by
    unfold preceding
    split
    · simp only [Vector.getElem_map,Fin.val_mk]
    · exact blank
  apply Vector.ext
  intro p room
  simp only [packedLayerStep,layerColumnStep,layerStep,Vector.getElem_ofFn,Vector.getElem_map]
  rw [PlanarRaster.packedLifeLike_bit high _ _ (by change 8 ≤ 8; decide) i fits]
  simp only [layerNeighbors,List.map_cons,List.map_nil,earlier,Vector.getElem_map,planarRule]

private def physicalLayer (high : Bool) (row : Int → Bool) (origin : Int) (depth t : Nat) (x : Int) :
    Vector Bool depth :=
  Vector.ofFn fun p => evolve (planarRule high) t (rowSeed origin row) (x,origin-t+p.val)

private theorem layerStep_physical (high : Bool) (row : Int → Bool) (origin : Int) (depth t : Nat) (x : Int) :
    physicalLayer high row origin depth (t+1) x =
      layerColumnStep high (physicalLayer high row origin depth t (x-1))
        (physicalLayer high row origin depth t x) (physicalLayer high row origin depth t (x+1)) := by
  let pre := evolve (planarRule high) t (rowSeed origin row)
  have quiet : planarRule high false 0 = false := by cases high <;> rfl
  have ext (z : Int) (p : Fin depth) (k : Nat) :
      preceding false (physicalLayer high row origin depth t z) p k = pre (z,origin-t+p.val-k) := by
    unfold preceding
    split
    · next fits =>
      simp only [physicalLayer,Vector.getElem_ofFn,Fin.val_mk]
      change pre (z,origin-(t : Int)+((p.val-k : Nat) : Int)) = _
      rw [show origin-(t : Int)+((p.val-k : Nat) : Int) = origin-t+(p.val : Int)-k by omega]
    · next absent =>
      symm
      exact beforeFront (planarRule high) quiet origin _ (by
        intro q lo
        have ne : q.2 ≠ origin := by omega
        simp [rowSeed,beq_eq_false_iff_ne.mpr ne]) t _ (by change origin-(t : Int)+p.val-k < origin-t; omega)
  apply Vector.ext
  intro i fits
  simp only [physicalLayer,Vector.getElem_ofFn,layerColumnStep,layerStep,layerNeighbors]
  change step (planarRule high) pre (x,origin-((t+1 : Nat) : Int)+i) = _
  rw [show origin-((t+1 : Nat) : Int)+i = origin-(t : Int)+i-1 by omega, ← innerStep_planar]
  have neighbor (z : Int) (k : Nat) :
      preceding false (physicalLayer high row origin depth t z) ⟨i,fits⟩ k = pre (z,origin-t+i-k) :=
    ext z ⟨i,fits⟩ k
  unfold physicalLayer at neighbor
  simp only [neighbor,innerStep,innerCount,List.countP_cons,List.countP_nil,id_eq,bit,
    show origin-(t : Int)+i-1-1 = origin-t+i-2 by omega,
    show origin-(t : Int)+i-1+1 = origin-t+i by omega]
  simp only [pre,show ((1 : Nat) : Int) = 1 by rfl,show ((2 : Nat) : Int) = 2 by rfl]
  congr 1
  omega

/-- The first three lines at age one equal the one-dimensional erosion.
Every deeper line starts blank. -/
def erodedLayers (depth : Nat) (blank alive : α) : Vector α depth :=
  Vector.ofFn fun p => if p.val < 3 then alive else blank

private theorem physicalLayer_first (high : Bool) (row : Int → Bool) (origin : Int) (depth : Nat) (x : Int) :
    physicalLayer high row origin depth 1 x = erodedLayers depth false (rowErode row x) := by
  apply Vector.ext
  intro i fits
  simp only [physicalLayer,erodedLayers,Vector.getElem_ofFn,Fin.val_mk]
  have init (z delta : Int) :
      rowSeed origin row (z,origin-1+(i : Int)+delta) =
        (decide ((i : Int) = 1-delta) && row z) := by
    by_cases atSeed : (i : Int) = 1-delta
    · simp only [rowSeed, show origin-1+(i : Int)+delta = origin by omega,
        beq_self_eq_true,decide_eq_true atSeed]
    · have away : origin-1+(i : Int)+delta ≠ origin := by omega
      simp only [rowSeed,beq_eq_false_iff_ne.mpr away,decide_eq_false atSeed]
  rw [show 1 = 0+1 by rfl,evolve,← innerStep_planar]
  change innerStep (planarRule high) (fun z => rowSeed origin row (z,origin-1+(i : Int)-1))
    (fun z => rowSeed origin row (z,origin-1+(i : Int)))
    (fun z => rowSeed origin row (z,origin-1+(i : Int)+1)) x = _
  have low (z : Int) := init z (-1)
  have mid (z : Int) := init z 0
  have top (z : Int) := init z 1
  simp only [Int.add_neg_eq_sub,Int.add_zero,
    show (1 : Int)-(-1) = 2 by decide,show (1 : Int)-0 = 1 by decide,
    show (1 : Int)-1 = 0 by decide] at low mid top
  simp only [innerStep,innerCount,low,mid,top]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | farther
  · simp only [if_pos (by decide : 0 < 3),rowErode]
    cases high <;> cases row (x-1) <;> cases row x <;> cases row (x+1) <;> decide
  · simp only [if_pos (by decide : 1 < 3),rowErode]
    cases high <;> cases row (x-1) <;> cases row x <;> cases row (x+1) <;> decide
  · simp only [if_pos (by decide : 2 < 3),rowErode]
    cases high <;> cases row (x-1) <;> cases row x <;> cases row (x+1) <;> decide
  · simp only [decide_eq_false (by omega : (i : Int) ≠ 0),decide_eq_false (by omega : (i : Int) ≠ 1),
      decide_eq_false (by omega : (i : Int) ≠ 2),Bool.false_and,if_neg (by omega : ¬ i < 3)]
    cases high <;> rfl

private theorem iter_succ_from_one (t : Nat) : iterate Nat.succ t 1 = t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate,ih]

private theorem erodedLayerCone_exact (high : Bool) (row : Int → Bool) (origin : Int) (depth t : Nat) (x : Int) :
    runColumnCone (layerColumnStep high) t
      (Vector.ofFn fun i => erodedLayers depth false (rowErode row (x-t+i.val))) =
      physicalLayer high row origin depth (t+1) x := by
  let atTime := physicalLayer high row origin depth
  have same := runColumnCone_exact Nat.succ atTime (layerColumnStep high)
    (layerStep_physical high row origin depth) t 1 x
  simpa only [atTime,iter_succ_from_one,physicalLayer_first] using same

theorem erodedLayerCone_read (high : Bool) (row : Int → Bool) (origin : Int) (depth t : Nat)
    (x : Int) (i : Fin depth) :
    (runColumnCone (layerColumnStep high) t
      (Vector.ofFn fun j => erodedLayers depth false (rowErode row (x-t+j.val))))[i.val] =
      evolve (planarRule high) (t+1) (rowSeed origin row) (x,origin-((t+1 : Nat) : Int)+i.val) := by
  rw [erodedLayerCone_exact high row origin]
  simp only [physicalLayer,Vector.getElem_ofFn]

theorem erodedLayerWindow_read (high : Bool) (row : Int → Bool) (origin : Int)
    (depth t width : Nat) (x : Int) (j : Fin width) (i : Fin depth) :
    ((runColumnWindow (layerColumnStep high) width t
      (Vector.ofFn fun k => erodedLayers depth false (rowErode row (x-t+k.val))))[j.val])[i.val] =
      evolve (planarRule high) (t+1) (rowSeed origin row)
        (x+j.val,origin-((t+1 : Nat) : Int)+i.val) := by
  let atTime := physicalLayer high row origin depth
  have same := runColumnWindow_exact Nat.succ atTime (layerColumnStep high)
    (layerStep_physical high row origin depth) width t 1 x
  simp only [atTime,iter_succ_from_one,physicalLayer_first] at same
  rw [same]
  simp only [physicalLayer,Vector.getElem_ofFn]

/-- Read a finite moving column directly from the physical plane. -/
def movingLayerColumn := physicalLayer

theorem movingLayerColumn_step (high : Bool) (row : Int → Bool) (origin : Int)
    (depth t : Nat) (x : Int) :
    movingLayerColumn high row origin depth (t+1) x =
      layerColumnStep high (movingLayerColumn high row origin depth t (x-1))
        (movingLayerColumn high row origin depth t x) (movingLayerColumn high row origin depth t (x+1)) :=
  layerStep_physical high row origin depth t x

theorem movingLayerColumn_read (high : Bool) (row : Int → Bool) (origin : Int) (depth t : Nat)
    (x : Int) (i : Fin depth) :
    (movingLayerColumn high row origin depth t x)[i.val] =
      evolve (planarRule high) t (rowSeed origin row) (x,origin-t+i.val) := by
  simp only [movingLayerColumn,physicalLayer,Vector.getElem_ofFn]

theorem erodedLayerWindow_exact (high : Bool) (row : Int → Bool) (origin : Int)
    (depth t width : Nat) (x : Int) :
    runColumnWindow (layerColumnStep high) width t
      (Vector.ofFn fun k => erodedLayers depth false (rowErode row (x-t+k.val))) =
      Vector.ofFn (fun j : Fin width => movingLayerColumn high row origin depth (t+1) (x+j.val)) := by
  have same := runColumnWindow_exact Nat.succ (physicalLayer high row origin depth) (layerColumnStep high)
    (layerStep_physical high row origin depth) width t 1 x
  simpa only [iter_succ_from_one,physicalLayer_first,movingLayerColumn] using same

end CVLab.PeriodicColumns
