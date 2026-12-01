import CVLab.AdaptiveExteriorBand
import CVLab.PhysicalSeamRank
import CVLab.SharedSeamRanks

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

open PhysicalRank (fullLine representative representative_front representative_clear)

private def haloExterior (depth : Nat) (marker : Bool) : Int → Row 1 :=
  representative (if marker then depth+2 else 0)

/-- One center row and its complete vertical halo. The optional live
    exterior cell is on the farthest included row. -/
def haloRaster (depth : Nat) (marker : Bool) : Raster 1 (1+2*depth) :=
  sample (initial fullLine (haloExterior depth marker)) (1+2*depth) (-(depth : Int))

private theorem initial_at_one (tag : Nat) (y : Int) :
    initial fullLine (representative tag) y (1 : Fin 2) =
      decide (0 < tag ∧ y = (tag : Int)-2) := by
  change (if decide (0 < tag ∧ y = (tag : Int)-2) then (1 : Row 1) else 0).val.testBit 0 = _
  cases h : decide (0 < tag ∧ y = (tag : Int)-2) <;> rfl

theorem haloRaster_cell (depth : Nat) (marker : Bool) (y : Fin (1+2*depth)) (x : Fin 2) :
    (haloRaster depth marker)[y.val][x.val] =
      if x.val = 0 then true else (marker && (y.val == 2*depth)) := by
  have which : x = 0 ∨ x = 1 := by
    have bound := x.isLt
    by_cases zero : x.val = 0
    · exact .inl (Fin.ext zero)
    · exact .inr (Fin.ext (by omega))
  rcases which with rfl | rfl
  · simp only [haloRaster,sample,Vector.getElem_ofFn,Fin.val_zero,if_true]
    rfl
  · simp only [haloRaster,sample,Vector.getElem_ofFn,Fin.val_one,show ¬ (1 : Nat) = 0 by decide,if_false]
    change initial fullLine (representative (if marker then depth+2 else 0))
      (-(depth : Int)+(y.val : Int)) (1 : Fin 2) = (marker && (y.val == 2*depth))
    rw [initial_at_one]
    cases marker
    · simp
    · apply Bool.eq_iff_iff.mpr
      simp only [if_true,Bool.true_and,decide_eq_true_eq,beq_iff_eq]
      omega

theorem halo_one_cell (depth : Nat) (y : Fin (1+2*depth)) (x : Fin 2) :
    (haloRaster depth false)[y.val][x.val] ≠ (haloRaster depth true)[y.val][x.val] ↔
      y.val = 2*depth ∧ x.val = 1 := by
  rw [haloRaster_cell,haloRaster_cell]
  by_cases seam : x.val = 0
  · simp [seam]
  · have one : x.val = 1 := by have := x.isLt; omega
    simp [seam,one,beq_iff_eq]

private theorem first_front_example (high : Bool) (remaining : Nat) :
    frontAt high (remaining+1) fullLine (haloExterior (remaining+1) false) 0 = true ∧
      frontAt high (remaining+1) fullLine (haloExterior (remaining+1) true) 0 = false := by
  have early (tag : Nat) :
      frontAt high (remaining+1) fullLine (representative tag) 0 = true ↔
        ∀ z : Int, 0-(remaining : Int) ≤ z → z ≤ 0+(remaining : Int) →
          frontAt high 1 fullLine (representative tag) z = true := by
    rw [show remaining+1 = 1+remaining by omega]
    exact frontAt_later_iff high 1 remaining fullLine (representative tag) 0
      (fun j _ _ => representative_clear high tag j)
  constructor
  · apply (early 0).mpr
    intro z _ _
    cases pulse : frontAt high 1 fullLine (representative 0) z
    · exact False.elim (by have bad := (representative_front high 0 z).mp pulse; omega)
    · rfl
  · cases pulse : frontAt high (remaining+1) fullLine (haloExterior (remaining+1) true) 0
    · rfl
    · have all := (early (remaining+1+2)).mp pulse
      have wrong := all (remaining : Int) (by omega) (by omega)
      have interrupt : frontAt high 1 fullLine (representative (remaining+1+2)) (remaining : Int) = false :=
        (representative_front high _ _).mpr ⟨by omega,.inl (by omega)⟩
      rw [interrupt] at wrong
      contradiction

/-- Removing even the farthest halo row from the clearance test can
    identify physically different front observations at every depth. -/
theorem halo_front_separates (high : Bool) (remaining : Nat) :
    ((adaptiveTrace (probeRule high) 1 (remaining+1) (haloRaster (remaining+1) false)).layer
      (Fin.last (remaining+1))).front 0 = true ∧
    ((adaptiveTrace (probeRule high) 1 (remaining+1) (haloRaster (remaining+1) true)).layer
      (Fin.last (remaining+1))).front 0 = false := by
  have quiet : probeRule high false 0 = false := by cases high <;> decide
  have reads (marker : Bool) :
      ((adaptiveTrace (probeRule high) 1 (remaining+1) (haloRaster (remaining+1) marker)).layer
        (Fin.last (remaining+1))).front 0 =
          frontAt high (remaining+1) fullLine (haloExterior (remaining+1) marker) 0 := by
    rw [CompactRaster.front_expand,adaptiveLayer_exact _ quiet]
    have sampleValue := layer_seed (probeRule high) quiet fullLine (haloExterior (remaining+1) marker)
      1 (remaining+1) 0 (Fin.last (remaining+1)) (0 : Fin 1)
    simp only [Int.zero_sub,Fin.val_last,Fin.val_zero,Int.natCast_zero,Int.zero_add] at sampleValue
    change ((layer _ (Fin.last (remaining+1))).get 0).get 0 = _
    rw [haloRaster,sampleValue]
    rfl
  rw [reads,reads]
  exact first_front_example high remaining

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand
