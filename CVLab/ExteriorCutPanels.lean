import CVLab.PackedExteriorBank

namespace CVLab.CausalColumnSeam.ExteriorCut

def panelStride (span halo : Nat) : Nat := span+2*halo+1

def panelOrigin (span halo index : Nat) : Int := ((index*panelStride span halo : Nat) : Int)

/-- Place disjoint panels with the halo required for every cut up to
    `halo`. A row at a panel edge is only used by its own panel. -/
def packPanels (span halo : Nat) (panels : Fin count → Int → A) (outside : A) (y : Int) : A :=
  if 0 ≤ y+(halo : Int) then
    let index := (y+(halo : Int)).toNat / panelStride span halo
    if fits : index < count then panels ⟨index,fits⟩ (y-panelOrigin span halo index) else outside
  else outside

theorem packPanels_at (span halo : Nat) (panels : Fin count → Int → A) (outside : A)
    (index : Fin count) (y : Int) (lo : -(halo : Int) ≤ y) (hi : y < (span : Int)+(halo : Int)) :
    packPanels span halo panels outside (panelOrigin span halo index.val+y) = panels index y := by
  let stride := panelStride span halo
  let offset := (y+(halo : Int)).toNat
  let origin := panelOrigin span halo index.val
  have stride_pos : 0 < stride := by dsimp [stride,panelStride]; omega
  have offset_cast : (offset : Int) = y+(halo : Int) := Int.toNat_of_nonneg (by omega)
  have offset_fits : offset < stride := by dsimp [stride,panelStride]; omega
  have origin_nonnegative : 0 ≤ origin := Int.ofNat_zero_le _
  have total_nonnegative : 0 ≤ origin+y+(halo : Int) := by omega
  have address : (origin+y+(halo : Int)).toNat = offset+index.val*stride := by
    apply Int.ofNat.inj
    change (( (origin+y+(halo : Int)).toNat : Nat) : Int) = ((offset+index.val*stride : Nat) : Int)
    rw [Int.toNat_of_nonneg total_nonnegative,Int.natCast_add,offset_cast]
    change origin+y+(halo : Int) = y+(halo : Int)+origin
    omega
  have panel : (origin+y+(halo : Int)).toNat / stride = index.val := by
    rw [address,Nat.mul_comm index.val stride,Nat.add_mul_div_left _ _ stride_pos,Nat.div_eq_of_lt offset_fits,Nat.zero_add]
  unfold packPanels
  rw [if_pos total_nonnegative]
  change (if fits : (origin+y+(halo : Int)).toNat / stride < count then
    panels ⟨_,fits⟩ (origin+y-panelOrigin span halo ((origin+y+(halo : Int)).toNat / stride)) else outside) = _
  simp only [panel,dif_pos index.isLt,show origin+y-panelOrigin span halo index.val = y by
    change origin+y-origin = y; omega]

theorem window_packPanels (span halo phase : Nat) (withinHalo : phase ≤ halo)
    (panels : Fin count → Int → A) (outside : A) (index : Fin count) (i : Nat) (fits : i < span) :
    window phase (packPanels span halo panels outside) (panelOrigin span halo index.val+(i : Int)) =
      window phase (panels index) (i : Int) := by
  funext j
  have each := j.isLt
  let y := (i : Int)-(phase : Int)+(j.val : Int)
  change packPanels span halo panels outside (panelOrigin span halo index.val+(i : Int)-(phase : Int)+(j.val : Int)) =
    panels index y
  have place : panelOrigin span halo index.val+(i : Int)-(phase : Int)+(j.val : Int) =
      panelOrigin span halo index.val+y := by dsimp [y]; omega
  rw [place]
  exact packPanels_at span halo panels outside index y (by dsimp [y]; omega) (by dsimp [y]; omega)

theorem physical_packPanels (q : QuietProbe.Observation span) (high : Bool)
    (halo phase : Nat) (withinHalo : phase ≤ halo) (lines : Fin count → Int → Bool)
    (rows : Fin count → Int → Row width) (index : Fin count) :
    physical q high phase (panelOrigin span halo index.val) (packPanels span halo lines false)
      (packPanels span halo rows ⟨0,Nat.two_pow_pos width⟩) ↔
    physical q high phase 0 (lines index) (rows index) := by
  rw [physical_exact,physical_exact,← checkInterval_exact,← checkInterval_exact]
  simp only [Int.zero_add]
  have flags (i : Nat) (fits : i < span) :
      clearAt high phase (packPanels span halo lines false) (packPanels span halo rows ⟨0,Nat.two_pow_pos width⟩)
        (panelOrigin span halo index.val+(i : Int)) = clearAt high phase (lines index) (rows index) (i : Int) ∧
      frontAt high phase (packPanels span halo lines false) (packPanels span halo rows ⟨0,Nat.two_pow_pos width⟩)
        (panelOrigin span halo index.val+(i : Int)) = frontAt high phase (lines index) (rows index) (i : Int) := by
    have lineEq := window_packPanels span halo phase withinHalo lines false index i fits
    have rowsEq := window_packPanels span halo phase withinHalo rows ⟨0,Nat.two_pow_pos width⟩ index i fits
    simp only [clearAt,frontAt,lineEq,rowsEq,and_self]
  rw [checkInterval_congr q _ _ _ _ flags]

end CVLab.CausalColumnSeam.ExteriorCut
