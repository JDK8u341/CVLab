import CVLab.ExteriorCutGrammar

namespace CVLab.CausalColumnSeam.ExteriorCut

private theorem movingQuiet (high : Bool) : probeRule high false 0 = false := by cases high <;> decide

/-- A witness is evaluated once in the moving band, with a shared
    trajectory for all of its slot groups. -/
def Bank.verifyBand (bank : Bank depth tracked span) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row width) : Bool :=
  let halo := bank.maxPhase.val
  let initial := MovingBand.sample (MovingBand.initial line rows) (span+2*halo) (origin-(halo : Int))
  let trace := MovingBand.adaptiveTrace (probeRule high) span halo initial
  (List.finRange (tracked+1)).all fun stage =>
    let phase : Fin (halo+1) := ⟨(bank.time stage).val,by have := bank.time_le_maxPhase stage; omega⟩
    let layer := trace.layer phase
    let clear := fun i : Nat => if fits : i < span then layer.isClear ⟨i,fits⟩ else true
    let front := fun i : Nat => if fits : i < span then layer.front ⟨i,fits⟩ else false
    (bank.requests stage).all fun q => checkInterval q clear front

theorem Bank.verifyBand_exact (bank : Bank depth tracked span) (high : Bool) (origin : Int)
    (line : Int → Bool) (rows : Int → Row width) :
    bank.verifyBand high origin line rows = true ↔ bank.Holds high origin line rows := by
  simp only [verifyBand,Holds,List.all_eq_true,mem_finRange,true_implies]
  apply forall_congr'
  intro stage
  apply forall_congr'
  intro q
  apply forall_congr'
  intro _
  rw [checkInterval_congr q _ (fun i => clearAt high (bank.time stage).val line rows (origin+(i : Int)))
    _ (fun i => frontAt high (bank.time stage).val line rows (origin+(i : Int))),
    checkInterval_exact,physical_exact]
  intro i fits
  simp only [dif_pos fits,MovingBand.CompactRaster.clear_expand,MovingBand.CompactRaster.front_expand,
    MovingBand.adaptiveLayer_exact _ (movingQuiet high)]
  have computed := MovingBand.layer_seed (probeRule high) (movingQuiet high) line rows span bank.maxPhase.val origin
    (⟨(bank.time stage).val,by have := bank.time_le_maxPhase stage; omega⟩) ⟨i,fits⟩
  change (cleared ((MovingBand.layer _ _).get ⟨i,fits⟩) = _) ∧ ((MovingBand.layer _ _).get ⟨i,fits⟩).get 0 = _
  rw [computed]
  exact ⟨rfl,rfl⟩

theorem Bank.verifyBand_eq_packed (bank : Bank depth tracked span) (high : Bool) (origin : Int)
    (line : Int → Bool) (rows : Int → Row width) :
    bank.verifyBand high origin line rows = bank.verifyPacked high origin line rows :=
  Bool.eq_iff_iff.mpr ((bank.verifyBand_exact high origin line rows).trans
    (bank.verifyPacked_exact high origin line rows).symm)

def Form.verifyBand (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row width) : Bool :=
  (form.compile bindings time).verifyBand high origin line rows

theorem Form.verifyBand_exact (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool)
    (rows : Int → Row width) :
    form.verifyBand bindings time high origin line rows = true ↔ form.Holds bindings time high origin line rows := by
  rw [verifyBand,Bank.verifyBand_exact,form.compile_physical]

theorem Form.verifyBand_substitute (form : Form Slot tracked span) (replace : ∀ {n}, Slot n → Form Next tracked n)
    (bindings : ∀ {n}, Next n → Requests tracked n) (time : Fin (tracked+1) → Fin (depth+1))
    (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row width) :
    (form.substitute replace).verifyBand bindings time high origin line rows =
      form.verifyBand (fun name => ((replace name).compile bindings time).requests) time high origin line rows := by
  simp only [verifyBand,compile_substitute]

end CVLab.CausalColumnSeam.ExteriorCut
