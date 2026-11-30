import CVLab.StencilVerticalReadout
import CVLab.StencilSeamQuotient
import CVLab.LinearTransferRecurrence

namespace CVLab.StencilCompletion

open BooleanPolynomial (parity parity_add)
open OddSupport (readBits writeBits readBits_writeBits)

private def xorOver {α : Type} (items : List α) (f : α → Bool) : Bool :=
  items.foldr (fun x acc => Bool.xor (f x) acc) false

private theorem xorOver_add {α : Type} (items : List α) (f g : α → Bool) :
    xorOver items (fun a => Bool.xor (f a) (g a)) =
      Bool.xor (xorOver items f) (xorOver items g) := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    simp only [xorOver,List.foldr_cons] at ih ⊢
    rw [ih]
    generalize rest.foldr (fun x acc => (f x).xor acc) false = left
    generalize rest.foldr (fun x acc => (g x).xor acc) false = right
    cases f a <;> cases g a <;> cases left <;> cases right <;> decide

private def xorRows (f : Row5 → Bool) : Bool := xorOver (List.finRange 32) f

private theorem xorRows_add (f g : Row5 → Bool) :
    xorRows (fun a => Bool.xor (f a) (g a)) = Bool.xor (xorRows f) (xorRows g) :=
  xorOver_add _ _ _

private theorem xorRows_parity (f : Row5 → Nat) :
    xorRows (fun a => parity (f a)) = parity (sumRows f) := by
  unfold xorRows sumRows
  generalize List.finRange 32 = rows
  induction rows with
  | nil => rfl
  | cons head rest ih =>
    simp only [xorOver,List.foldr_cons,List.map_cons,List.sum_cons,parity_add] at ih ⊢
    rw [ih]

def seamIndex (a b : Row5) : Fin 1024 :=
  ⟨32*a.val+b.val,by have := a.isLt; have := b.isLt; omega⟩

private theorem seamIndex_pack (a b : Row5) : seamFromIndex (seamIndex a b).val = (a,b) := by
  have smallA := a.isLt
  have smallB := b.isLt
  apply Prod.ext <;> apply Fin.ext
  · change ((32*a.val+b.val)/32)%32 = a.val
    omega
  · change (32*a.val+b.val)%32 = b.val
    omega

def parityState (counts : RowWeights) : BitVec 1024 :=
  writeBits fun i =>
    let ab := seamFromIndex i.val
    parity (counts ab.1 ab.2)

private theorem parityState_at (counts : RowWeights) (a b : Row5) :
    readBits (parityState counts) (seamIndex a b) = parity (counts a b) := by
  simp only [parityState,readBits_writeBits,seamIndex_pack]

def parityStep (high : Bool) (want : Row3) (old : BitVec 1024) : BitVec 1024 :=
  writeBits fun i =>
    let bc := seamFromIndex i.val
    xorRows fun a => readBits old (seamIndex a bc.1) && (middleRow high a bc.1 bc.2 == want)

theorem parityStep_exact (high : Bool) (want : Row3) (old : RowWeights) :
    parityStep high want (parityState old) = parityState (scanCount high want old) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  let pos : Fin 1024 := ⟨i,bound⟩
  let bc := seamFromIndex i
  change readBits _ pos = readBits _ pos
  simp only [parityStep,readBits_writeBits]
  conv => rhs; simp only [parityState,readBits_writeBits]
  change xorRows (fun a => readBits (parityState old) (seamIndex a bc.1) &&
    (middleRow high a bc.1 bc.2 == want)) = parity (scanCount high want old bc.1 bc.2)
  rw [scanCount,← xorRows_parity]
  apply congrArg xorRows
  funext a
  rw [parityState_at]
  unfold rowFilter
  cases middleRow high a bc.1 bc.2 == want <;> simp [bit,parity]

theorem parityStep_add (high : Bool) (want : Row3) (a b : BitVec 1024) :
    parityStep high want (a ^^^ b) = parityStep high want a ^^^ parityStep high want b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [BitVec.getLsbD_xor]
  let pos : Fin 1024 := ⟨i,bound⟩
  change readBits _ pos = Bool.xor (readBits _ pos) (readBits _ pos)
  simp only [parityStep,readBits_writeBits]
  simp only [readBits,BitVec.getLsbD_xor,Bool.and_xor_distrib_right,xorRows_add]

theorem parityStep_zero (high : Bool) (want : Row3) : parityStep high want 0 = 0 := by
  simpa only [BitVec.xor_self] using parityStep_add high want 0 0

def parityFinish (bits : BitVec 1024) : Bool :=
  xorRows fun a => xorRows fun b => readBits bits (seamIndex a b)

theorem parityFinish_exact (counts : RowWeights) :
    parityFinish (parityState counts) = parity (weightTotal counts) := by
  simp only [parityFinish,parityState_at,weightTotal,xorRows_parity]

theorem parityFinish_add (a b : BitVec 1024) :
    parityFinish (a ^^^ b) = Bool.xor (parityFinish a) (parityFinish b) := by
  simp only [parityFinish,readBits,BitVec.getLsbD_xor,xorRows_add]

theorem parityFinish_zero : parityFinish 0 = false := by
  simpa only [BitVec.xor_self,Bool.xor_self] using parityFinish_add 0 0

def parityWindow (high : Bool) (bits : BitVec 1024) : BitVec 1024 :=
  parityStep high 0 (parityStep high 2 (parityStep high 2 bits))

theorem parityWindow_add (high : Bool) (a b : BitVec 1024) :
    parityWindow high (a ^^^ b) = parityWindow high a ^^^ parityWindow high b := by
  simp only [parityWindow,parityStep_add]

theorem parityWindow_zero (high : Bool) : parityWindow high 0 = 0 := by
  simp only [parityWindow,parityStep_zero]

theorem parityWindow_exact (high : Bool) (old : RowWeights) :
    parityWindow high (parityState old) = parityState (scanRows high old [2,2,0]) := by
  simp only [parityWindow,parityStep_exact,scanRows,List.foldl_cons,List.foldl_nil]

private theorem iterate_seed {α : Type} (f : α → α) (n : Nat) (x : α) :
    iterate f n (f x) = f (iterate f n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem parityWindow_prefix (high : Bool) (n : Nat) (old : RowWeights) :
    iterate (parityWindow high) n (parityState old) =
      parityState (scanRows high old (overlapWord n)) := by
  induction n generalizing old with
  | zero => rfl
  | succ n ih =>
    rw [iterate,← iterate_seed (parityWindow high) n (parityState old),
      parityWindow_exact,ih,overlapWord,scanRows_append]

def parityStart : BitVec 1024 := parityState (fun _ _ => 1)

/-- A fixed-size bit vector computes the parity of plane preimage counts
    at every length. It stores counts modulo two on the current seam. -/
theorem stripReadout_parity (high : Bool) (n : Nat) :
    parity (acceptingInputs (stripReadout high n)).length =
      parityFinish (iterate (parityWindow high) n parityStart) := by
  rw [stripReadout_count,parityStart,parityWindow_prefix,parityFinish_exact,rowWordCount]

/-- A dependency certified on the local transfer gives a recurrence for
    actual plane preimage parity. -/
theorem stripReadout_parity_recurrence (high : Bool) (degree : Nat) (shifts : List Nat)
    (relation : iterate (parityWindow high) degree parityStart =
      xorWords (shifts.map fun i => iterate (parityWindow high) i parityStart)) (age : Nat) :
    parity (acceptingInputs (stripReadout high (degree+age))).length =
      shifts.foldr (fun i rest => Bool.xor
        (parity (acceptingInputs (stripReadout high (i+age))).length) rest) false := by
  simp only [stripReadout_parity]
  exact linearTransfer_readout_recurrence (parityWindow high) (parityWindow_zero high)
    (parityWindow_add high) parityFinish parityFinish_zero parityFinish_add parityStart
    degree shifts relation age

end CVLab.StencilCompletion
