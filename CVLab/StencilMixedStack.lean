import CVLab.StencilStackPorts

namespace CVLab.StencilCompletion

/-- A leaf is a nonempty run at spacing three. A join either identifies one
    input row (spacing four) or juxtaposes the two strips (spacing five). -/
inductive MixedStack where
  | run (extraWindows : Nat)
  | join (sharedRow : Bool) (lower upper : MixedStack)

namespace MixedStack

def seamRows (sharedRow : Bool) : Nat := if sharedRow then 1 else 0

theorem seamRows_le (sharedRow : Bool) : seamRows sharedRow ≤ 1 := by
  cases sharedRow <;> decide

def height : MixedStack → Nat
  | .run count => (overlapWord (count+1)).length+2
  | .join shared low high => low.height+(high.height-seamRows shared)

def width : MixedStack → Nat
  | .run count => 5*((overlapWord (count+1)).length+2)
  | .join shared low high => low.width+(high.width-5*seamRows shared)

theorem width_eq (stack : MixedStack) : stack.width = 5*stack.height := by
  induction stack with
  | run => rfl
  | join shared low high lo hi =>
    simp only [width,height,lo,hi,Nat.mul_add,Nat.mul_sub_left_distrib]

theorem height_ge (stack : MixedStack) : 5 ≤ stack.height := by
  induction stack with
  | run count =>
    simp only [height,overlapWord_length]
    omega
  | join shared low high lo hi =>
    change 5 ≤ low.height+(high.height-seamRows shared)
    omega

theorem width_ge (stack : MixedStack) : 5 ≤ stack.width := by
  rw [width_eq]
  have := stack.height_ge
  omega

def windows : MixedStack → Nat
  | .run count => count+1
  | .join _ low high => low.windows+high.windows

def separatorRows : MixedStack → Nat
  | .run _ => 0
  | .join shared low high => low.separatorRows+high.separatorRows+(2-seamRows shared)

theorem height_formula (stack : MixedStack) :
    stack.height = 3*stack.windows+2+stack.separatorRows := by
  induction stack with
  | run count => simp only [height,windows,separatorRows,overlapWord_length,Nat.add_zero]
  | join shared low high lo hi =>
    have share := seamRows_le shared
    have enough := high.height_ge
    simp only [height,windows,separatorRows,lo,hi] at *
    omega

def readout (high : Bool) : (stack : MixedStack) → BitVec stack.width → Bool
  | .run count, bits => stripReadout high (count+1) bits
  | .join shared low upper, bits =>
    overlapReadouts (5*seamRows shared) (readout high low) (readout high upper) bits

theorem completeEnds (high : Bool) (stack : MixedStack) : CompleteEnds 5 (stack.readout high) := by
  induction stack with
  | run count => exact stripReadout_completeEnds high count
  | join shared low upper lo hi =>
    have share := seamRows_le shared
    exact overlappingReadouts_completeEnds low.width_ge upper.width_ge (by omega) _ _ lo hi

theorem noPeriod (high : Bool) (stack : MixedStack) : NoXorPeriod (stack.readout high) := by
  induction stack with
  | run count => exact stripReadout_noPeriod high (count+1) (by omega)
  | join shared low upper lo hi =>
    have share := seamRows_le shared
    have lowFit := low.width_ge
    have highFit := upper.width_ge
    have small : 5*seamRows shared ≤ 5 := by omega
    exact no_period_overlappingReadouts (Nat.le_trans small lowFit) (Nat.le_trans small highFit)
      _ _ lo hi ((low.completeEnds high).highPort small lowFit) ((upper.completeEnds high).lowPort small)

theorem affineWidth (high : Bool) (stack : MixedStack) (summary : Nat) :
    (∃ encode : BitVec stack.width → BitVec summary, ∃ decode : BitVec summary → Bool,
      (∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0) ∧
      (∀ input, decode (encode input) = stack.readout high input)) ↔
      5*(3*stack.windows+2+stack.separatorRows) ≤ summary := by
  rw [← stack.height_formula,← stack.width_eq]
  exact affineReadoutWidth_iff _ (stack.noPeriod high) summary

end MixedStack

private theorem stripReadout_fits (high : Bool) (n : Nat) (seed : Config) (base : Int)
    (bits : BitVec (5*((overlapWord n).length+2)))
    (fits : RowFits seed base (unpackRows ((overlapWord n).length+2) bits)) :
    stripReadout high n bits = readWindows high seed base n := by
  rw [stripReadout_transfer,← readRows_windows]
  have length := unpackRows_length ((overlapWord n).length+2) bits
  unfold packedSuccess
  match he : unpackRows ((overlapWord n).length+2) bits with
  | [] => simp [he] at length
  | [_] => simp [he] at length
  | a::b::fill =>
    rw [he] at length fits
    have len : fill.length = 3*n := by simpa only [List.length_cons,overlapWord_length,Nat.add_right_cancel_iff] using length
    have read := readRows_play high seed base (a,b) fill fits
    rw [len] at read
    rw [read]

namespace MixedStack

/-- Read from a single plane at the specified lower edge. The right child
    starts on the shared row, or immediately above the left child. -/
def planeReadout (high : Bool) (seed : Config) : MixedStack → Int → Bool
  | .run count, base => readWindows high seed base (count+1)
  | .join shared low upper, base =>
    planeReadout high seed low base &&
      planeReadout high seed upper (base+((low.height-seamRows shared : Nat) : Int))

private theorem extract_cast_width {n m : Nat} (eq : n = m) (bits : BitVec n) (start length : Nat) :
    (bits.cast eq).extractLsb' start length = bits.extractLsb' start length := by
  cases eq
  rfl

private theorem extract_cast_range {width n m : Nat} (eq : n = m) (bits : BitVec width) (start : Nat) :
    (bits.extractLsb' start n).cast eq = bits.extractLsb' start m := by
  cases eq
  rfl

theorem readout_plane (high : Bool) (seed : Config) (stack : MixedStack)
    (base : Int) (bits : BitVec stack.width)
    (fits : RowFits seed base (unpackRows stack.height (bits.cast stack.width_eq))) :
    stack.readout high bits = stack.planeReadout high seed base := by
  induction stack generalizing base with
  | run count =>
    exact stripReadout_fits high (count+1) seed base bits fits
  | join shared low upper lo hi =>
    let share := seamRows shared
    let offset := low.height-share
    have shareLE := seamRows_le shared
    have lowLE := low.height_ge
    have highLE := upper.height_ge
    have lower : low.height ≤ (join shared low upper).height := by simp only [height]; omega
    have upperFit : offset+upper.height ≤ (join shared low upper).height := by
      simp only [offset,share,height]
      omega
    let a := bits.extractLsb' 0 low.width
    let b := bits.extractLsb' (low.width-5*share) upper.width
    have fitsA := fits.slice 0 low.height (by omega)
    have fitsB := fits.slice offset upper.height upperFit
    simp only [extract_cast_width,Int.natCast_zero,Int.add_zero,Nat.mul_zero] at fitsA fitsB
    have cropA : a.cast low.width_eq = bits.extractLsb' 0 (5*low.height) :=
      extract_cast_range low.width_eq bits 0
    have cropB : b.cast upper.width_eq = bits.extractLsb' (5*offset) (5*upper.height) := by
      dsimp only [b]
      rw [extract_cast_range upper.width_eq]
      congr 1
      rw [low.width_eq,Nat.mul_sub_left_distrib]
    rw [← cropA] at fitsA
    rw [← cropB] at fitsB
    change (low.readout high a && upper.readout high b) =
      (low.planeReadout high seed base && upper.planeReadout high seed (base+(offset : Int)))
    rw [lo base a fitsA,hi _ b fitsB]

def place (stack : MixedStack) (base : Int) (bits : BitVec stack.width) : Config :=
  layRows base (unpackRows stack.height (bits.cast stack.width_eq))

theorem readout_place (high : Bool) (stack : MixedStack) (base : Int) (bits : BitVec stack.width) :
    stack.readout high bits = stack.planeReadout high (stack.place base bits) base :=
  readout_plane high _ stack base bits (layRows_fits _ _)

end MixedStack
end CVLab.StencilCompletion
