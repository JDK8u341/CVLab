import CVLab.FrontFifth
import CVLab.FiniteBoard
import CVLab.PeriodicPackedSixth

namespace CVLab.FrontLocalMachine

open PeriodicColumns
open UniformRows.PackedParity (inputWord inputWord_bit)

abbrev History (t : Nat) := BitVec (2*t)
abbrev Lanes (t : Nat) := BitVec (2^(2*t))

def capture (t : Nat) (row : Int → Bool) (cut : Int) : History t :=
  BitVec.ofNat _ (packBits (fun slot => row (cut-2*(t : Int)+slot)) 0 (2*t))

theorem capture_bit (t : Nat) (row : Int → Bool) (cut : Int) (i : Nat) (inside : i < 2*t) :
    (capture t row cut).getLsbD i = row (cut-2*(t : Int)+i) := by
  simp only [capture,BitVec.getLsbD_ofNat,testBit_packBits,inside,decide_true,Bool.true_and,
    Nat.zero_add,Nat.zero_le,true_and,if_true]

/-- Shift out the oldest cell and place the next input at the newest position. -/
def advance (s : History t) (input : Bool) : History t :=
  (s >>> 1) ||| ((BitVec.ofBool input).setWidth (2*t) <<< (2*t-1))

theorem advance_bit (s : History t) (input : Bool) (i : Nat) (inside : i < 2*t) :
    (advance s input).getLsbD i = if i+1 < 2*t then s.getLsbD (i+1) else input := by
  simp only [advance, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    inside,decide_true,Bool.true_and,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBool]
  by_cases room : i+1 < 2*t
  · simp [room,show i < 2*t-1 by omega,Nat.add_comm]
  · have last : i = 2*t-1 := by omega
    rw [BitVec.getLsbD_ge _ _ (by omega : 2*t ≤ 1+i)]
    simp [room,last,show 0 < t by omega,show 2*t-1+1 = 2*t by omega]

theorem capture_advance (t : Nat) (row : Int → Bool) (cut : Int) :
    advance (capture t row cut) (row cut) = capture t row (cut+1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [advance_bit _ _ _ inside,capture_bit _ _ _ _ inside]
  split
  · rename_i older
    rw [capture_bit _ _ _ _ older]
    push_cast
    congr 1
    omega
  · congr 1
    omega

def past (s : History t) (z : Int) : Bool :=
  if -2*(t : Int) ≤ z ∧ z < 0 then s.getLsbD (z+2*(t : Int)).toNat else false

theorem capture_past (s : History t) : capture t (past s) 0 = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [capture_bit]
  · have older : -2*(t : Int) ≤ (0 : Int)-2*(t : Int)+i ∧ (0 : Int)-2*(t : Int)+i < 0 := by omega
    rw [past,if_pos older,show ((0 : Int)-2*(t : Int)+i+2*t).toNat = i by omega]
  · exact inside

def sample (s : History t) (input : Bool) (z : Int) : Bool :=
  if z = 0 then input else past s z

theorem sample_agree (row : Int → Bool) (t : Nat) (cut z : Int) (lo : -2*(t : Int) ≤ z) (hi : z ≤ 0) :
    sample (capture t row cut) (row cut) z = row (cut+z) := by
  by_cases latest : z = 0
  · simp [latest,sample]
  · simp only [sample,if_neg latest,past,if_pos (And.intro lo (by omega : z < 0))]
    rw [capture_bit _ _ _ _ (by omega)]
    congr 1
    omega

/-- Project to four or five lines in the same five-bit response type. -/
def project (five : Bool) (answer : FrontFifth.Response) : FrontFifth.Response :=
  (answer.1,five && answer.2)

def physicalRead (high five : Bool) (t : Nat) (column : Int) (row : Int → Bool) : FrontFifth.Response :=
  project five (FrontFifth.Obs high t column row)

def correct (high five : Bool) (t : Nat) (encode : (Int → Bool) → Code)
    (decode : Code → (Int → Bool) → Nat → FrontFifth.Response) : Prop :=
  ∀ left right offset, decode (encode left) right offset =
    physicalRead high five t ((offset : Int)-t) (FrontPair.join left right)

def rawRead (high five : Bool) (t : Nat) (s : History t) (input : Bool) : FrontFifth.Response :=
  project five (FrontFifth.readColumn (fifthCone (planarRule high) (sample s input) t (-(t : Int))))

theorem rawRead_exact (high five : Bool) (row : Int → Bool) (t : Nat) (cut : Int) :
    rawRead high five t (capture t row cut) (row cut) = physicalRead high five t (cut-t) row := by
  unfold rawRead physicalRead
  rw [FrontFifth.readColumn_exact,← FrontFifth.translate]
  exact congrArg (project five) (FrontFifth.agrees high t (-(t : Int)) _ _ fun z lo hi =>
    sample_agree row t cut z (by omega) (by omega))

def plane (response : FrontFifth.Response) (i : Nat) : Bool :=
  match i with
  | 0 => response.1.1.1.1
  | 1 => response.1.1.1.2
  | 2 => response.1.1.2
  | 3 => response.1.2
  | _ => response.2

theorem plane_ext {a b : FrontFifth.Response} (same : ∀ i : Fin 5, plane a i.val = plane b i.val) : a = b :=
  Prod.ext (Prod.ext (Prod.ext (Prod.ext (same 0) (same 1)) (same 2)) (same 3)) (same 4)

def uniform (value : Bool) : BitVec width := if value then ~~~0 else 0

theorem uniform_bit (value : Bool) (i : Nat) (inside : i < width) :
    (uniform (width := width) value).getLsbD i = value := by
  cases value <;> simp [uniform,inside]

def source (t i : Nat) : Lanes t := BitVec.ofNat _ (inputWord (2*t) i)

theorem source_bit (t i : Nat) (within : i < 2*t) (s : History t) :
    (source t i).getLsbD s.toNat = s.getLsbD i := by
  simp only [source,BitVec.getLsbD_ofNat,s.isLt,decide_true,Bool.true_and,
    inputWord_bit _ _ _ within s.isLt,BitVec.testBit_toNat]

def target (t : Nat) (input : Bool) (i : Nat) : Lanes t :=
  if i+1 < 2*t then source t (i+1) else uniform input

theorem target_bit (t i : Nat) (within : i < 2*t) (s : History t) (input : Bool) :
    (target t input i).getLsbD s.toNat = (advance s input).getLsbD i := by
  rw [advance_bit _ _ _ within]
  unfold target
  split
  · exact source_bit _ _ ‹_› _
  · exact uniform_bit input _ s.isLt

private def coneInputs (t : Nat) (input : Bool) : Vector (PackedSixth (2^(2*t))) (2*t+1) :=
  Vector.ofFn fun i => ⟨if i.val = 2*t then uniform input else source t i.val,0,0,0,0,0⟩

private theorem coneInputs_read (t : Nat) (input : Bool) (s : History t) :
    (coneInputs t input).map (fun c => (c.read s.toNat).outer) =
      Vector.ofFn (fun i : Fin (2*t+1) => FifthColumn.seed (sample s input (-(t : Int)-t+i.val))) := by
  apply Vector.ext
  intro i fits
  simp only [coneInputs,Vector.getElem_map,Vector.getElem_ofFn,PackedSixth.read,FifthColumn.seed,BitVec.getLsbD_zero]
  have atZero : -(t : Int)-t+i = 0 ↔ i = 2*t := by omega
  simp only [sample,atZero]
  split
  · simp [uniform_bit input s.toNat s.isLt]
  · have lower : i < 2*t := by omega
    have range : -2*(t : Int) ≤ -(t : Int)-t+i ∧ -(t : Int)-t+i < 0 := by omega
    have coord : (-(t : Int)-t+i+2*t).toNat = i := by omega
    simp [source_bit t i lower s,past,if_pos range,coord]

def packedCone (high : Bool) (t : Nat) (input : Bool) : PackedSixth (2^(2*t)) :=
  runColumnCone (PackedSixth.next high) t (coneInputs t input)

theorem packedCone_read (high : Bool) (t : Nat) (input : Bool) (s : History t) :
    ((packedCone high t input).read s.toNat).outer =
      fifthCone (planarRule high) (sample s input) t (-(t : Int)) := by
  unfold packedCone fifthCone runFifthCone
  rw [runColumnCone_map _ (FifthColumn.next (planarRule high)) (fun c => (c.read s.toNat).outer)
    (fun l m r => congrArg SixthColumn.outer (PackedSixth.next_read high _ s.isLt l m r)),coneInputs_read]

def packedPlane (five : Bool) (packed : PackedSixth width) (i : Nat) : BitVec width :=
  match i with
  | 0 => packed.front
  | 1 => packed.second
  | 2 => packed.third
  | 3 => packed.fourth
  | _ => if five then packed.fifth else 0

theorem packedPlane_read (high five : Bool) (t : Nat) (input : Bool) (s : History t) (i : Nat) :
    (packedPlane five (packedCone high t input) i).getLsbD s.toNat = plane (rawRead high five t s input) i := by
  rw [rawRead,← packedCone_read]
  unfold packedPlane plane
  split <;> simp [project,FrontFifth.readColumn,PackedSixth.read] <;> cases five <;> simp

end CVLab.FrontLocalMachine
