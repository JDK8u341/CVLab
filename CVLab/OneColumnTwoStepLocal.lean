import CVLab.WestProfileContext
import CVLab.MovingBandExtinction

namespace CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep

abbrev Window := BitVec 5
abbrev Label := Fin 22

def bits (packed : BitVec n) : Fin n → Bool := fun i => packed.getLsbD i.val

def pack (word : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn word)).cast (by simp)

theorem bits_pack (word : Fin n → Bool) : bits (pack word) = word := by
  funext i
  simp only [bits,pack,BitVec.getLsbD_cast,BitVec.getLsb_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

def oneRow (alive : Bool) : Row 1 := if alive then 1 else 0

theorem oneRow_bit (row : Row 1) : oneRow (row.val.testBit 0) = row := by
  apply Fin.ext
  have small : row.val = 0 ∨ row.val = 1 := by have := row.isLt; omega
  rcases small with zero|one
  · rw [oneRow,zero] <;> rfl
  · rw [oneRow,one] <;> rfl

/-- Earliest arrival after two generations with one exterior column. -/
def read (high : Bool) (west east : Window) : Bool :=
  (evaluate (probeRule high) 2 (bits west) (fun j => oneRow (bits east j))).get 0

def label (west : Window) : Label :=
  (#v[0,1,2,1,3,4,5,6,7,3,8,5,9,10,11,12,13,14,3,4,15,16,10,17,13,15,9,10,18,19,20,21] :
    Vector Label 32)[west.toNat]

def representative (tag : Label) : Window :=
  (#v[0,1,2,4,5,6,7,8,10,12,13,14,15,16,17,20,21,23,28,29,30,31] : Vector Window 22)[tag.val]

theorem label_representative (tag : Label) : label (representative tag) = tag := by
  revert tag
  decide +kernel

-- Bit b describes the verified response to eastern window b.
def response (tag : Label) : Nat :=
  (#v[0x40008000,0x2000c000,0x1080c080,0x18406080,0x2cc0d000,0xe2d0d000,0xf1808000,0x70004080,0x5060e080,0xe088e060,0xd20cd2d0,0xc002c010,0x80018000,0x40804000,0x20804000,0x68806840,0xdc00dcc0,0x81048180,0xe0808088,0xd000020c,0xc0000002,0x80000001] : Vector Nat 22)[tag.val]

private theorem quiet (high : Bool) : probeRule high false 0 = false := by cases high <;> decide

private theorem local_rules_agree (west east : Window) : read false west east = read true west east := by
  let stretch := @ColumnProfile.stretch 5
  let line := stretch (bits west) (-2)
  let exterior := fun y => oneRow (stretch (bits east) (-2) y)
  have rows (w : Window) : window 2 (stretch (bits w) (-2)) 0 = bits w := by
    funext j
    exact ColumnProfile.stretch_at (bits w) (-2) j
  have common (high : Bool) :
      read high west east = ((MovingBand.initial line exterior).run (probeRule high) 2) 0 (0 : Fin 2) := by
    have eastWindow : window 2 exterior 0 = fun j => oneRow (bits east j) := by
      funext j
      exact congrArg oneRow (congrFun (rows east) j)
    have checked := evaluate_exact (probeRule high) 2 line exterior 0 (0 : Fin 2)
    change (evaluate (probeRule high) 2 (window 2 (stretch (bits west) (-2)) 0) _).get 0 = _ at checked
    rw [rows,eastWindow] at checked
    unfold read
    rw [checked]
    have evaluated := MovingBand.run_exact (probeRule high) (quiet high) line exterior 2 0 0
    simpa only [MovingBand.read,dif_pos (by decide : 0 < 1+1),Int.natCast_zero,Int.add_zero] using evaluated.symm
  rw [common,common]
  exact MovingBand.run_agrees_outer (MovingBand.initial line exterior) 2 0 0 (by decide)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 0 in
private theorem responseBatch0 : ∀ (offset : Fin 4) (east : Window),
    read false (BitVec.ofNat 5 (4*0+offset.val)) east =
      (response (label (BitVec.ofNat 5 (4*0+offset.val)))).testBit east.toNat := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 0 in
private theorem responseBatch1 : ∀ (offset : Fin 4) (east : Window),
    read false (BitVec.ofNat 5 (4*1+offset.val)) east =
      (response (label (BitVec.ofNat 5 (4*1+offset.val)))).testBit east.toNat := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 0 in
private theorem responseBatch2 : ∀ (offset : Fin 4) (east : Window),
    read false (BitVec.ofNat 5 (4*2+offset.val)) east =
      (response (label (BitVec.ofNat 5 (4*2+offset.val)))).testBit east.toNat := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 0 in
private theorem responseBatch3 : ∀ (offset : Fin 4) (east : Window),
    read false (BitVec.ofNat 5 (4*3+offset.val)) east =
      (response (label (BitVec.ofNat 5 (4*3+offset.val)))).testBit east.toNat := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 0 in
private theorem responseBatch4 : ∀ (offset : Fin 4) (east : Window),
    read false (BitVec.ofNat 5 (4*4+offset.val)) east =
      (response (label (BitVec.ofNat 5 (4*4+offset.val)))).testBit east.toNat := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 0 in
private theorem responseBatch5 : ∀ (offset : Fin 4) (east : Window),
    read false (BitVec.ofNat 5 (4*5+offset.val)) east =
      (response (label (BitVec.ofNat 5 (4*5+offset.val)))).testBit east.toNat := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 0 in
private theorem responseBatch6 : ∀ (offset : Fin 4) (east : Window),
    read false (BitVec.ofNat 5 (4*6+offset.val)) east =
      (response (label (BitVec.ofNat 5 (4*6+offset.val)))).testBit east.toNat := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 0 in
private theorem responseBatch7 : ∀ (offset : Fin 4) (east : Window),
    read false (BitVec.ofNat 5 (4*7+offset.val)) east =
      (response (label (BitVec.ofNat 5 (4*7+offset.val)))).testBit east.toNat := by
  decide +kernel

private theorem response_checked (west east : Window) :
    read false west east = (response (label west)).testBit east.toNat := by
  let group := west.toNat/4
  let offset : Fin 4 := ⟨west.toNat%4,by omega⟩
  have address : west = BitVec.ofNat 5 (4*group+offset.val) := by
    apply BitVec.eq_of_toNat_eq
    have bound := west.isLt
    have restored : 4*group+offset.val = west.toNat := by dsimp [group,offset]; omega
    rw [restored,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  rw [address]
  have which : group = 0 ∨ group = 1 ∨ group = 2 ∨ group = 3 ∨ group = 4 ∨ group = 5 ∨ group = 6 ∨ group = 7 := by
    have bound := west.isLt
    dsimp [group]
    omega
  rcases which with g|g|g|g|g|g|g|g <;> rw [g]
  · exact responseBatch0 offset east
  · exact responseBatch1 offset east
  · exact responseBatch2 offset east
  · exact responseBatch3 offset east
  · exact responseBatch4 offset east
  · exact responseBatch5 offset east
  · exact responseBatch6 offset east
  · exact responseBatch7 offset east

theorem read_response (high : Bool) (west east : Window) :
    read high west east = (response (label west)).testBit east.toNat := by
  cases high
  · exact response_checked _ _
  · exact (local_rules_agree _ _).symm.trans (response_checked _ _)

def probes : Vector Window 7 := #v[6,7,9,14,15,23,30]

theorem probes_separate (a b : Label)
    (agree : ∀ j : Fin 7, (response a).testBit probes[j.val].toNat = (response b).testBit probes[j.val].toNat) :
    a = b := by
  revert a b
  decide +kernel

theorem local_code_iff (high : Bool) (a b : Window) :
    (∀ east, read high a east = read high b east) ↔ label a = label b := by
  constructor
  · intro same
    apply probes_separate
    intro j
    simpa only [read_response] using same probes[j.val]
  · intro same east
    simp only [read_response,same]

end CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep
