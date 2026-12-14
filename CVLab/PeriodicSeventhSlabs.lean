import CVLab.PeriodicPackedInterval

namespace CVLab.PeriodicColumns.SeventhSlabs

open PlanarRaster (packedLifeLike packedLifeLike_bit)

/-- Pack independent bit patterns into fixed-stride positions. Only the
    requested tile needs to be wholly inside the destination word. -/
def pack {stride : Nat} (size : Nat) (f : Nat → BitVec stride) : Nat → BitVec size
  | 0 => 0
  | n+1 => pack size f n ||| (BitVec.ofNat size (f n).toNat <<< (stride*n))

theorem pack_read {stride : Nat} (size : Nat) (f : Nat → BitVec stride) (n w i : Nat)
    (small : stride*w+stride ≤ size) (within : i < stride) :
    (pack size f n).getLsbD (stride*w+i) = if w < n then (f w).getLsbD i else false := by
  have fit : stride*w+i < size := by omega
  induction n with
  | zero => exact BitVec.getLsbD_zero
  | succ n ih =>
    simp only [pack,BitVec.getLsbD_or,ih,BitVec.getLsbD_shiftLeft,decide_eq_true fit,
      Bool.true_and,BitVec.getLsbD_ofNat,BitVec.testBit_toNat]
    rcases Nat.lt_trichotomy w n with lt|eq|gt
    · have enough := Nat.mul_le_mul_left stride lt
      rw [Nat.mul_succ] at enough
      simp [lt,show w < n+1 by omega,show stride*w+i < stride*n by omega]
    · subst n
      simp [show ¬ stride*w+i < stride*w by omega,show stride*w+i-stride*w = i by omega,
        show i < size by omega]
    · have enough := Nat.mul_le_mul_left stride gt
      rw [Nat.mul_succ] at enough
      have far : (f n).getLsbD (stride*w+i-stride*n) = false :=
        BitVec.getLsbD_ge _ _ (by omega)
      simp only [far,if_neg (by omega : ¬w<n),if_neg (by omega : ¬w<n+1),
        Bool.and_false,Bool.or_false]

variable {size : Nat}

structure Band (size : Nat) where
  low : PackedSixth size
  top : BitVec size

def Band.read (s : Band size) (i : Nat) : SeventhColumn :=
  ⟨s.low.read i,s.top.getLsbD i⟩

private def mix (high : Bool) (l m r : Band size) : Band size :=
  ⟨PackedSixth.next high l.low m.low r.low,
   packedLifeLike high m.low.sixth
      [l.low.fifth,m.low.fifth,r.low.fifth,l.low.sixth,r.low.sixth,l.top,m.top,r.top]⟩

private theorem sum_bits (bs : List Bool) : bs.countP id = (bs.map bit).sum := by
  induction bs with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [List.countP_cons,bit,ih,Nat.add_comm]

private theorem mix_read (high : Bool) (l m r : Band size) (i : Nat) (bound : i < size) :
    (mix high l m r).read i =
      SeventhColumn.next (planarRule high) (l.read i) (m.read i) (r.read i) := by
  simp only [mix,Band.read,SeventhColumn.next,PackedSixth.next_read high i bound]
  have read (center : BitVec size) (neighbors : List (BitVec size)) (short : neighbors.length ≤ 8) :=
    packedLifeLike_bit high center neighbors short i bound
  simp (disch := (simp only [List.length_cons,List.length_nil]; decide)) only
    [read,PackedSixth.read,planarRule,List.map_cons,List.map_nil,sum_bits,List.sum_cons,
     List.sum_nil,Nat.add_zero,Nat.add_assoc]

def tick (high : Bool) (s : Band size) : Band size :=
  mix high ⟨PackedFifthStrip.shift (· <<< 1) s.low,s.top <<< 1⟩ s ⟨PackedFifthStrip.shift (· >>> 1) s.low,s.top >>> 1⟩

private theorem tick_read (high : Bool) (s : Band size) (i : Nat) (pos : 0 < i) (within : i < size) :
    (tick high s).read i =
      SeventhColumn.next (planarRule high) (s.read (i-1)) (s.read i) (s.read (i+1)) := by
  rw [tick,mix_read _ _ _ _ _ within]
  simp [Band.read,PackedSixth.read,PackedFifthStrip.shift,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    within,show i-1 < size by omega,show ¬ i < 1 by omega,Nat.add_comm]

def strip (stride start width : Nat) : BitVec stride :=
  BitVec.ofNat stride (2^width-1) <<< start

def seed (size stride count : Nat) (start width : Nat → Nat) : Band size :=
  ⟨⟨pack size (fun w => strip stride (start w) (width w)) count,0,0,0,0,0⟩,0⟩

/-- Each slab contains one interval. The readout is exact while its entire
    backwards cone is inside that slab; other tiles may evolve arbitrarily. -/
theorem packed_exact (high : Bool) (size stride count : Nat) (start width : Nat → Nat)
    (a : Int) (w t i : Nat) (small : w < count) (room : stride*w+stride ≤ size)
    (left : t ≤ i) (right : i+t < stride) :
    (iterate (tick high) t (seed size stride count start width)).read (stride*w+i) =
      (seventhReplay (planarRule high) (liveInterval a (a+width w-1)) t).column (a-start w+i) := by
  induction t generalizing i with
  | zero =>
    have within : i < stride := by omega
    have cell : (pack size (fun j => strip stride (start j) (width j)) count).getLsbD (stride*w+i) =
        liveInterval a (a+width w-1) (a-start w+i) := by
      rw [pack_read _ _ _ _ _ room within,if_pos small]
      apply Bool.eq_iff_iff.mpr
      simp only [strip,liveInterval,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one,decide_eq_true within,Bool.true_and,Bool.and_eq_true,
        Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
      omega
    have z : (0 : BitVec size).getLsbD (stride*w+i) = false := BitVec.getLsbD_zero
    simp only [iterate,seed,Band.read,PackedSixth.read,SeventhRows.column,SixthRows.column,
      z,cell,seventhReplay,seventhSeed,sixthSeed,FifthRows.column,fifthSeed,movingSeed]
  | succ t ih =>
    rw [iterate,tick_read _ _ _ (by omega) (by omega),
      show stride*w+i-1 = stride*w+(i-1) by omega,show stride*w+i+1 = stride*w+(i+1) by omega,
      ih (i-1) (by omega) (by omega),ih i (by omega) (by omega),ih (i+1) (by omega) (by omega)]
    rw [show a-start w+((i-1 : Nat) : Int) = a-start w+i-1 by omega,
      show a-start w+((i+1 : Nat) : Int) = a-start w+i+1 by omega]
    rfl

end CVLab.PeriodicColumns.SeventhSlabs
