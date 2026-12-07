import CVLab.IntervalMarkCounts

namespace CVLab.ParallelWordCount

open IntervalMarkCounts (count count_congr count_split count_le_width)

private def laneCounts (mark : Nat → Bool) (width start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count mark start width + 2^width * laneCounts mark width (start+width) n

private def laneMask (width : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (2^width-1) + 2^(width+width) * laneMask width n

private theorem append_bound {low high base cap : Nat} (a : low < base) (b : high < cap) :
    low+base*high < base*cap := by
  have one : low+base*high < base*(high+1) := by rw [Nat.mul_succ]; omega
  exact Nat.lt_of_lt_of_le one (Nat.mul_le_mul_left _ b)

private theorem lanes_bound (mark : Nat → Bool) (width start n : Nat) :
    laneCounts mark width start n < 2^(width*n) := by
  induction n generalizing start with
  | zero => simp [laneCounts]
  | succ n ih =>
    rw [laneCounts,Nat.mul_succ,Nat.add_comm (width*n),Nat.pow_add]
    exact append_bound (Nat.lt_of_le_of_lt (count_le_width _ _ _) Nat.lt_two_pow_self) (ih _)

private theorem mask_bound (width n : Nat) : laneMask width n < 2^((width+width)*n) := by
  induction n with
  | zero => simp [laneMask]
  | succ n ih =>
    rw [laneMask,Nat.mul_succ,Nat.add_comm ((width+width)*n),Nat.pow_add 2 (width+width) ((width+width)*n)]
    apply append_bound _ ih
    exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

private theorem and_append (width a b x y : Nat) (aFits : a < 2^width) (bFits : b < 2^width) :
    (a+2^width*x) &&& (b+2^width*y) = (a &&& b)+2^width*(x &&& y) := by
  have low := Nat.and_mod_two_pow (a := a+2^width*x) (b := b+2^width*y) (n := width)
  have high := Nat.and_div_two_pow (a := a+2^width*x) (b := b+2^width*y) (n := width)
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt aFits,Nat.mod_eq_of_lt bFits] at low
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt aFits,Nat.div_eq_of_lt bFits,Nat.zero_add,Nat.zero_add] at high
  exact (Nat.mod_add_div _ _).symm.trans (by rw [low,high])

private def merge (width mask word : Nat) : Nat :=
  (word &&& mask) + ((word >>> width) &&& mask)

private theorem merge_pair (width n a b tail : Nat) (aFits : a < 2^width) (bFits : b < 2^width) :
    merge width (laneMask width (n+1)) (a+2^width*(b+2^width*tail)) =
      (a+b) + 2^(width+width)*merge width (laneMask width n) tail := by
  let base := 2^width
  let pair := 2^(width+width)
  let lowerMask := base-1
  let upperMask := laneMask width n
  have basePos : 0 < base := Nat.two_pow_pos _
  have pairEq : pair = base*base := Nat.pow_add ..
  have maskFits : lowerMask < pair := by
    exact Nat.lt_of_lt_of_le (Nat.sub_lt basePos (by decide))
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have append (lo hi rest : Nat) : lo+base*(hi+base*rest) = (lo+base*hi)+pair*rest := by
    rw [pairEq,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have choose (lo hi : Nat) (loFits : lo < base) (hiFits : hi < base) (rest : Nat) :
      (lo+base*(hi+base*rest)) &&& (lowerMask+pair*upperMask) = lo+pair*(rest &&& upperMask) := by
    have whole : lo+base*hi < pair := by rw [pairEq]; exact append_bound loFits hiFits
    rw [append,and_append (width+width) _ _ _ _ whole maskFits]
    have reduces : (lo+base*hi) &&& lowerMask = lo := by
      change (lo+2^width*hi) &&& (2^width-1) = lo
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt loFits]
    rw [reduces]
  have shifted : (a+base*(b+base*tail)) >>> width = b+base*tail := by
    rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ basePos,Nat.div_eq_of_lt aFits,Nat.zero_add]
  have reduceHigh : (b+base*tail) &&& (lowerMask+pair*upperMask) =
      b+pair*((tail >>> width) &&& upperMask) := by
    have expand : b+base*tail = b+base*(tail%base+base*(tail/base)) :=
      congrArg (fun t => b+base*t) (Nat.mod_add_div tail base).symm
    rw [expand,choose b _ bFits (Nat.mod_lt _ basePos),Nat.shiftRight_eq_div_pow]
  change ((a+base*(b+base*tail)) &&& (lowerMask+pair*upperMask)) +
    (((a+base*(b+base*tail)) >>> width) &&& (lowerMask+pair*upperMask)) = _
  rw [choose a b aFits bFits,shifted,reduceHigh,merge,Nat.mul_add]
  dsimp only [pair,upperMask]
  ac_rfl

private theorem merge_counts (mark : Nat → Bool) (width start n : Nat) :
    merge width (laneMask width n) (laneCounts mark width start (2*n)) =
      laneCounts mark (width+width) start n := by
  induction n generalizing start with
  | zero => simp [merge,laneMask,laneCounts]
  | succ n ih =>
    have bounded (i : Nat) : count mark i width < 2^width :=
      Nat.lt_of_le_of_lt (count_le_width _ _ _) Nat.lt_two_pow_self
    rw [show 2*(n+1) = 2*n+1+1 by omega,laneCounts,laneCounts,
      merge_pair _ _ _ _ _ (bounded _) (bounded _),ih,laneCounts,count_split]
    simp only [Nat.add_assoc]

private theorem oneLane (word start : Nat) : count word.testBit start 1 = (word.testBit start).toNat := by
  simp [count]

private theorem initial_lanes (word start n : Nat) :
    laneCounts word.testBit 1 start n = (word >>> start)%2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  induction n generalizing start i with
  | zero => simp [laneCounts,Nat.mod_one]
  | succ n ih =>
    rw [laneCounts,oneLane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.add_comm]
    have bitFits : (word.testBit start).toNat < 2^1 := by cases word.testBit start <;> decide
    rw [Nat.testBit_two_pow_mul_add _ bitFits]
    cases i with
    | zero => cases bit : word.testBit start <;> simp [bit]
    | succ i =>
      rw [if_neg (by omega),show i+1-1 = i by omega,ih, Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
      simp only [Nat.succ_lt_succ_iff,Nat.add_assoc,Nat.add_comm 1 i]

@[inline] private def merge32 (word mask shift : UInt32) : UInt32 :=
  (word &&& mask) + ((word >>> shift) &&& mask)

private theorem merge32_counts (mark : Nat → Bool) (width n : Nat) (shift : width < 32)
    (fits : (width+width)*n ≤ 32) :
    merge32 (UInt32.ofNat (laneCounts mark width 0 (2*n))) (UInt32.ofNat (laneMask width n)) (UInt32.ofNat width) =
      UInt32.ofNat (laneCounts mark (width+width) 0 n) := by
  apply UInt32.toNat_inj.mp
  have wTotal : width*(2*n) = (width+width)*n := by rw [← Nat.mul_assoc,Nat.mul_two,Nat.add_mul]
  have to32 {val bits : Nat} (bound : val < 2^bits) (size : bits ≤ 32) : val < 2^32 :=
    Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) size)
  have input := to32 (lanes_bound mark width 0 (2*n)) (by rwa [wTotal])
  have mask := to32 (mask_bound width n) fits
  have count := merge_counts mark width 0 n
  have shift' : width < 2^32 := by omega
  simp only [merge32,UInt32.toNat_add,UInt32.toNat_and,UInt32.toNat_shiftRight,UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt input,Nat.mod_eq_of_lt mask,Nat.mod_eq_of_lt shift',Nat.mod_eq_of_lt shift]
  exact congrArg (· % 2^32) count

@[inline] private def sumBytes (word : UInt32) : Nat := ((word*0x01010101) >>> 24).toNat

private theorem sumBytes_nat (word : UInt32) :
    sumBytes word = ((word.toNat*16843009)%4294967296)/16777216 := by
  rw [sumBytes,UInt32.toNat_shiftRight,UInt32.toNat_mul,Nat.shiftRight_eq_div_pow]
  rfl

private theorem byteProduct (a b c d : Nat) (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) (hd : d ≤ 8) :
    (((a+256*(b+256*(c+256*d)))*16843009)%4294967296)/16777216 = a+b+c+d := by
  have product : (a+256*(b+256*(c+256*d)))*16843009 =
      (a+256*(a+b)+65536*(a+b+c)+16777216*(a+b+c+d)) +
        4294967296*(b+c+d+256*(c+d)+65536*d) := by omega
  rw [product,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),
    Nat.add_mul_div_left _ _ (by decide : 0 < 16777216),Nat.div_eq_of_lt (by omega),Nat.zero_add]

private theorem sumBytes_exact (a b c d : Nat) (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) (hd : d ≤ 8) :
    sumBytes (UInt32.ofNat (a+256*(b+256*(c+256*d)))) = a+b+c+d := by
  have wide : a+256*(b+256*(c+256*d)) < 2^32 := by omega
  rw [sumBytes_nat,UInt32.toNat_ofNat_of_lt' wide]
  exact byteProduct a b c d ha hb hc hd

private theorem sumByteLanes (mark : Nat → Bool) :
    sumBytes (UInt32.ofNat (laneCounts mark 8 0 4)) = count mark 0 32 := by
  have reduce := sumBytes_exact (count mark 0 8) (count mark 8 8) (count mark 16 8) (count mark 24 8)
    (count_le_width ..) (count_le_width ..) (count_le_width ..) (count_le_width ..)
  have lanes : laneCounts mark 8 0 4 = count mark 0 8 +
      256*(count mark 8 8 + 256*(count mark 16 8 + 256*count mark 24 8)) := by
    simp only [laneCounts,Nat.mul_zero,Nat.add_zero]
  have totals : count mark 0 32 = count mark 0 8 + count mark 8 8 + count mark 16 8 + count mark 24 8 := by
    calc
      count mark 0 32 = count mark 0 24 + count mark 24 8 := count_split _ _ 24 8
      _ = (count mark 0 16 + count mark 16 8) + count mark 24 8 := by rw [count_split _ _ 16 8]
      _ = _ := by rw [count_split _ _ 8 8]
  rw [lanes,totals]
  exact reduce

/-- Three parallel adjacent-field reductions form counts for each byte.
A multiplication places their total in the top byte of the word. -/
def popcount32 (word : UInt32) : Nat :=
  let pairs := merge32 word 0x55555555 1
  let nibbles := merge32 pairs 0x33333333 2
  let bytes := merge32 nibbles 0x0f0f0f0f 4
  sumBytes bytes

theorem popcount32_exact (word : UInt32) : popcount32 word = count word.toNat.testBit 0 32 := by
  let mark := word.toNat.testBit
  have start : UInt32.ofNat (laneCounts mark 1 0 (2*16)) = word := by
    apply UInt32.toNat_inj.mp
    rw [initial_lanes,UInt32.toNat_ofNat',Nat.shiftRight_zero, Nat.mod_eq_of_lt word.toNat_lt,
      Nat.mod_eq_of_lt word.toNat_lt]
  have first : merge32 word 0x55555555 1 = UInt32.ofNat (laneCounts mark 2 0 16) := by
    simpa only [start] using merge32_counts mark 1 16 (by decide) (by decide)
  have second : merge32 (UInt32.ofNat (laneCounts mark 2 0 16)) 0x33333333 2 =
      UInt32.ofNat (laneCounts mark 4 0 8) := merge32_counts mark 2 8 (by decide) (by decide)
  have third : merge32 (UInt32.ofNat (laneCounts mark 4 0 8)) 0x0f0f0f0f 4 =
      UInt32.ofNat (laneCounts mark 8 0 4) := merge32_counts mark 4 4 (by decide) (by decide)
  rw [popcount32,first,second,third,sumByteLanes]

theorem popcount32_cast_exact (word : Nat) : popcount32 (UInt32.ofNat word) = count word.testBit 0 32 := by
  rw [popcount32_exact,UInt32.toNat_ofNat']
  apply count_congr
  intro i _ fits
  simp only [Nat.zero_add] at fits
  simp only [Nat.testBit_mod_two_pow,fits,decide_true,Bool.true_and]

theorem count_truncated (word width limit : Nat) (fits : width ≤ limit) :
    count (word%2^width).testBit 0 limit = count word.testBit 0 width := by
  rw [show limit = width+(limit-width) by omega,count_split]
  have left : count (word%2^width).testBit 0 width = count word.testBit 0 width := by
    apply count_congr
    intro i _ inside
    simp only [Nat.zero_add] at inside
    simp only [Nat.testBit_mod_two_pow,inside,decide_true,Bool.true_and]
  have right : count (word%2^width).testBit width (limit-width) = 0 := by
    induction (limit-width) with
    | zero => rfl
    | succ n ih => simp [count,ih,Nat.testBit_mod_two_pow,show ¬ width+n < width by omega]
  rw [left,Nat.zero_add,right,Nat.add_zero]

@[inline] private def lowMask (width : Fin 32) : UInt32 := ((1 : UInt32) <<< UInt32.ofNat width.val)-1

private theorem lowMask_exact (width : Fin 32) : (lowMask width).toNat = 2^width.val-1 := by
  have low : ((1 : UInt32) <<< UInt32.ofNat width.val).toNat = 2^width.val := by
    have wide : width.val < 2^32 := Nat.lt_trans width.isLt (by decide)
    rw [UInt32.toNat_shiftLeft,UInt32.toNat_ofNat',Nat.mod_eq_of_lt wide,Nat.mod_eq_of_lt width.isLt]
    change 1 <<< width.val % 2^32 = _
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) width.isLt)]
  have one : (1 : UInt32) ≤ (1 : UInt32) <<< UInt32.ofNat width.val := by
    rw [UInt32.le_iff_toNat_le,low]
    exact Nat.two_pow_pos _
  rw [lowMask,UInt32.toNat_sub_of_le _ _ one,low]
  rfl

/-- Count the requested low bits without allocating an extended mask.
At a word boundary the cumulative rank needs no bit count. -/
@[inline] def countLow (word : UInt32) (width : Fin 32) : Nat :=
  if width.val = 0 then 0 else popcount32 (word &&& lowMask width)

theorem countLow_exact (word : UInt32) (width : Fin 32) :
    countLow word width = count word.toNat.testBit 0 width.val := by
  by_cases head : width.val = 0
  · simp [countLow,head,count]
  rw [countLow,if_neg head,popcount32_exact,UInt32.toNat_and,lowMask_exact,Nat.and_two_pow_sub_one_eq_mod]
  exact count_truncated word.toNat width.val 32 (Nat.le_of_lt width.isLt)

end CVLab.ParallelWordCount
