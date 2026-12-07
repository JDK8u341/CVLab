import CVLab.ParallelWordCount

namespace CVLab.PackedPrefixRanks

open IntervalMarkCounts (count count_congr count_split)

private def pack (mark : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pack mark start n ||| (if mark (start+n) then 2^n else 0)

private theorem pack_bit (mark : Nat → Bool) (start n i : Nat) :
    (pack mark start n).testBit i = (decide (i < n) && mark (start+i)) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_or,ih]
    rcases Nat.lt_trichotomy i n with earlier | rfl | later
    · cases h : mark (start+n) <;>
        simp [h,earlier,show n ≠ i by omega,show i < n+1 by omega,Nat.testBit_two_pow]
    · cases h : mark (start+i) <;> simp [h]
    · cases h : mark (start+n) <;>
        simp [h,show ¬ i < n by omega,show n ≠ i by omega,show ¬ i < n+1 by omega,Nat.testBit_two_pow]

private theorem pack_width (mark : Nat → Bool) (start n : Nat) : pack mark start n < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [pack]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_trans ih (Nat.pow_lt_pow_succ (by decide))
    · split
      · exact Nat.pow_lt_pow_succ (by decide)
      · exact Nat.two_pow_pos _

/-- The sixteen four-bit population counts in four-bit lanes. -/
@[inline] private def nibbleCount (word : Nat) : Nat :=
  (((0x4332322132212110 : UInt64) >>> UInt64.ofNat (4*(word &&& 15))) &&& 15).toNat

private theorem nibbleCount_nat (word : Nat) :
    nibbleCount word = ((0x4332322132212110 >>> (4*(word &&& 15))) &&& 15) := by
  have four : word &&& 15 ≤ 15 := Nat.and_le_right
  have shift : 4*(word &&& 15) < 64 := by omega
  have wide : 4*(word &&& 15) < 2^64 := by omega
  rw [nibbleCount,UInt64.toNat_and,UInt64.toNat_shiftRight,UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt wide,Nat.mod_eq_of_lt shift]
  rfl

private theorem nibbleCount_small : ∀ x : Fin 16, nibbleCount x.val = count x.val.testBit 0 4 := by
  decide +kernel

private theorem nibbleCount_exact (word : Nat) : nibbleCount word = count word.testBit 0 4 := by
  let small := word%2^4
  have fits : small < 16 := Nat.mod_lt _ (by decide)
  have value := nibbleCount_small ⟨small,fits⟩
  have same : nibbleCount word = nibbleCount small := by
    simp only [nibbleCount_nat,show (15 : Nat) = 2^4-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    rw [show small%2^4 = small by exact Nat.mod_eq_of_lt fits]
  rw [same,value]
  apply count_congr
  intro i _ bound
  simp only [small,Nat.testBit_mod_two_pow,Nat.zero_add,bound,decide_true,Bool.true_and]

private def countNibbles : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, word => nibbleCount word + countNibbles n (word >>> 4)

private theorem countNibbles_exact (n word : Nat) : countNibbles n word = count word.testBit 0 (4*n) := by
  induction n generalizing word with
  | zero => rfl
  | succ n ih =>
    rw [countNibbles,nibbleCount_exact,ih,show 4*(n+1) = 4+4*n by omega,count_split]
    apply congrArg (count word.testBit 0 4 + ·)
    have general (width : Nat) : count (word >>> 4).testBit 0 width = count word.testBit 4 width := by
      induction width with
      | zero => rfl
      | succ k prior => simp only [count,prior,Nat.zero_add,Nat.testBit_shiftRight]
    exact general _

/-- The rank over at most 32 low bits, using at most eight four-bit
lookups. A block-aligned query needs no lookups. -/
def lowCount (word width : Nat) : Nat := countNibbles ((width+3)/4) (word &&& (2^width-1))

theorem lowCount_exact (word width : Nat) :
    lowCount word width = count word.testBit 0 width := by
  rw [lowCount,countNibbles_exact,Nat.and_two_pow_sub_one_eq_mod]
  exact ParallelWordCount.count_truncated word width _ (by omega)

theorem lowCount_lookup_bound (width : Nat) (bounded : width ≤ 32) : (width+3)/4 ≤ 8 := by omega

private theorem packed_bits_count (mark : Nat → Bool) (start width : Nat) (bound : width ≤ 32) :
    count (pack mark start 32).testBit 0 width = count mark start width := by
  induction width with
  | zero => rfl
  | succ n ih =>
    simp only [count,Nat.zero_add,ih (by omega),pack_bit,show n < 32 by omega,
      decide_true,Bool.true_and]

/-- Each entry stores its packed word in the low 32 bits, and its
cumulative count in the remaining bits. -/
abbrev Table := Array Nat

private def before (entry : Nat) : Nat := entry >>> 32

private def word (entry : Nat) : Nat := entry &&& (2^32-1)

private def entry (count bits : Nat) : Nat := bits+2^32*count

private theorem before_entry (count bits : Nat) (fits : bits < 2^32) : before (entry count bits) = count := by
  rw [before,entry,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt fits,Nat.zero_add]

private theorem word_entry (count bits : Nat) (fits : bits < 2^32) : word (entry count bits) = bits := by
  rw [word,Nat.and_two_pow_sub_one_eq_mod,entry,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fits]

/-- The four-bit lookup implementation, retained as a reference for
the same packed representation. -/
def rankNibble (table : Table) (i : Nat) : Nat :=
  let block := table.getD (i/32) 0
  before block + lowCount (word block) (i%32)

def rank (table : Table) (i : Nat) : Nat :=
  let block := table.getD (i/32) 0
  before block + ParallelWordCount.countLow (UInt32.ofNat block) ⟨i%32,Nat.mod_lt _ (by decide)⟩

theorem rank_eq_nibble (table : Table) (i : Nat) : rank table i = rankNibble table i := by
  simp only [rank,rankNibble,ParallelWordCount.countLow_exact,lowCount_exact,word,UInt32.toNat_ofNat',
    Nat.and_two_pow_sub_one_eq_mod]

structure Valid (mark : Nat → Bool) (slots : Nat) (table : Table) : Prop where
  size : table.size = slots/32+1
  totalAt : ∀ k, k < table.size → before (table.getD k 0) = count mark 0 (32*k)
  wordAt : ∀ k, k < table.size → word (table.getD k 0) = pack mark (32*k) 32

theorem rank_exact (valid : Valid mark slots table) (i : Nat) (within : i ≤ slots) :
    rank table i = count mark 0 i := by
  have fits : i/32 < table.size := by rw [valid.size]; omega
  have rest : i%32 < 32 := Nat.mod_lt _ (by decide)
  rw [rank_eq_nibble,rankNibble,valid.totalAt _ fits,valid.wordAt _ fits,lowCount_exact,
    packed_bits_count _ _ _ (by omega)]
  have span : count mark 0 i = count mark 0 (32*(i/32)+i%32) := by rw [Nat.div_add_mod]
  rw [span,count_split,Nat.zero_add]

private structure Build (mark : Nat → Bool) (done : Nat) where
  table : Table
  size : table.size = done
  total : Nat
  exactTotal : total = count mark 0 (32*done)
  totalAt : ∀ k, k < done → before (table.getD k 0) = count mark 0 (32*k)
  wordAt : ∀ k, k < done → word (table.getD k 0) = pack mark (32*k) 32

private def Build.push (state : Build mark done) : Build mark (done+1) :=
  let bits := pack mark (32*done) 32
  let block := entry state.total bits
  have width : bits < 2^32 := pack_width _ _ _
  let pushed := state.table.push block
  have size : pushed.size = done+1 := by simp [pushed,state.size]
  have old (k : Nat) (prior : k < done) : pushed.getD k 0 = state.table.getD k 0 := by
    have inside : k < state.table.size := by rw [state.size]; exact prior
    have insideNext : k < state.table.size+1 := by omega
    simp [pushed,Array.getD,inside,insideNext,Array.getElem_push_lt inside]
  have last : pushed.getD done 0 = block := by simp [pushed,Array.getD,← state.size]
  ⟨pushed,size,state.total+ParallelWordCount.popcount32 (UInt32.ofNat bits), by
    rw [state.exactTotal,ParallelWordCount.popcount32_cast_exact,packed_bits_count mark (32*done) 32 (by decide),
      show 32*(done+1) = 32*done+32 by omega,count_split,Nat.zero_add],
    fun k fits => by
      by_cases prior : k < done
      · rw [old k prior,state.totalAt k prior]
      · have here : k = done := by omega
        rw [here,last,before_entry _ _ width,state.exactTotal],
    fun k fits => by
      by_cases prior : k < done
      · rw [old k prior,state.wordAt k prior]
      · have here : k = done := by omega
        rw [here,last,word_entry _ _ width]⟩

private def fill (state : Build mark done) : (remaining : Nat) → Build mark (done+remaining)
  | 0 => state
  | n+1 => (by omega : (done+1)+n = done+(n+1)) ▸ fill state.push n
termination_by remaining => remaining

/-- Build the checkpoints directly. The final block makes the full
prefix addressable even when the length is a multiple of 32. -/
def build (mark : Nat → Bool) (slots : Nat) : {table : Table // Valid mark slots table} :=
  let first : Build mark 0 := ⟨#[],rfl,0,rfl,by omega,by omega⟩
  let final := fill first (slots/32+1)
  ⟨final.table,by simpa only [Nat.zero_add] using final.size,
    fun k fits => final.totalAt k (final.size ▸ fits),
    fun k fits => final.wordAt k (final.size ▸ fits)⟩

theorem build_wordWidth (mark : Nat → Bool) (slots k : Nat) (fits : k < (build mark slots).val.size) :
    word ((build mark slots).val.getD k 0) < 2^32 := by
  rw [(build mark slots).property.wordAt k fits]
  exact pack_width _ _ _

theorem entry_width (valid : Valid mark slots table) (k : Nat) (fits : k < table.size) :
    table.getD k 0 < 2^32*(slots+1) := by
  have prefixCount := valid.totalAt k fits
  have bound := IntervalMarkCounts.count_le_width mark 0 (32*k)
  have tableSize := valid.size
  have quotient : before (table.getD k 0) < slots+1 := by omega
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 32)).mp (by simpa [before,Nat.shiftRight_eq_div_pow] using quotient)

end CVLab.PackedPrefixRanks
