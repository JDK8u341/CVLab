import CVLab.Dynamics

namespace CVLab

structure CountLanes (α : Type) where
  ones : α
  twos : α
  fours : α
  eights : α

namespace CountLanes

def push (xor and : α → α → α) (count : CountLanes α) (bits : α) : CountLanes α :=
  let carryTwo := and count.ones bits
  let carryFour := and count.twos carryTwo
  let carryEight := and count.fours carryFour
  ⟨xor count.ones bits, xor count.twos carryTwo, xor count.fours carryFour, xor count.eights carryEight⟩

def tally (zero : α) (xor and : α → α → α) : List α → CountLanes α
  | [] => ⟨zero, zero, zero, zero⟩
  | bits :: neighbors => push xor and (tally zero xor and neighbors) bits

def output (xor and or : α → α → α) (center : α) (count : CountLanes α) : α :=
  let twoOrThree := xor count.twos (and count.twos (or count.fours count.eights))
  and twoOrThree (or count.ones center)

def atBit (count : CountLanes Nat) (i : Nat) : CountLanes Bool :=
  ⟨count.ones.testBit i, count.twos.testBit i, count.fours.testBit i, count.eights.testBit i⟩

theorem push_atBit (count : CountLanes Nat) (bits i : Nat) :
    (push (· ^^^ ·) (· &&& ·) count bits).atBit i =
      push Bool.xor Bool.and (count.atBit i) (bits.testBit i) := by
  simp only [push, atBit, Nat.testBit_xor, Nat.testBit_and]

theorem tally_atBit (neighbors : List Nat) (i : Nat) :
    (tally 0 (· ^^^ ·) (· &&& ·) neighbors).atBit i =
      tally false Bool.xor Bool.and (neighbors.map fun bits => bits.testBit i) := by
  induction neighbors with
  | nil => simp [tally, atBit]
  | cons x xs ih => simp only [tally, List.map_cons, push_atBit, ih]

theorem output_atBit (center : Nat) (count : CountLanes Nat) (i : Nat) :
    (output (· ^^^ ·) (· &&& ·) (· ||| ·) center count).testBit i =
      output Bool.xor Bool.and Bool.or (center.testBit i) (count.atBit i) := by
  simp only [output, atBit, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]

set_option maxRecDepth 4000 in
theorem output_matches_life (center a b c d e f g h : Bool) :
    output Bool.xor Bool.and Bool.or center (tally false Bool.xor Bool.and [a,b,c,d,e,f,g,h]) =
      life center ([a,b,c,d,e,f,g,h].filter id).length :=
  (by decide +kernel : ∀ center a b c d e f g h : Bool,
    output Bool.xor Bool.and Bool.or center (tally false Bool.xor Bool.and [a,b,c,d,e,f,g,h]) =
      life center ([a,b,c,d,e,f,g,h].filter id).length) center a b c d e f g h

end CountLanes

/-- Apply Life to every column of the middle row, with the given rows above and below. -/
def updateRowBits (above here below : Nat) : Nat :=
  CountLanes.output (· ^^^ ·) (· &&& ·) (· ||| ·) here (CountLanes.tally 0 (· ^^^ ·) (· &&& ·)
    [above <<< 1, above, above >>> 1, here <<< 1, here >>> 1, below <<< 1, below, below >>> 1])

theorem updateRowBits_at (above here below i : Nat) : (updateRowBits above here below).testBit i =
    life (here.testBit i)
      ([(above <<< 1).testBit i, above.testBit i, (above >>> 1).testBit i,
        (here <<< 1).testBit i, (here >>> 1).testBit i,
        (below <<< 1).testBit i, below.testBit i, (below >>> 1).testBit i].filter id).length := by
  simp only [updateRowBits, CountLanes.output_atBit, CountLanes.tally_atBit, List.map_cons, List.map_nil]
  exact CountLanes.output_matches_life ..

def readBits (row : Nat) (x : Int) : Bool := if 0 ≤ x then row.testBit x.toNat else false

@[simp] theorem readBits_zero (x : Int) : readBits 0 x = false := by simp [readBits]

theorem readBits_nat (row i : Nat) : readBits row i = row.testBit i := by simp [readBits]

def shiftBits (d : Int) (row : Nat) : Nat := if 0 ≤ d then row <<< d.toNat else row >>> (-d).toNat

theorem readBits_shift (d : Int) (row : Nat) (x : Int)
    (margin : ∀ j < (-d).toNat, row.testBit j = false) :
    readBits (shiftBits d row) x = readBits row (x - d) := by
  by_cases right : 0 ≤ d
  · rw [shiftBits, if_pos right]
    by_cases inside : 0 ≤ x
    · rw [readBits, if_pos inside, Nat.testBit_shiftLeft]
      by_cases enough : d ≤ x
      · have natural : d.toNat ≤ x.toNat := by omega
        have index : x.toNat - d.toNat = (x - d).toNat := by omega
        have target : 0 ≤ x - d := by omega
        simp only [natural, decide_true, Bool.true_and, index, readBits, if_pos target]
      · have natural : ¬ d.toNat ≤ x.toNat := by omega
        have outside : ¬ 0 ≤ x - d := by omega
        simp only [natural, decide_false, Bool.false_and, readBits, if_neg outside]
    · have outside : ¬ 0 ≤ x - d := by omega
      simp [readBits, inside, outside]
  · rw [shiftBits, if_neg right]
    by_cases inside : 0 ≤ x
    · have target : 0 ≤ x - d := by omega
      have index : (-d).toNat + x.toNat = (x - d).toNat := by omega
      simp [readBits, inside, target, index]
    · by_cases target : 0 ≤ x - d
      · have bound : (x - d).toNat < (-d).toNat := by omega
        simp [readBits, inside, target, margin _ bound]
      · simp [readBits, inside, target]

theorem readBits_update (a b c : Nat) (x : Int)
    (az : a.testBit 0 = false) (bz : b.testBit 0 = false) (cz : c.testBit 0 = false) :
    readBits (updateRowBits a b c) x = life (readBits b x)
      ([readBits a (x - 1), readBits a x, readBits a (x + 1), readBits b (x - 1), readBits b (x + 1),
        readBits c (x - 1), readBits c x, readBits c (x + 1)].filter id).length := by
  by_cases inside : 0 ≤ x
  · have asRead (row : Nat) (d : Int) (bound : ∀ j < (-d).toNat, row.testBit j = false) :
        (shiftBits d row).testBit x.toNat = readBits row (x - d) := by
      rw [← readBits_nat, Int.toNat_of_nonneg inside]
      exact readBits_shift d row x bound
    have right (row : Nat) : (row <<< 1).testBit x.toNat = readBits row (x - 1) :=
      asRead row 1 (by intro j invalid; omega)
    have left (row : Nat) (zero : row.testBit 0 = false) :
        (row >>> 1).testBit x.toNat = readBits row (x + 1) := by
      have eq := asRead row (-1) (by
        intro j bound
        have : j = 0 := by omega
        simpa [this] using zero)
      exact eq
    simp only [readBits, if_pos inside, updateRowBits_at] at ⊢
    rw [right, right, right, left a az, left b bz, left c cz]
    simp only [readBits, if_pos inside]
  · have negLeft : ¬ 0 ≤ x - 1 := by omega
    have allRight (row : Nat) (zero : row.testBit 0 = false) : readBits row (x + 1) = false := by
      by_cases right : 0 ≤ x + 1
      · have index : x + 1 = 0 := by omega
        simpa [index, readBits] using zero
      · simp [readBits, right]
    rw [allRight a az, allRight b bz, allRight c cz]
    simp [readBits, inside, negLeft, life]

end CVLab
