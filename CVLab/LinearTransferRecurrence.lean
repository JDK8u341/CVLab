import CVLab.Lifting
import Init.Data.BitVec.Lemmas

namespace CVLab

def xorWords {width : Nat} (words : List (BitVec width)) : BitVec width := words.foldr (· ^^^ ·) 0

private theorem mapXorWords {width : Nat} (move : BitVec width → BitVec width)
    (zero : move 0 = 0) (additive : ∀ a b, move (a ^^^ b) = move a ^^^ move b)
    (words : List (BitVec width)) : move (xorWords words) = xorWords (words.map move) := by
  induction words with
  | nil => exact zero
  | cons head rest ih =>
    change move (head ^^^ xorWords rest) = move head ^^^ xorWords (rest.map move)
    rw [additive,ih]

/-- A certified state dependency at a single iteration gives the same
    linear recurrence at all later iterations. -/
theorem linearTransfer_recurrence {width : Nat} (move : BitVec width → BitVec width)
    (zero : move 0 = 0) (additive : ∀ a b, move (a ^^^ b) = move a ^^^ move b)
    (seed : BitVec width) (degree : Nat) (shifts : List Nat)
    (relation : iterate move degree seed = xorWords (shifts.map fun i => iterate move i seed)) (age : Nat) :
    iterate move (degree+age) seed = xorWords (shifts.map fun i => iterate move (i+age) seed) := by
  induction age with
  | zero => exact relation
  | succ age ih =>
    change move (iterate move (degree+age) seed) =
      xorWords (shifts.map fun i => move (iterate move (i+age) seed))
    rw [ih,mapXorWords move zero additive,List.map_map]
    rfl

/-- A linear Boolean read of the transfer state satisfies every
    recurrence certified for that state. -/
theorem linearTransfer_readout_recurrence {width : Nat} (move : BitVec width → BitVec width)
    (zero : move 0 = 0) (additive : ∀ a b, move (a ^^^ b) = move a ^^^ move b)
    (read : BitVec width → Bool) (blank : read 0 = false)
    (readsSum : ∀ a b, read (a ^^^ b) = Bool.xor (read a) (read b))
    (seed : BitVec width) (degree : Nat) (shifts : List Nat)
    (relation : iterate move degree seed = xorWords (shifts.map fun i => iterate move i seed)) (age : Nat) :
    read (iterate move (degree+age) seed) =
      shifts.foldr (fun i rest => Bool.xor (read (iterate move (i+age) seed)) rest) false := by
  rw [linearTransfer_recurrence move zero additive seed degree shifts relation age]
  clear relation
  induction shifts with
  | nil => exact blank
  | cons head tail ih =>
    simp only [List.map_cons,List.foldr_cons, xorWords] at ih ⊢
    rw [readsSum,ih]

end CVLab
