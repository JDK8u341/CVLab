import CVLab.IndependentWindows
import CVLab.FiniteBehavior

namespace CVLab

open BoundaryMachine

/-- A common continuation and a separating continuation give exponentially many distinguishable prefixes. -/
theorem independent_recognizer_lower {Symbol : Type} (language : List Symbol → Prop)
    (zero one common mark : Symbol) (baseZero : language [zero,common]) (baseOne : language [one,common])
    (markOne : language [one,mark]) (markZero : ¬ language [zero,mark])
    (copies : Nat) {size : Nat} (recognizer : BoundaryMachine (Fin size) (Fin copies → Symbol) Bool)
    (initial : Fin size) (recognizes : ∀ word, recognizer.emit (recognizer.run initial word) = true ↔
      independentLanguage (fun _ => language) word) : 2 ^ copies ≤ size := by
  let firstWord : Fin (2 ^ copies) → List (Fin copies → Symbol) := fun code =>
    [fun i => if code.val.testBit i.val then one else zero]
  let testWord : Fin copies → List (Fin copies → Symbol) := fun j =>
    [fun i => if i = j then mark else common]
  have reports (code : Fin (2 ^ copies)) (j : Fin copies) :
      independentLanguage (fun _ => language) (firstWord code ++ testWord j) ↔ code.val.testBit j.val = true := by
    constructor
    · intro valid
      have localReport := valid j
      cases h : code.val.testBit j.val with
      | false => exact (markZero (by simpa [firstWord, testWord, h] using localReport)).elim
      | true => rfl
    · intro marked i
      by_cases same : i = j
      · subst i
        simpa [firstWord, testWord, marked] using markOne
      · cases bit : code.val.testBit i.val with
        | false => simpa [firstWord, testWord, same, bit] using baseZero
        | true => simpa [firstWord, testWord, same, bit] using baseOne
  let stored := fun code => recognizer.run initial (firstWord code)
  have separates (left right : Fin (2 ^ copies)) (equal : stored left = stored right) : left = right := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases inside : i < copies
    · let j : Fin copies := ⟨i, inside⟩
      have sameLanguage : independentLanguage (fun _ => language) (firstWord left ++ testWord j) ↔
          independentLanguage (fun _ => language) (firstWord right ++ testWord j) := by
        rw [← recognizes, ← recognizes, recognizer.run_append, recognizer.run_append]
        exact (congrArg (fun state => recognizer.emit (recognizer.run state (testWord j))) equal) ▸ Iff.rfl
      exact Bool.eq_iff_iff.mpr ((reports left j).symm.trans (sameLanguage.trans (reports right j)))
    · have power : 2 ^ copies ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inside)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le left.isLt power),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le right.isLt power)]
  let reached := (List.finRange (2 ^ copies)).map stored
  have unique : reached.Nodup := List.pairwise_map.mpr
    ((finRange_distinct (2 ^ copies)).imp fun different same => different (separates _ _ same))
  have sizeBound := nodup_length_of_subset reached (List.finRange size) unique (fun i _ => mem_finRange i)
  simpa [reached] using sizeBound

end CVLab
