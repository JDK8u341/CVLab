import CVLab.DelayedBlockHistoryResidual

open CVLab CVLab.DelayedBlocks CVLab.DelayedBlocks.Dense CVLab.DelayedBlocks.Dense.Named
open HistoryResidual

-- Construct ordinary probe lists from integer digits, independently of the Lean codec.
private def history (label : Nat) : List Observation :=
  if label ≥ 27 then [probe (0 : Fin 3) false,probe (0 : Fin 3) true] else
    (List.finRange 3).filterMap fun i =>
      match label / 3^(2-i.val) % 3 with
      | 0 => none
      | 1 => some (probe i false)
      | _ => some (probe i true)

private def models (label : Nat) : List Nat :=
  (List.range 8).filter fun assignment =>
    label < 27 && (List.range 3).all fun i =>
      let digit := label / 3^(2-i) % 3
      digit == 0 || (digit == 2) == assignment.testBit i

private def checkThree (atlas : Atlas true) : IO Unit := do
  let states := (List.range 28).map fun i => (summarize atlas 3 (history i),models i)
  for (lhs,first) in states.zipIdx do
    unless (pack lhs.1).val == first do throw (IO.userError "packed ternary order changed")
    for (rhs,second) in states.zipIdx do
      let want := lhs.2.any fun assignment => rhs.2.contains assignment
      unless compatible lhs.1 rhs.1 == want do throw (IO.userError s!"wrong suffix response at {first},{second}")
      let merged := summarize atlas 3 (history first ++ history second)
      unless merged.isSome == want do throw (IO.userError "history replay disagrees with the bit-set intersection")
  IO.println "28 distinct labels, 784 suffix answers agree with the eight explicit Boolean assignments"

private def large (n : Nat) (positive : 0 < n) (atlas : Atlas true) : IO Unit := do
  let digits (i : Fin n) : Fin 3 := ⟨i.val%3,Nat.mod_lt _ (by decide)⟩
  let reads := historyOf digits
  let encoded := pack (summarize atlas n reads)
  let recovered := unpack encoded
  let last : Fin n := ⟨n-1,by omega⟩
  let inspect (bit : Bool) := compatible recovered (summarize atlas n [probe last bit])
  unless inspect false == allows (digits last) false && inspect true == allows (digits last) true do
    throw (IO.userError "wrong suffix response after decoding the large label")
  IO.println s!"{n} independent names, {reads.length} physical reads, {((3^n : Nat).log2)+1} bits suffice for every label"

def main : IO Unit := do
  let atlas := Atlas.build true
  checkThree atlas
  large 1024 (by decide) atlas
