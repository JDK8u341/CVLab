import CVLab.MovingBandSeamExpressions
import CVLab.MovingBandBitSeam

open CVLab
open CVLab.SharedProgram
open CVLab.CausalColumnSeam.ExteriorCut (MovingBand)
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand.SeamChain

namespace SeamExperiment

private def low : MovingBand 1 := fun y _ => y == -1

private def middle (double : Bool) : MovingBand 1 :=
  fun y x => (y == 1) && (double || x.val == 0)

private def high : MovingBand 1 := fun y x => (y == 3) && (x.val == 0)

private def conflict (double : Bool) : SeamChain 1 :=
  .cons low 0 (.cons (middle double) 2 (.last high))

theorem each_cut_has_a_witness (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    checkPair rule 0 low (middle true) = true ∧ checkPair rule 2 (middle false) high = true := by
  rcases supported with rfl|rfl <;> decide +kernel

theorem no_joint_middle (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ double : Bool, (conflict double).verify rule = false := by
  rcases supported with rfl|rfl <;> intro double <;> cases double <;> decide +kernel

private def adjacent : SeamChain 1 :=
  .cons low 0 (.cons (fun _ _ => false) 1 (.last high))

#guard adjacent.verify life && adjacent.verify highLife
#guard ((.cons low 0 (.cons (fun _ _ => false) 0 (.last high)) : SeamChain 1).verify life) == false

private def joinAdjacent (rule : Rule) : Bool :=
  match admit rule (.last low), admit rule (.cons (fun _ _ => false) 1 (.last high)) with
  | some left,some right => (Checked.join? rule left 0 right).isSome
  | _,_ => false

#guard joinAdjacent life && joinAdjacent highLife

private def randomBits : Nat → Nat → List Bool
  | 0, _ => []
  | count+1, word =>
    let next := (1664525*word+1013904223) % 4294967296
    (next/65536%8 < 2) :: randomBits count next

private def generatedDonor (width seed : Nat) (cuts : List Int) : MovingBand width :=
  let bits := (randomBits ((width+1)*19) seed).toArray
  fun y x =>
    if y < -9 || 9 < y || cuts.contains y then false
    else bits[(y+9).toNat*(width+1)+x.val]?.getD false

private def generated (width seed : Nat) : SeamChain width :=
  .cons (generatedDonor width seed [-4]) (-4)
    (.cons (generatedDonor width (seed+17) [-4,-3]) (-3)
      (.cons (generatedDonor width (seed+43) [-3,1]) 1
        (.cons (generatedDonor width (seed+59) [1,2]) 2
          (.last (generatedDonor width (seed+83) [2])))))

private def admitWithProfiles (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    SeamChain width → Option (Checked rule width)
  | .last donor => some ⟨.last donor,rfl⟩
  | .cons donor cut rest => do
    let right ← admitWithProfiles rule supported rest
    let left : Checked rule width := ⟨.last donor,rfl⟩
    let below := prepareSeam rule left.val.lastDonor cut
    let above := prepareSeam rule right.val.first cut
    left.joinPrepared? rule supported cut right below above

private def admitWithCompact (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    SeamChain width → Option (Checked rule width)
  | .last donor => some ⟨.last donor,rfl⟩
  | .cons donor cut rest => do
    let right ← admitWithCompact rule supported rest
    let left : Checked rule width := ⟨.last donor,rfl⟩
    let below := prepareCompactSeam rule left.val.lastDonor cut
    let above := prepareCompactSeam rule right.val.first cut
    left.joinCompact? rule supported cut right below above

private def admitWithPacked (high : Bool) :
    SeamChain width → Option (Checked (if high then highLife else life) width)
  | .last donor => some ⟨.last donor,rfl⟩
  | .cons donor cut rest => do
    let right ← admitWithPacked high rest
    let left : Checked (if high then highLife else life) width := ⟨.last donor,rfl⟩
    let below := prepareBirthSide high left.val.lastDonor cut false
    let above := prepareBirthSide high right.val.first cut true
    left.joinBirth? high cut right below above

private def reuseProfile (rule : Rule) : List Bool :=
  let lower := prepareSeam rule low 0
  [true,false].map fun mode =>
    lower.data.compatible rule (prepareSeam rule (middle mode) 0).data

#guard reuseProfile life == [true,false]
#guard reuseProfile highLife == [true,false]

private def reads (width : Nat) : List Expressions.Read :=
  (List.range 8).flatMap fun time => (List.range (width+2)).map fun col => (time,col)

def check (high : Bool) (width seed : Nat) : String :=
  let rule := if high then highLife else life
  have supported : rule = life ∨ rule = highLife := by cases high <;> simp [rule]
  let chain := generated width seed
  let direct := admit rule chain
  let rectangular := admitWithProfiles rule supported chain
  if direct.isSome != rectangular.isSome then "rectangular profile mismatch" else
  if direct.isSome != (admitWithPacked high chain).isSome then "bit-plane profile mismatch" else
  match admitWithCompact rule supported chain with
  | none => if direct.isSome then "profile mismatch" else "-"
  | some checked =>
    if !direct.isSome then "profile mismatch" else
    let expr := Expressions.encode checked
    let bits := (List.range 17).flatMap fun (y : Nat) =>
      (expr.bind (Expressions.readRow ((y : Int)-8) (reads width))).eval Expressions.interpret .nil
    String.mk (bits.map fun bit => if bit then '1' else '0')

end SeamExperiment

def main : IO Unit := do
  for i in List.range 96 do
    let width := (i+1)%5
    let seed := i+1
    IO.println (SeamExperiment.check false width seed)
    IO.println (SeamExperiment.check true width seed)
