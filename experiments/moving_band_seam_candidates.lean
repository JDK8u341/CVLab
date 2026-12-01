import CVLab.MovingBandSeamQuotient

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut (MovingBand)
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand.SeamChain

private def low : MovingBand 1 := fun y _ => y == -1
private def middle (double : Bool) : MovingBand 1 :=
  fun y x => (y == 1) && (double || x.val == 0)
private def high : MovingBand 1 := fun y x => (y == 3) && (x.val == 0)
private def dark : MovingBand 1 := fun _ _ => false

private def conflict (rule : Rule) (supported : rule = life ∨ rule = highLife) : Bool :=
  let candidates := [middle false,middle true]
  (solveCandidates rule supported [low] [⟨0,candidates⟩]).isSome &&
  (solveCandidates rule supported candidates [⟨2,[high]⟩]).isSome &&
  !(solveCandidates rule supported [low] [⟨0,candidates⟩,⟨2,[high]⟩]).isSome &&
  (solveCandidates rule supported [low] [⟨0,middle false::dark::[middle true]⟩,⟨2,[high]⟩]).isSome

#guard conflict life (.inl rfl) && conflict highLife (.inr rfl)
#guard !(solveCandidates life (.inl rfl) [dark] [⟨0,[dark]⟩,⟨0,[dark]⟩]).isSome
#guard !(solveCandidates life (.inl rfl) [dark] [⟨0,[]⟩]).isSome
#guard !(solveCandidates life (.inl rfl) ([] : List (MovingBand 1)) []).isSome
#guard (solveCandidates life (.inl rfl) [dark] []).isSome

private def randomBits : Nat → Nat → List Bool
  | 0, _ => []
  | count+1, word =>
    let next := (1664525*word+1013904223) % 4294967296
    (next/65536%8 < 2) :: randomBits count next

private def donor (width seed : Nat) (cuts : List Int) : MovingBand width :=
  let bits := (randomBits ((width+1)*19) seed).toArray
  fun y x =>
    if y < -9 || 9 < y || cuts.contains y then false
    else bits[(y+9).toNat*(width+1)+x.val]?.getD false

private def pool (width seed size : Nat) (cuts : List Int) : List (MovingBand width) :=
  (List.range size).map fun i => donor width (seed+37*i) cuts

private def outcome (rule : Rule) (supported : rule = life ∨ rule = highLife) (width seed : Nat) : String :=
  let donors := pool width seed 2 [-2]
  let stages := [⟨-2,pool width (seed+11) 3 [-2,-1]⟩,⟨-1,pool width (seed+17) 3 [-1,3]⟩,
    ⟨3,pool width (seed+29) 2 [3]⟩]
  let original := solveCandidates rule supported donors stages
  match solveReduced rule supported donors stages with
  | none => if original.isSome then "missing reduced answer" else "-"
  | some result =>
    if !original.isSome then "unexpected reduced answer" else
    let bits := (List.range 5).flatMap fun time =>
      (List.range 19).flatMap fun (row : Nat) =>
        (List.range (width+1)).map fun col => result.val.query rule time ((row : Int)-9) col
    String.mk (bits.map fun bit => if bit then '1' else '0')

def main : IO Unit := do
  for i in List.range 64 do
    let width := 1+i%4
    IO.println (outcome life (.inl rfl) width (i+1))
    IO.println (outcome highLife (.inr rfl) width (i+1))
