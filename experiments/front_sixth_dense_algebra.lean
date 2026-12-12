import CVLab.FrontSixthDenseAlgebra
import CVLab.FrontSixthAgeTests

open CVLab CVLab.SharedProgram CVLab.FrontSixth.History
open CVLab.FrontSixth.History.ActionRank CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open CVLab.FrontFifth.History (phaseOf blankFuture advancePast)
open Dense (Token)

private def reset (m : Nat) : Input :=
  [⟨false,126-m⟩,⟨true,m⟩,⟨false,1⟩,⟨true,1⟩]

private def seed : Program (ActionProgram.Op false 0) [] .action :=
  .node (.block true 120) .nil (.node (.block false 1) .nil
    (.node .concat (.cons (.there .here) (.cons .here .nil))
      (.node (.block true 1) .nil
        (.node .concat (.cons (.there .here) (.cons .here .nil)) (.ret .here)))))

private def algebra : IO Unit := do
  let a := Token.compile (reset 120)
  let b := Token.compile (reset 121)
  let c := Token.compile (reset 118)
  let words := [a,c,Token.compile [],Token.compile [⟨true,3⟩]]
  unless a == b && a != c && (encode (reset 120)).code.val != (encode (reset 121)).code.val do
    throw (IO.userError "Unexpected canonical equality.")
  for x in words do
    for y in words do
      for z in words do
        unless (x.append y).append z == x.append (y.append z) do
          throw (IO.userError "Non-associative tokens.")
  let input : Input := [⟨true,120⟩,⟨false,1⟩,⟨true,1⟩]
  let base := Token.compile input
  for n in [0,1,2,7,8,9,32] do
    unless base.power n == Token.compile (copies input n) do throw (IO.userError "Power mismatch.")
  let graph := seed.bind (ActionProgram.double false 0 128)
  let result := Token.evaluate graph
  unless result == base.power (2^128) && result.width == 122*2^128 do
    throw (IO.userError "Shared doubling changed the token.")
  IO.println s!"Merged reset lengths 120 and 121 at rank {a.index.val}, kept 118 distinct. 64 associations, seven literal powers, {graph.nodes} shared nodes and {graph.edges} edges."

/-- The exact order of the twelve bits in Reset.sample3. -/
private def probes : List (Nat × Bool × List Nat) :=
  [(0,false,[0,2,3,4,5]),(0,true,[0,1]),(1,false,[0,1]),(1,true,[0,1]),(2,false,[0])]

private def specimen (i : Fin 3) (on : Bool) : Word :=
  Obstruction.specimen 0 i (width := 128) (by unfold Obstruction.center; omega) on

private def distinguish (i : Fin 3) : IO Nat := do
  let a := specimen i false
  let b := specimen i true
  let x := Token.ofWord a
  let y := Token.ofWord b
  let ages := Dense.choose a.width a.form b.form
  unless ages == [61,62,63] && x != y do throw (IO.userError "Missing selected age or distinction.")
  let mut mask := 0
  let mut j := 0
  for (r,rule,offsets) in probes do
    let t := ages[r]!
    if late : 60 ≤ t then
      let prepared ← IO.mkRef (BlockProgram.prepare (t := t) (Compiled.prepare rule (phaseOf t)))
      let q ← prepared.get
      let blank := q.catalog.compress (.inr ⟨0,none⟩)
      let out := fun w : Word => w.window q late blank (List.replicate 7 false)
      let left := out x.word
      let right := out y.word
      unless left == out a && right == out b do throw (IO.userError "Changed a seven-column window.")
      let cone := fun (w : Word) (offset : Nat) =>
        let row := FrontPair.join (advancePast blankFuture w.replay) blankFuture
        (PeriodicColumns.sixthCone (PeriodicColumns.planarRule rule) row t ((offset : Int)-t)).sixth
      for offset in offsets do
        let l := left[offset]!.2
        let h := right[offset]!.2
        unless l == cone a offset && h == cone b offset do
          throw (IO.userError "Physical probe mismatch.")
        if l != h then mask := mask + 2^j
        j := j+1
    else throw (IO.userError "Age below 60.")
  unless j == 12 do throw (IO.userError "Wrong probe count.")
  return mask

def main : IO Unit := do
  algebra
  let masks ← (List.finRange 3).mapM distinguish
  unless masks == [32,128,2048] do throw (IO.userError s!"Unexpected distinction masks {masks}.")
  IO.println s!"Three width-128 pairs, ages 61–63, 30 window comparisons and 72 physical sixth-line checks. Difference masks {masks}."
