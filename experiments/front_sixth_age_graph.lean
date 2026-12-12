import CVLab.FrontSixthAgeGraph
import CVLab.FrontSixthSupplementBits
import CVLab.FrontBoundaryRecover
import CVLab.FrontSixthActionBits

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.AgeTransfer.Universal
open CVLab.FrontFifth.History (phaseOf blankFuture)

section

variable {p : BlockProgram high 60} {q : BlockProgram rule u} {late : 60 ≤ u}
  {before : Directory p (by decide)} {after : Directory q late}

private def sameEntry (a b : Entry before after) : Bool :=
  a.width == b.width && a.old.val == b.old.val && a.tag.val == b.tag.val &&
    a.target.val == b.target.val

private def check (before : Directory p (by decide)) (after : Directory q late) : IO Unit := do
  let dead := if rule then 4 else 5
  let pulse : Input := [⟨true,2*u-3⟩,⟨false,1⟩]
  let split : Input := [⟨true,3⟩,⟨false,0⟩,⟨true,2*u-6⟩,⟨false,1⟩]
  let seed ← IO.mkRef (Entry.encode before after pulse)
  let a ← seed.get
  unless sameEntry a (Entry.encode before after split) && a.target.val == (after.encode split).val do
    throw (IO.userError "A zero-length block changed the canonical entry.")
  let triples : List (Input × Input × Input) :=
    [([⟨true,115⟩],[⟨true,5⟩],[⟨true,1⟩]),
     ([⟨true,2*u-3⟩],[⟨false,1⟩],[⟨false,2⟩,⟨true,3⟩]),
     ([⟨false,8⟩],pulse,[⟨true,4⟩]),
     ([],[⟨false,0⟩],[⟨true,3⟩])]
  for (left,mid,right) in triples do
    let x := Entry.encode before after left
    let y := Entry.encode before after mid
    let z := Entry.encode before after right
    let l := (x.append late y).append late z
    let r := x.append late (y.append late z)
    let word := left ++ mid ++ right
    unless sameEntry l r && sameEntry l (Entry.encode before after word) &&
        l.target.val == (after.encode word).val do
      throw (IO.userError "Nested concatenations disagreed on width, tag or rank.")
  for n in [0,1,2,7,8,13] do
    let b := a.power late n
    unless sameEntry b (Entry.encode before after (copies pulse n)) do
      throw (IO.userError s!"Canonical power disagreed with {n} copies.")
  let initial : CompactCode rule u := .inl ⟨u-7,by omega⟩
  let graph : SharedProgram.Program (ActionProgram.Op rule u) [] .action :=
    .node (.block true (2*u-3)) .nil
      (.node (.block false 1) .nil
        (.node .concat (.cons (.there .here) (.cons .here .nil)) (.ret .here)))
  let repeated := graph.bind (ActionProgram.double rule u 3)
  let assigned : Entry before after := repeated.eval (Value := Entry.Value before after)
    (s := .action) (Entry.interpret before after late) .nil
  unless sameEntry assigned (a.power late 8) && sameEntry assigned (a.doubleFast late 3) do
    throw (IO.userError "The shared graph and direct power gave different entries.")
  let query : SharedProgram.Program (ActionProgram.Op rule u) [] .response :=
    repeated.bind (.node (.initial initial) .nil
      (.node .apply (.cons (.there .here) (.cons .here .nil))
        (.node (.read blankFuture (dead-1)) (.cons .here .nil) (.ret .here))))
  let result : Response := query.eval (Value := Entry.Value before after)
    (s := .response) (Entry.interpret before after late) .nil
  let ref := q.catalog.decode late (q.advance late initial (copies pulse 8)) blankFuture (dead-1)
  unless result == ref && result == (FrontFifth.blank,true) do
    throw (IO.userError "The sixth-line read disagreed with the eight-copy reference.")
  let repeatCount ← IO.mkRef (10^100 : Nat)
  let start ← IO.monoNanosNow
  let powered ← IO.mkRef ((← seed.get).doubleFast late (← repeatCount.get))
  let b ← powered.get
  let reading ← IO.mkRef (q.catalog.decode late ((after.get b.target).run initial) blankFuture (dead-1))
  let finish ← IO.monoNanosNow
  unless (← reading.get) == ref && b.width == 2*u+7 && sameEntry b assigned &&
      sameEntry b (a.power late (← repeatCount.get)) do
    throw (IO.userError "The doubling chain lost the clipped width or changed the pulse.")
  let single := Entry.encode before after [⟨true,1⟩]
  let edge := 2*u+7
  let below := single.power late (edge-1)
  let atEdge := single.power late edge
  unless below.width == edge-1 && atEdge.width == edge && below.target.val == atEdge.target.val &&
      sameEntry atEdge (single.power late (edge+1)) do
    throw (IO.userError "Unexpected stabilization point for the capped triple.")
  let bits := Nat.log2 (capacity rule 60 u-1)+1
  let lower := 2*(u-60)+1
  unless 2^(bits-1) < lower && lower ≤ 2^bits do
    throw (IO.userError "Bit width disagreed with the alphabet lower bound.")
  if fits : capacity rule 60 u ≤ 2^bits then
    for e in [a,b,below,atEdge] do
      let packed := pack fits e.tag
      let tag := unpackBits rule 60 u packed
      unless tag.val == e.tag.val && (recover before after e.old e.width tag).val == e.target.val do
        throw (IO.userError "Bit packing changed an entry.")
  else throw (IO.userError "Alphabet exceeds bit budget.")
  IO.println s!"Target HighLife {rule}, age {Nat.log2 u+1} bits, tag {bits} bits, old rank {before.bits} bits, target rank {after.bits} bits. Checked four triples, six powers and a {query.nodes}-node {query.edges}-edge closed query. 2^(10^100) copies and pulse read in {(finish-start)/1000} μs, capped width {b.width.log2+1} bits."
  (← IO.getStdout).flush

end

private def run (rule : Bool) : IO Unit := do
  let base := if rule then 60 else 61
  have late : 60 ≤ base := by cases rule <;> decide
  let p := BlockProgram.prepare (t := 60) (Compiled.prepare (!rule) (phaseOf 60))
  let shared ← IO.mkRef (BoundaryPhase.Table.prepare rule (phaseOf base))
  let table ← shared.get
  let before ← IO.mkRef ((BoundaryPhase.Table.prepare (!rule) 0).atAge p (by decide) (by decide))
  for u in [base+32,base+64,4*10^100+base] do
    if ok : 60 ≤ u then
      if same : phaseOf u = phaseOf base then
        let q := BlockProgram.prepare (t := u) (Compiled.prepare rule (phaseOf u))
        let after ← IO.mkRef (table.atAge q ok same)
        check (← before.get) (← after.get)
      else throw (IO.userError "Wrong phase.")
    else throw (IO.userError "Invalid age.")

def main : IO Unit := do
  run false
  run true
