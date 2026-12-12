import CVLab.FrontSixthManyScale
import CVLab.FrontSixthManyTetra

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative.Many Relative.Many.ExactOne

private def z := Relative.Universal.compile [⟨false,8⟩]

private def test (cs : List (Clause n)) (b : Fin n → Bool) (want : Bool) : IO Unit := do
  let p := payload b
  let code : Fin n → Nat := fun _ => z
  let rs := cs.map Clause.request
  let compact := (compress cs).map Clause.request
  let short := core rs
  let check := build? rs code p
  unless check.isSome == want && short.length ≤ n+1 && compact.length ≤ n &&
      verify short code p == want && verify compact code p == want do
    throw (IO.userError "Witness validation or compression failed.")
  let x := materialize code p
  unless (List.finRange n).all (fun i => bits x i == b i && Relative.Universal.compile (x i) == z) do
    throw (IO.userError "Input identity lost.")
  let some placed := Relative.Universal.lift? z 25 | throw (IO.userError "Invalid reference.")
  let mut physical := true
  for r in rs do
    unless r.graph.nodes == 2 && r.graph.edges == 4 && r.target == 25 do
      throw (IO.userError "Graph size changed.")
    let a := r.expand x
    if FrontStream.span a != 25 then physical := false
    else unless Dense.Layout.compile a == placed do
      throw (IO.userError "Different placement codes at a satisfied clause.")
  unless physical == want do throw (IO.userError "Raw block check differs.")

private def four : IO Unit := do
  unless (compress tetra).length == 4 do throw (IO.userError "Lost a necessary face.")
  for i in List.finRange 4 do
    test tetra (tetraBit i) false
    test (tetra.eraseIdx i.val) (tetraBit i) true
  test [⟨0,0,1⟩,⟨1,2,2⟩] (fun i : Fin 3 => decide (i.val == 1)) true
  test [⟨0,0,1⟩,⟨1,2,2⟩] (fun i : Fin 3 => decide (i.val == 0)) false
  test [] (fun i : Fin 0 => nomatch i) true
  IO.println "Four faces retained. All four deletions witnessed, repeated variable and zero-slot checks passed."

private def batch : IO Unit := do
  let cs : List (Clause 24) := (List.range 400).map fun i =>
    ⟨⟨i%8,by omega⟩,⟨8+(i/8)%8,by omega⟩,⟨16+(i/64)%8,by omega⟩⟩
  let left := fun i : Fin 24 => decide (i.val < 8)
  let middle := fun i : Fin 24 => decide (8 ≤ i.val ∧ i.val < 16)
  test cs left true
  test cs middle true
  test cs (fun i => decide (i.val ≤ 8)) false
  let ds := compress cs
  let a := inputs z left
  let b := inputs z middle
  let positions := cs.map (fun c => Dense.Layout.compile (c.request.expand a))
  unless cs.all (fun c => Dense.Layout.compile (c.request.expand b) == positions.head!) do
    throw (IO.userError "Another solution changed an output code.")
  IO.println s!"{cs.length} clauses over 24 shared variables reduced to {ds.length}. Two witnesses, one rejection. Every accepted output has positioning code {positions.head!}."

def main : IO Unit := do
  four
  batch
