import CVLab.FrontSixthExactArrange
import CVLab.FrontSixthExactFixed
import CVLab.FrontSixthExactIslands
import CVLab.FrontSixthManyTetra

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative.Many Relative.Many.ExactOne
open Relative.Many.ExactOne.Diagram

private def inspectSolution {n} {d : Diagram n} {pins : List (Fin n)} {b : Fin n → Bool}
    (s : d.Solution pins b) (z : Nat) : IO Unit := do
  let y := s.input z
  let some code := Relative.Universal.lift? z 25 | throw (IO.userError "Bad test code.")
  for i in pins do
    unless FrontStream.span (y i) == 8 + (b i).toNat do
      throw (IO.userError "Lost an external constraint.")
  for i in names d.clauses do
    unless (y i).length ≤ 9 && Relative.Universal.compile (y i) == z &&
        FrontStream.span (y i) == 8 + (s.value i).toNat do
      throw (IO.userError "Incorrect local replay.")
  for c in d.clauses do
    let raw := c.request.expand y
    unless FrontStream.span raw == 25 && Dense.Layout.compile raw == code do
      throw (IO.userError "A restored physical request failed.")

private def small (d : Diagram n) (pins : List (Fin n)) (b : Fin n → Bool) (sat : Bool) :
    IO Unit := do
  let some table := d.prepare pins 5 | throw (IO.userError "Small table rejected.")
  let some fixed := d.prepareFixed pins b 5 | throw (IO.userError "Small fixed table rejected.")
  let r := d.autoGroup pins
  let some opt := r.out.prepare pins 5 | throw (IO.userError "Small rewrite rejected.")
  let short := d.prune
  let some kept := short.prepare pins 5 | throw (IO.userError "Pruning increased width.")
  for answer in [table.solve b,fixed.solve,((d.prepareCache pins).solve b).1,
      r.solve opt b,solvePruned (d := d) kept b] do
    unless answer.isSome == sat do throw (IO.userError "Solvers disagree with reference.")
    if let some s := answer then
      for z in [93,122] do
        inspectSolution s z
        let some w := build? (d.clauses.map Clause.request) (fun _ => z) (payload s.value)
          | throw (IO.userError "One-bit payload rejected.")
        for i in List.finRange n do
          unless Dense.Layout.compile (w.decode i) == Dense.Layout.compile (s.input z i) do
            throw (IO.userError "Direct replay and vector disagree.")

private def fixtures : IO Unit := do
  small (.empty : Diagram 0) [] (fun _ => false) true
  small (.atom ⟨0,0,0⟩ : Diagram 1) [] (fun _ => false) false
  small (.atom ⟨0,0,1⟩ : Diagram 2) [0,0] (fun _ => false) true
  small (.atom ⟨0,0,1⟩ : Diagram 2) [0] (fun _ => true) false
  small (Bucket.fold (tetra.map atom)) [] (fun _ => false) false
  for i in List.finRange 4 do
    let d := Bucket.fold ((tetra.eraseIdx i.val).map atom)
    small d [] (fun _ => false) true
    small d [i,i] (tetraBit i) true
    small d [i] (fun _ => false) false
  let d : Diagram 5 := .join (.atom ⟨0,1,2⟩) (.atom ⟨1,2,3⟩)
  let ps : List (Fin 5) := [4,1,1,2,3,0]
  let b := fun i : Fin 5 => i == 1 || i == 4
  small d ps b true
  small d ps (fun _ => false) false
  unless (d.prepare ps 3).isNone && (d.prepareFixed [1,2] b 0).isNone do
    throw (IO.userError "Width guard failed.")
  let some full := d.prepare ps 4 | throw (IO.userError "Width 4 rejected.")
  let some fixed := d.prepareFixed ps b 0 | throw (IO.userError "Width 0 rejected.")
  unless fixed.solve.isSome && full.data.work.rows == 32 && fixed.data.work.rows == 3 do
    throw (IO.userError "Fixed table has the wrong size.")
  let budget := d.tree.witnessTableBudget (d.port ps)
  let attempt := d.tree.witnessTable? (d.port ps) (d.inside ps)
  unless (attempt budget.rows budget.attempts).isSome &&
      (attempt (budget.rows-1) budget.attempts).isNone &&
      (attempt budget.rows (budget.attempts-1)).isNone do
    throw (IO.userError "Row and attempt budgets must both pass.")
  IO.println s!"Five solvers, two physical codes. Tetrahedron and aliases OK. Varying pins {repr full.data.work}, fixed {repr fixed.data.work}."

private def sparseLabels : IO Unit := do
  let last : Fin (10^100) := ⟨10^100-1,by decide⟩
  let unused : Fin (10^100) := ⟨10^80,by decide⟩
  let cs : List (Clause (10^100)) :=
    (List.replicate 40 [⟨0,0,1⟩,⟨1,last,last⟩,⟨last,1,last⟩]).flatten
  let d := Bucket.fold (cs.map atom)
  let ps := [unused,last,last]
  let b := fun i => i == unused
  let r := d.autoGroup ps
  let some t := r.out.prepare ps 3 | throw (IO.userError "Sparse instance rejected.")
  let some s := r.solve t b | throw (IO.userError "Sparse witness missing.")
  unless (names cs).length == 3 && r.out.clauses.length == 2 &&
      [0,1,last,unused].map s.value == [false,true,false,true] do
    throw (IO.userError "Sparse labels lost.")
  inspectSolution s 122
  IO.println s!"10^100 labels, {cs.length} clauses -> {r.out.clauses.length}, {r.out.tree.nodeCount} nodes. Replayed all original requests, no dense vector."

private def duplicated (m : Nat) : IO Unit := do
  let d := family m
  let big := d.whole
  let cs := big.clauses
  let order := (names cs).reverse
  let s := Bucket.arrange cs [] order
  let some tab := s.diagram.prepare [] 3 | throw (IO.userError "Failed to regroup.")
  unless big.widthAt [] == 3*m && (big.prepare [] 3).isNone && d.paired.widthAt [] == 3 &&
      s.peak == 3 && (tab.solve (fun _ => false)).isSome && big.prune.widthAt [] ≤ 3 do
    throw (IO.userError "Regrouping error.")
  IO.println s!"{cs.length} requests, {3*m} identities, widths {big.widthAt []} -> {s.diagram.widthAt []}, peak {s.peak}, {repr tab.data.work}."

def main : IO Unit := do
  fixtures
  sparseLabels
  duplicated 16
