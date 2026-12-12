import CVLab.FrontSixthExactPhase

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative.Many Relative.Many.ExactOne
open Relative.Many.ExactOne.Diagram Relative.Many.ExactOne.Diagram.Bucket

private def check (n : Nat) (pos : 1 < n) : IO Unit := do
  let d := interleave n
  let cs := d.clauses
  let w := d.widthAt []
  let kept := d.prune
  unless w ≥ n && kept.widthAt [] ≥ n && kept.clauses.length == n do
    throw (IO.userError "Lost an indispensable row or the interleaving.")
  if n > 3 then
    unless (d.prepare [] 3).isNone && (kept.prepare [] 3).isNone do
      throw (IO.userError "Width guard ignored.")
  let order := sortedNames cs
  let s := arrange cs [] order
  let some tab := s.diagram.prepare [] 3 | throw (IO.userError "Bad elimination order.")
  let some sol := tab.solve (fun _ => false) | throw (IO.userError "Missing solution.")
  let work := tab.data.work
  unless s.peak == 3 && s.diagram.tree.nodeCount == 4*n+5 &&
      work.rows ≤ 8*(4*n+5) && work.attempts ≤ 8*(4*n+5) do
    throw (IO.userError "Exceeded proved budget.")
  for c in cs do
    let y := c.request.expand (sol.input 122)
    unless FrontStream.span y == 25 && Dense.Layout.compile y == 904 do
      throw (IO.userError "Wrong output placement.")
  let pins : List (Fin (n+2)) := [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨0,by omega⟩]
  let r := d.regroup pins order
  let some table := r.out.prepare pins 6 | throw (IO.userError "Pinned limit exceeded.")
  for p in List.finRange 3 do
    let b := @Sliding.phase n p
    let some direct := Sliding.solve (interleave_perm n) pins b
      | throw (IO.userError "Phase solver rejected.")
    let some x := r.solve table b | throw (IO.userError "Table solver rejected.")
    unless Sliding.tag x.value == p && Sliding.choose pins b == some p &&
        (List.finRange (n+2)).all (fun i => x.value i == b i && direct.value i == b i) do
      throw (IO.userError "Phase disagreed with the table.")
  for c in [true,false] do
    unless (Sliding.choose pins (fun _ => c)).isNone &&
        (r.solve table (fun _ => c)).isNone do
      throw (IO.userError "Accepted a conflicting triple.")
  -- Every deletion admits a witness which is impossible for the full list.
  for t in List.finRange n do
    let bad := Sliding.gap t
    for j in List.finRange n do
      let c := Sliding.row j
      let count := (bad c.i).toNat + (bad c.j).toNat + (bad c.k).toNat
      unless (count == 1) == (j != t) do throw (IO.userError "Deletion witness failed.")
  IO.println s!"{n} overlapping requests, width {w}, pruned {kept.widthAt []}, sorted {s.diagram.widthAt []}. {s.diagram.tree.nodeCount} nodes, {repr work}. All three phases and both conflicts matched."

private def implicitChain : IO Unit := do
  let n := 10^100
  let a : Fin (n+2) := ⟨0,by omega⟩
  let last : Fin (n+2) := ⟨n+1,by omega⟩
  let b := fun i : Fin (n+2) => i == last
  let some p := Sliding.choose [last,a,last] b | throw (IO.userError "No phase.")
  let x := @Sliding.read n 122 p
  unless p == 2 && FrontStream.span (x a) == 8 && FrontStream.span (x last) == 9 do
    throw (IO.userError "Wrong endpoints.")
  let ids : List (Fin n) := [⟨0,by decide⟩,⟨n/2,by decide⟩,⟨n-1,by decide⟩]
  for t in ids do
    let raw := (Sliding.row t).request.expand x
    unless FrontStream.span raw == 25 && Dense.Layout.compile raw == 904 do
      throw (IO.userError "Large request replay failed.")
  let back : Fin (n+2) := ⟨n-2,by omega⟩
  unless (Sliding.choose [last,back] b).isNone do
    throw (IO.userError "Missed a conflict at equal residue.")
  IO.println s!"10^100 implicit windows, selected phase {p.val}. Verified first, middle, last placements and rejected equal-residue conflict."

def main : IO Unit := do
  check 2 (by decide)
  check 9 (by decide)
  check 48 (by decide)
  implicitChain
