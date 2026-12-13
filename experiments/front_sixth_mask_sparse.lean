import CVLab.FrontSixthMaskSparse
import CVLab.SeamCountWitness

open CVLab CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative.Many.ExactOne.Chain
open ContiguousSeam.CountTransfer (Pair restore asColumn)

/-- On small masks compare all sixteen boundary choices with the
    independent suffix solver, including every selected witness bit. -/
private def check (n : Nat) (holes : List Nat) : IO Nat := do
  let a := Engine.sparse n holes
  let m := Engine.maskOf n holes
  let runs := Engine.chunks n holes
  unless a.data.len == n && a.data.code == Priority.Code.rank m &&
      runs.length ≤ 2*holes.length+1 && a.data.depth ≤ Engine.ceilLog2 runs.length do
    throw (IO.userError s!"Invalid sparse summary at length {n} with holes {holes}.")
  let mut hits := 0
  for l in seedOptions do
    for r in seedOptions do
      let expected := restore (m.map test) l r
      let result := a.solve l r
      unless expected.isSome == result.isSome do
        throw (IO.userError s!"Reachability mismatch at length {n} with holes {holes}.")
      if let some suffix := expected then
        let some ans := result | throw (IO.userError "Missing sparse witness.")
        hits := hits + 1
        for i in List.range (n+2) do
          let (bit,visits) := ans.point i
          unless bit == asColumn l suffix i && visits ≤ a.data.depth do
            throw (IO.userError s!"Inconsistent read at {i} in length {n} with holes {holes}.")
  return hits

private def small : IO Unit := do
  let mut hits := 0
  let mut cases := 0
  for n in List.range 13 do
    for holes in [[],[0],[n,n+1],[n-1,0,n-1,n,0],[4,2,1,1,3,8,7,7,5,11],
        (List.range n).reverse] do
      hits := hits + (← check n holes)
      cases := cases + 1
  IO.println s!"{cases} short sparse masks, {16*cases} endpoint tests and {hits} complete witnesses checked against the suffix solver."

/-- Compare with an independently grouped sequence of five runs. The
    only expanded lists here contain hole indices or bounded probes. -/
private def large : IO Unit := do
  let n := 10^100
  let m := n/2
  let holes := [n-1,m+2,1,n+9,0,1,m,n,m+1,n-1]
  let a := Engine.sparse n holes
  let count := (Engine.chunks n holes).length
  let b := ((((Engine.run false 2).append (Engine.run true (m-2))).append
    (Engine.run false 3)).append (Engine.run true (n-m-4))).append (Engine.run false 1)
  unless a.data.len == n && b.data.len == n && a.data.code == b.data.code &&
      count == 8 && a.data.depth == 3 do
    throw (IO.userError "Large sparse compilation or grouping failed.")
  let zero : Pair := (false,false)
  let some x := a.solve zero zero | throw (IO.userError "Sparse boundary rejected.")
  let some y := b.solve zero zero | throw (IO.userError "Reference boundary rejected.")
  let mut peak := 0
  let mut checked := 0
  for start in [0,m-5,n-10] do
    for offset in List.range 12 do
      let i := start+offset
      let (bit,visits) := x.point i
      unless bit == (y.point i).1 && visits ≤ a.data.depth do
        throw (IO.userError s!"Large query mismatch at {i}.")
      peak := max peak visits
      if i < n && !holes.contains i then
        let triple := x.input 122 i ++ x.input 122 (i+1) ++ x.input 122 (i+2)
        unless FrontStream.span triple == 25 && Dense.Layout.compile triple == 904 do
          throw (IO.userError s!"Retained window failed at {i}.")
        checked := checked + 1
  IO.println s!"10^100 positions, {holes.length} indices, 6 distinct in range. {count} chunks, peak {peak} splits over 36 point comparisons, {checked} physical windows verified."

def main : IO Unit := do
  small
  large
