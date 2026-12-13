import CVLab.FrontSixthMaskWindow
import CVLab.FrontSixthMaskPriorityLoss
import CVLab.FrontSixthMaskLoss
import CVLab.SeamCountWitness

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative.Many.ExactOne.Chain
open ContiguousSeam.CountTransfer (Pair restore asColumn)

private def literal (m : List Bool) : Engine :=
  m.foldl (fun a b => a.append (Engine.run b 1)) (Engine.run false 0)

private def zero : Pair := (false,false)

/-- The existing suffix solver emits an entire witness. Use it only
    on the bounded representative words, never on a long expression. -/
private def reference (m : List Bool) : IO Nat := do
  let a := literal m
  let b := m.foldr (fun b a => (Engine.run b 1).append a) (Engine.run true 0)
  let rank := Priority.Code.rank m
  unless a.data.code == rank && b.data.code == rank do throw (IO.userError "Wrong priority code.")
  unless Loss.reconstruct m.length (table m) (Loss.middleBits (Loss.extraBits m.length) m) == m do
    throw (IO.userError "Lossless mask round trip failed.")
  let mut hits := 0
  for l in seedOptions do
    for r in seedOptions do
      let raw := restore (m.map test) l r
      let left := a.solve l r
      let right := b.solve l r
      unless raw.isSome == left.isSome && raw.isSome == right.isSome do
        throw (IO.userError "Inconsistent endpoint feasibility.")
      if let some suffix := raw then
        hits := hits+1
        let some u := left | throw (IO.userError "Absent left witness.")
        let some v := right | throw (IO.userError "Absent right witness.")
        let xs := (List.range (m.length+2)).map (asColumn l suffix)
        unless (u.window 0 (m.length+2)).map Prod.fst == xs &&
            (v.window 0 (m.length+2)).map Prod.fst == xs do
          throw (IO.userError "Witness differs from direct suffix solver.")
        for i in List.range m.length do
          if m[i]! then
            let t := u.triple 122 i
            unless FrontStream.span t == 25 && Dense.Layout.compile t == 904 do
              throw (IO.userError "Physical replay mismatch.")
  return hits

private def loss : IO Unit := do
  let f := literal [false,false,false,false]
  let g := literal [false,true,false,false]
  let some x := f.solve zero zero | throw (IO.userError "Missing first witness.")
  let some y := g.solve zero zero | throw (IO.userError "Missing second witness.")
  unless f.data.code == g.data.code && !(x.point 3).1 && (y.point 3).1 do
    throw (IO.userError "Conflated canonical outputs.")
  let k := 27
  let s := fun i : Nat => (i*13+4)%7 < 3
  let h := literal (Priority.Code.Loss.family (fun j => decide (s j)) k)
  let some z := h.solve zero zero | throw (IO.userError "Missing family witness.")
  for j in List.range k do
    unless (z.point (3*j+3)).1 == decide (s j) do throw (IO.userError "Lost private bit.")
  IO.println s!"Same code {f.data.code.val}, different bit at position 3. Recovered all {k} family bits."

private def large : IO Unit := do
  let n := 10^100
  let block := (Engine.run true (n+1)).append (Engine.run false 1)
  let (a,cost) := block.buildPower n
  let half := block.power (n/2)
  let b := half.append half
  let r := (false,true)
  let some x := a.solve zero r | throw (IO.userError "Large endpoint rejected.")
  let some y := b.solve zero r | throw (IO.userError "Large regrouping rejected.")
  let len := n*(n+2)
  unless a.data.len == len && b.data.len == len && a.data.code == b.data.code &&
      cost ≤ 2*n.log2 && a.data.depth ≤ 1+cost do
    throw (IO.userError "Incorrect length or doubling budget.")
  let mut peak := 0
  for start in [0,n-2,len/2-3,len-10] do
    let first := x.window start 10
    let second := y.window start 10
    unless first.map Prod.fst == second.map Prod.fst do
      throw (IO.userError "Regrouping changed a bit.")
    for (_,visits) in first do
      peak := max peak visits
      unless visits ≤ a.data.depth do throw (IO.userError "Depth exceeded.")
    for t in List.range 10 do
      let i := start+t
      if i%(n+2) < n+1 then
        let placed := x.triple 122 i
        unless FrontStream.span placed == 25 && Dense.Layout.compile placed == 904 do
          throw (IO.userError "Failed a retained triple near a cut.")
  unless (x.point 0).1 == false && (x.point 1).1 == false &&
      (x.point len).1 == false && (x.point (len+1)).1 == true do
    throw (IO.userError "Inconsistent endpoint bits.")
  IO.println s!"10^100 blocks of 10^100+2 windows, {len.log2+1}-bit length. {cost} joins, depth {a.data.depth}, peak observed {peak} splits in 4 windows of 10, position n took {(x.point n).2}."

def main : IO Unit := do
  let mut hits := 0
  for i in List.finRange 94 do
    let m := Priority.Code.reprMask i
    hits := hits + (← reference m)
  IO.println s!"94 local representatives, 1504 endpoint tests, {hits} witnesses checked against the old solver and placement."
  loss
  large
