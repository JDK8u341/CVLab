import CVLab.FrontSixthMaskRepeat
import CVLab.FrontSixthMaskWindow
import CVLab.FrontSixthMaskBalanced

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative.Many.ExactOne.Chain
open ContiguousSeam.CountTransfer (Pair)

private def zero : Pair := (false,false)

private def small : IO Unit := do
  let mut accepted := 0
  let mut reads := 0
  for i in List.finRange 94 do
    let m := Priority.Code.reprMask i
    let a := Engine.balanced (m.map fun b => Engine.run b 1)
    for n in List.range 30 do
      unless Priority.Code.jump i n == Priority.Code.rank (copies m n) do
        throw (IO.userError "Incorrect reduced exponent.")
    for n in [0,1,2,3,4,5,8,17] do
      let x := a.direct n
      let y := a.power n
      let size := n*m.length
      unless x.data.code == y.data.code && x.data.len == size do
        throw (IO.userError "Incorrect length or priority.")
      for l in seedOptions do
        for r in seedOptions do
          let left := x.solve l r
          let right := y.solve l r
          unless left.isSome == right.isSome do throw (IO.userError "Feasibility changed.")
          if let some s := left then
            let some t := right | throw (IO.userError "Lost witness.")
            accepted := accepted+1
            let indices := if size ≤ 10 then List.range (size+2)
              else [0,1,m.length-1,m.length,size/2,size-1,size,size+1]
            for j in indices do
              let u := s.point j
              unless u.1 == (t.point j).1 && u.2 ≤ a.data.depth+2 do
                throw (IO.userError "Direct point read or visit bound failed.")
              reads := reads+1
  IO.println s!"2820 reduced powers, 12032 endpoint tests, {accepted} witnesses, {reads} point comparisons."

private def large : IO Unit := do
  let n := 10^100
  let block := (Engine.run true (n+1)).append (Engine.run false 1)
  let (tree,joins) := block.buildPower n
  let direct := block.direct n
  let nested := (block.direct (n/2)).direct 2
  let r := (false,true)
  let some x := tree.solve zero r | throw (IO.userError "Tree rejected.")
  let some y := direct.solve zero r | throw (IO.userError "Direct repeat rejected.")
  let some w := nested.solve zero r | throw (IO.userError "Nested repeat rejected.")
  let len := n*(n+2)
  let mut a := 0
  let mut b := 0
  let mut placed := 0
  for start in [0,n-2,len/2-3,len-10] do
    let bits := (y.window start 10).map Prod.fst
    unless bits == (x.window start 10).map Prod.fst && bits == (w.window start 10).map Prod.fst do
      throw (IO.userError "Flattening changed a bit.")
    for j in List.range 10 do
      let i := start+j
      a := max a (x.point i).2
      b := max b (y.point i).2
      if i%(n+2) < n+1 then
        let triple := y.triple 122 i
        unless FrontStream.span triple == 25 && Dense.Layout.compile triple == 904 do
          throw (IO.userError "Bad placement.")
        placed := placed+1
  unless (y.point len) == (false,0) && (y.point (len+1)) == (true,0) &&
      b ≤ 3 && direct.data.depth == 3 && nested.data.depth == 5 do
    throw (IO.userError "Budget or direct exit reads failed.")
  IO.println s!"10^100 copies, {len.log2+1}-bit length. {joins} joins versus one repeat node. Peak route decisions {a} versus {b}, {placed} physical triples."

private def remote : IO Unit := do
  let n := 10^10000 + 3
  let block := (Engine.run false 1).append (Engine.run true 1)
  let code := block.data.code
  let p := Priority.Code.period code
  let h := Priority.Code.preperiod code
  let a := block.direct n
  let some s := a.solve zero zero | throw (IO.userError "Large odd power rejected.")
  unless h == 3 && p == 2 && Priority.Code.exponent code n == 3 do
    throw (IO.userError "Unexpected profile for 01.")
  for k in [3,n/2,n-6] do
    for t in List.range 2 do
      unless s.point (2*k+t) == s.point (2*(k+p)+t) do
        throw (IO.userError "Internal periodicity failed.")
    let triple := s.triple 122 (2*k+1)
    unless FrontStream.span triple == 25 && Dense.Layout.compile triple == 904 do
      throw (IO.userError "Period does not replay.")
  IO.println s!"01 repeated 10^10000+3 times, {n.log2+1}-bit exponent. Six periodic reads, three physical checks."

def main : IO Unit := do
  small
  large
  remote
