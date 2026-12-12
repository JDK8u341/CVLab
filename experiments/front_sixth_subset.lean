import CVLab.FrontSixthManyBits

open CVLab CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative.Many Relative.Many.SubsetSum Relative.Universal

/-- A suffix of length seven. Its shortest span is eight, and every
    input identity can choose its own extension of zero or one. -/
private def code (_ : Fin n) : Nat := 93

private def physical (rs : List (Request n)) (x : Fin n → Input) : Bool :=
  rs.all fun r => FrontStream.span (r.expand x) == r.target

/-- A few supplied decisions only. Expected weights are external to
    the reduction and no search over subsets or physical inputs occurs. -/
private def trial (weights : Vector Nat n) (t : Nat) (cases : List (Vector Bool n × Nat)) : IO Unit := do
  let w := fun i : Fin n => weights[i.val]
  let small := total w ≤ 100
  let start ← IO.monoNanosNow
  let saved ← IO.mkRef (instanceFor w t)
  let rs ← saved.get
  let repeated := rs.reverse ++ rs ++ rs.reverse
  let packed ← IO.monoNanosNow
  let kept ← IO.mkRef (core repeated)
  let selected ← kept.get
  let ready ← IO.monoNanosNow
  let r := check w t
  let plan := r.plan
  let cost := ((List.finRange n).map fun i => weightCost (w i)).sum
  let expectedRank := if total w == 0 && t == 0 then n else n+1
  unless rs.length == n+1 && selected.length == expectedRank && r.Γ.length == n+n &&
      r.graph.nodes ≤ 1+cost && r.graph.edges+2 == 2*r.graph.nodes &&
      plan.constant == 0 && r.target == 8*total w+t &&
      (List.finRange n).all (fun i => plan.coeff (Binary.first i) == w i &&
        plan.coeff (Binary.second i) == 0) do
    throw (IO.userError "Invalid weighted program, target, or core.")
  let mut hits := 0
  let mut verifyNs := 0
  let mut buildNs := 0
  for (bits,expected) in cases do
    let b := fun i : Fin n => bits[i.val]
    let p := payload b
    let hit := expected == t
    let begin ← IO.monoNanosNow
    let accepted ← IO.mkRef (verify rs code p)
    let middle ← IO.monoNanosNow
    let built ← IO.mkRef (build? rs code p)
    let stop ← IO.monoNanosNow
    verifyNs := verifyNs + (middle-begin)
    buildNs := buildNs + (stop-middle)
    let witness ← built.get
    unless weight w b == expected && (← accepted.get) == hit && witness.isSome == hit &&
        verify repeated code p == hit && verify selected code p == hit do
      throw (IO.userError s!"Verifier changed weight {expected} against target {t}.")
    let x := inputs 93 b
    unless (List.finRange n).all (fun i => Binary.bits x i == b i &&
        FrontStream.span (x (Binary.first i)) == 8+(b i).toNat &&
        FrontStream.span (x (Binary.second i)) == 8+(!b i).toNat) do
      throw (IO.userError "Failed bit or complement round trip.")
    if small then
      unless physical rs x == hit && physical selected x == hit &&
          physical rs (Binary.assignment 93 b) == hit &&
          FrontStream.span (r.expand x) == 8*total w+expected do
        throw (IO.userError "A small expansion disagreed with the weighted sum.")
    if let some cert := witness then
      hits := hits+1
      unless (List.finRange (n+n)).all (fun i => (cert.decode i).length ≤ 9 &&
          compile (cert.decode i) == code i) &&
          (List.finRange n).all (fun i => Binary.bits cert.decode i == b i) do
        throw (IO.userError "Decoded witness changed the input codes or decisions.")
      if small then
        for row in rs do
          unless lift? (row.relative code) row.target == some (Dense.Layout.compile (row.expand cert.decode)) do
            throw (IO.userError "Restored output disagreed with physical expansion.")
  let label := if small then s!"target {t}" else s!"{t.log2+1}-bit target"
  IO.println s!"n={n}, {label}, {n+n} certificate bits, accepted {hits}/{cases.length}. Weighted graph {r.graph.nodes} nodes, {r.graph.edges} edges. Repeated rows {repeated.length} to {selected.length}."
  if !small then
    IO.println s!"Build diagrams {(packed-start)/1000} us, extract {(ready-packed)/1000} us. For all samples verify {verifyNs/1000} us, build? including re-verification {buildNs/1000} us."

/-- Keep the selected weight correct while corrupting only a complement.
    The weighted equation alone must accept these two payloads. -/
private def corrupted : IO Unit := do
  let w := fun i : Fin 4 => (#v[3,5,3,0] : Vector Nat 4)[i.val]
  let rs := instanceFor w 8
  let kept := core (rs ++ rs.reverse)
  let p := payload (fun i : Fin 4 => decide (i.val < 2))
  for bad in [p.set 4 1,p.set 6 0] do
    let x := materialize code bad
    unless verify [check w 8] code bad && !verify rs code bad && !verify kept code bad &&
        (build? rs code bad).isNone && physical [check w 8] x && !physical rs x do
      throw (IO.userError "A complementary guard failed to reject a malformed bit string.")
  IO.println "Rejected pair sums 18 and 16, both with the correct selected weight."

def main : IO Unit := do
  unless locate 93 == 8 && decide (RightZero 93) do throw (IO.userError "Invalid action code.")
  trial #v[] 0 [(#v[],0)]
  trial #v[] 1 [(#v[],0)]
  trial #v[0,0] 0 [(#v[false,false],0),(#v[true,false],0)]
  trial #v[3,5,3,0] 8 [(#v[true,true,false,false],8),(#v[false,true,true,false],8),
    (#v[true,true,false,true],8),(#v[true,false,true,false],6)]
  trial #v[3,5,3,0] 6 [(#v[true,false,true,false],6),(#v[false,false,true,false],3)]
  trial #v[1,2,4,8] 16 [(#v[true,true,true,true],15)]
  let first := Vector.ofFn (fun i : Fin 16 => decide (i.val < 3))
  let last := Vector.ofFn (fun i : Fin 16 => decide (13 ≤ i.val))
  trial (Vector.replicate 16 3) 9 [(first,9),(last,9),(first.set 3 true,12)]
  corrupted
  let huge := 4*10^100+62
  let other := 2^129+5
  trial #v[huge,other,huge,0] (huge+other) [(#v[true,true,false,false],huge+other),
    (#v[false,true,true,true],huge+other),(#v[true,false,true,false],2*huge)]
