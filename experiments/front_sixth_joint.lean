import CVLab.FrontSixthPairStream

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative Relative.PairMeasure
open FrontStream (span)

private def first (target : Nat) : Request :=
  ⟨[],false,60,.ret .here,.nil,target⟩

private def second (target : Nat) : Request :=
  ⟨[.history],true,91,.ret (.there .here),.cons () .nil,target⟩

private def sum (target : Nat) : Request :=
  ⟨[],true,127,Multiplicity.independent true 127,.nil,target⟩

private def weighted (target : Nat) : Request :=
  ⟨[.response],false,63,
    .node .concat (.cons .here (.cons .here .nil))
      (.node .concat (.cons .here (.cons (.there (.there .here)) .nil)) (.ret .here)),
    .cons () .nil,target⟩

private def padded (target : Nat) : Request :=
  ⟨[.history,.action],true,104,
    .node .concat (.cons .here (.cons (.there (.there (.there .here))) .nil)) (.ret .here),
    .cons () (.cons [⟨false,2⟩,⟨true,3⟩] .nil),target⟩

private def literal (target : Nat) : Request :=
  ⟨[],false,67,.node (.block false 4) .nil (.ret .here),.nil,target⟩

private def satisfies (r : Request) (u v : Input) : Bool :=
  span (Graph.expand r.graph (.cons u (.cons v r.inputs))) == r.target

private def widths (out : Option (Input × Input)) := out.map fun uv => (span uv.1,span uv.2)

private def blocks (out : Option (Input × Input)) :=
  let signature := fun (xs : Input) => xs.map fun x => (x.value,x.length)
  out.map fun uv => (signature uv.1,signature uv.2)

/-- Check the original sparse inputs and literal expansions on both
    sides of each request. The arithmetic rows are never consulted. -/
private def verify (rs : List Request) (a b : Nat) (out : Option (Input × Input))
    (expected : Option (Nat × Nat)) : IO Unit := do
  unless widths out == expected do
    throw (IO.userError s!"Expected spans {expected}, got {widths out}, targets {rs.map Request.target}.")
  if let some (u,v) := out then
    unless u.length ≤ 9 && v.length ≤ 9 && Universal.compile u == a && Universal.compile v == b &&
        rs.all (fun r => satisfies r u v) do
      throw (IO.userError "A common witness failed literal replay.")

private def conflicts (a b : Nat) : IO Unit := do
  let x := first 8
  let y := second 8
  let s := sum 17
  for r in [x,y,s,first 9] do
    unless (joint? [r] a b).isSome do throw (IO.userError "An individual request failed.")
  verify [x,first 9] a b (joint? [x,first 9] a b) none
  for (rs,uv) in [([x,y],(8,8)),([x,s],(8,9)),([y,s],(9,8))] do
    verify rs a b (joint? rs a b) (some uv)
  verify [x,y,s] a b (joint? [x,y,s] a b) none
  let triple := Certificate.stream [y,x,x,s,s]
  unless triple.entries.length == 3 && (triple.query a b).isNone do
    throw (IO.userError "Expected a conflict requiring three different equations.")
  unless ((collect [x,y]).merge (collect [s])).witness? a b |>.isNone do
    throw (IO.userError "A merged conflict was accepted.")
  let equalCodes := [x,second 9,s]
  verify equalCodes a a (joint? equalCodes a a) (some (8,9))
  let compatible := [padded 14,weighted 26,sum 17]
  verify compatible a b (joint? compatible a b) (some (9,8))
  let rigid := Universal.compile [⟨true,7⟩]
  let shared := collect [sum 17,first 9]
  verify [sum 17,first 9] a b (shared.witness? a b) (some (9,8))
  verify [sum 17,first 9] a rigid (shared.witness? a rigid) none
  IO.println "u=8, v=8 and u+v=17 admit (8,8), (8,9), (9,8) pairwise and fail jointly. Separate conflict, equal codes at distinct widths and rigid reuse checked."

/-- The first action is eight dead cells. The second is a dead cell
    followed by seven live cells. Their legal widths both start at eight.
    Every constrained variable in this pool is at most twelve, and any
    unused variable can take its minimal width. -/
private def brute (rs : List Request) : Option (Nat × Nat) := Id.run do
  for u in [8:13] do
    for v in [8:13] do
      if rs.all (fun r => satisfies r [⟨false,u⟩] [⟨false,v-7⟩,⟨true,7⟩]) then
        return some (u,v)
  return none

private def small (a b : Nat) : IO Unit := do
  for w in [8:13] do
    unless Universal.compile [⟨false,w⟩] == a && Universal.compile [⟨false,w-7⟩,⟨true,7⟩] == b do
      throw (IO.userError "A direct enumeration witness changed action.")
  let pool := [first 8,second 8,sum 17,sum 20,padded 14,weighted 26,first 10,literal 4,literal 5]
  let mut lists : List (List Request) := [[]]
  let mut total := 0
  let mut feasible := 0
  for n in [:4] do
    for rs in lists do
      let out := joint? rs a b
      verify rs a b out (brute rs)
      let c := Certificate.stream rs
      let merged := (Certificate.stream (rs.take 1)).merge (Certificate.stream (rs.drop 1))
      unless c.entries.length ≤ 3 && blocks (c.query a b) == blocks out &&
          blocks (merged.query a b) == blocks out && blocks (joint? (core rs) a b) == blocks out do
        throw (IO.userError "Core or merge changed the selected pair.")
      if out.isSome then feasible := feasible+1
      total := total+1
    if n < 3 then lists := lists.flatMap fun rs => pool.map fun r => r::rs
  unless total == 820 do throw (IO.userError "Small sweep is incomplete.")
  IO.println s!"{total} ordered lists of length 0..3 matched direct enumeration, {feasible} feasible."

private def large (a b : Nat) : IO Unit := do
  let u := 2^150+8
  let v := 11
  let left := List.replicate 65536 (padded (u+5))
  let right := List.replicate 65536 (sum (u+v))
  let rs := left ++ right
  let full := collect rs
  let p := collect left
  let q := collect right
  let merged := p.merge q
  let out := joint? rs a b
  unless full == merged && full == q.merge p &&
      blocks out == blocks (merged.witness? a b) && blocks out == blocks ((q.merge p).witness? a b) do
    throw (IO.userError "Streaming and merged results disagree.")
  verify [padded (u+5),sum (u+v)] a b out (some (u,v))
  let bad := second (v+1)
  unless (joint? (bad::rs) a b).isNone && ((merged.push bad.row).witness? a b).isNone do
    throw (IO.userError "One conflicting request was lost.")
  let c := Certificate.reduce left
  let d := Certificate.reduce right
  let good := c.merge d
  let fail := good.push bad
  unless good.entries.length == 2 && fail.entries.length == 3 &&
      blocks (good.query a b) == blocks out && (fail.query a b).isNone do
    throw (IO.userError "Large certificate cardinality or decision failed.")
  let mut short := good
  for _ in [:128] do short := short.merge short
  unless short.entries.length == 2 && blocks (short.query a b) == blocks out do
    throw (IO.userError "Repeated merging lost the original witnesses.")
  IO.println "Large batches retained two requests, three for the conflict, two after 128 merges."
  let mut repeated := merged
  for _ in [:128] do repeated := repeated.merge repeated
  unless blocks out == blocks (repeated.witness? a b) do
    throw (IO.userError "Repeated summary changed the witness.")
  IO.println s!"{rs.length} requests, {u.log2+1}-bit first span, packed target {full.packed.target.log2+1} bits. Both merge orders agree. One conflict rejected. After 128 virtual doublings the packed target has {repeated.packed.target.log2+1} bits."

def main : IO Unit := do
  let a := Universal.compile [⟨false,8⟩]
  let b := Universal.compile [⟨false,1⟩,⟨true,7⟩]
  unless a != b && Universal.locate a == 8 && Universal.locate b == 8 do
    throw (IO.userError "Unexpected seed classes.")
  conflicts a b
  small a b
  large a b
