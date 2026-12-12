import CVLab.FrontSixthDenseCode
import CVLab.FrontSixthDenseEquiv
import CVLab.FrontSixthTrackCounts
import CVLab.FrontSixthCutWindow
import CVLab.FrontSixthAllAgesGraph

open CVLab CVLab.SharedProgram CVLab.FrontSixth.History
open CVLab.FrontSixth.History.ActionRank CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open CVLab.FrontFifth.History (phaseOf)

private def bitsFor (n : Nat) := if n ≤ 1 then 0 else (n-1).log2+1
private def large := 4*10^100+62

private def checkRank (width n : Nat) (bound : n < Dense.count width) : IO Unit := do
  let w := bitsFor (Dense.countFast width)
  let raw := BitVec.ofNat w n
  let some a := Dense.parse width raw | throw (IO.userError "Rejected a valid rank.")
  let b := Dense.get width ⟨n,bound⟩
  unless a.width == width && a.code.val == b.code.val && (Dense.rank b).val == n &&
      Dense.pack w a == raw && (Dense.rank (encode a.replay)).val == n do
    throw (IO.userError s!"Rank round trip failed at width {width}, rank {n}.")

/-- Enumerate the alphabet only at small transition widths. A separate
    over-wide field tests the invalid boundary even for powers of two. -/
private def checkBoundary : IO Unit := do
  let widths := [0,1,2,6,7,8,110,111,118,119,126,127]
  let mut passed := 0
  let mut rejected := 0
  for width in widths do
    let c := Dense.countFast width
    let w := bitsFor c
    unless c == Dense.count width do throw (IO.userError "Track count mismatch.")
    for i in [:2^w] do
      if ok : i < Dense.count width then
        checkRank width i ok
        passed := passed+1
      else
        unless (Dense.parse width (BitVec.ofNat w i)).isNone do
          throw (IO.userError "Accepted unused rank.")
        rejected := rejected+1
    unless (Dense.parse width (BitVec.ofNat (w+1) c)).isNone do
      throw (IO.userError "Accepted the first index outside the alphabet.")
    rejected := rejected+1
  IO.println s!"Boundaries {widths}, {passed} round trips and {rejected} rejections."

private def reset (width m : Nat) : Input :=
  [⟨false,width-m-2⟩,⟨true,m⟩,⟨false,1⟩,⟨true,1⟩]

private def restored (a : Word) : IO Word := do
  let w := bitsFor (Dense.countFast a.width)
  let some b := Dense.parse a.width (Dense.pack w a) | throw (IO.userError "Own code rejected.")
  unless Dense.equivalent a b && (Dense.rank a).val == (Dense.rank b).val do
    throw (IO.userError "Compressed action changed its slot.")
  return b

private def examples (width : Nat) : List Input :=
  [[⟨true,width⟩],[⟨false,4⟩,⟨true,width-4⟩],
   [⟨true,width-7⟩,⟨false,3⟩,⟨true,4⟩],
   reset width 7,reset width 120,reset width 121,reset width 128,reset width (width-5)]

private def checkSamples (q : BlockProgram high t) (late : 60 ≤ t) (width : Nat) : IO Unit := do
  let blank := q.catalog.compress (.inr ⟨0,none⟩)
  let initial : CompactCode high t := .inl ⟨t-11,by omega⟩
  let bits := List.replicate 8 true ++ [false,true,false,true]
  let mut checks := 0
  let mut observed := 0
  for (input,j) in (examples width).zipIdx do
    let b ← restored (encode input)
    unless b.width == width do throw (IO.userError "Incorrect test span.")
    for code in [blank,initial,.inl ⟨2*t-7,by omega⟩] do
      unless b.apply q late code == q.advance late code input do
        throw (IO.userError s!"Changed action {j}.")
      checks := checks+1
    let out := b.window q late initial bits
    unless out.length == bits.length do throw (IO.userError "Truncated observation.")
    for ((answer,bit),i) in (out.zip bits).zipIdx do
      let prefixBits : Input := (bits.take i).map fun bit => ⟨bit,1⟩
      let code := q.advance late initial (input ++ prefixBits)
      unless answer == readCut q late code bit do
        throw (IO.userError s!"Window {j} missed observation {i}.")
      observed := observed+1
    if j == 0 then
      let expected := if width == t then 4 else 8
      unless (out.filter (fun col => col.1.1.1.1.1)).length == expected do
        throw (IO.userError "All-live threshold mismatch.")
  let name := if high then "HighLife" else "Life"
  let label := if width == large then "335-bit width and age" else s!"width {width}, age {t}"
  IO.println s!"{name}, {label}, {checks} actions and {observed} individual window columns."

private def regression : IO Unit := do
  checkBoundary
  for (width,raw,dense) in [(8000,18,17),(8704,18,18),(large,340,339)] do
    let c := Dense.countFast width
    unless c == Dense.count width && bitsFor (29*width+1) == raw && bitsFor c == dense do
      throw (IO.userError "Unexpected bit budget.")
    for i in [0,1,width-7,width-6,width+21,width+22,width+28,width+29,c/2,c-2,c-1] do
      if ok : i < Dense.count width then checkRank width i ok
      else throw (IO.userError "Rank sample out of bounds.")
    unless (Dense.parse width (BitVec.ofNat dense c)).isNone do
      throw (IO.userError "Accepted first invalid large rank.")
    let label := if width == large then "335-bit width" else s!"width {width}, {c} ranks"
    IO.println s!"{label}, 11 sampled ranks and one rejection. Raw {raw} bits, dense {dense} bits."
  for high in [false,true] do
    for (width,t) in [(8704,62),(large,large)] do
      if late : 60 ≤ t then
        let q ← IO.mkRef (BlockProgram.prepare (t := t) (Compiled.prepare high (phaseOf t)))
        checkSamples (← q.get) late width
      else throw (IO.userError "Invalid target age.")

/-- Check a substitution and a shared graph independently of timing.
    Each doubling has two references to the same previous result. -/
private def graphCheck : IO Unit := do
  let left := encode (reset 8704 120)
  let right := encode (reset 8704 121)
  let other := encode (reset 8704 128)
  let label := (Dense.rank left).val
  unless left.code.val != right.code.val && Dense.equivalent left right &&
      label == (Dense.rank right).val && !Dense.equivalent left other && label != (Dense.rank other).val do
    throw (IO.userError "Unexpected reset equivalence.")
  let graph := ActionProgram.double (Γ := []) false 0 6
  let a := Graph.run graph (.cons left .nil)
  let b := Graph.run graph (.cons right .nil)
  let mut rebuilt ← restored right
  for _ in [:6] do
    rebuilt ← restored (rebuilt.append rebuilt)
  let literal := encode (copies (reset 8704 121) 64)
  unless graph.nodes == 6 && graph.edges == 12 && a.width == 64*8704 &&
      [a,b,rebuilt].all (fun x => Dense.equivalent x literal && (Dense.rank x).val == (Dense.rank literal).val) do
    throw (IO.userError "Shared or serialized doubling disagreed with 64 literal copies.")
  IO.println s!"Raw codes {left.code.val} and {right.code.val} share rank {label}. Six shared nodes, twelve edges and six serialized doublings agree at width {a.width}."

/-- A single batch in the Lean interpreter, excluding sample generation,
    graph construction, catalog setup and window queries. -/
private def timings : IO Unit := do
  for width in [8704,large] do
    let c := Dense.countFast width
    let w := bitsFor c
    let codes ← IO.mkRef ((List.range 256).map fun i => BitVec.ofNat w (i*(c-1)/255))
    let inputs ← codes.get
    let start ← IO.monoNanosNow
    let decoded ← IO.mkRef (inputs.filterMap (Dense.parse width))
    let middle ← IO.monoNanosNow
    let packed ← IO.mkRef ((← decoded.get).map (Dense.pack w))
    let finish ← IO.monoNanosNow
    unless (← packed.get) == inputs do throw (IO.userError "Timing batch did not round trip.")
    IO.println s!"{w}-bit payloads, 256 parses in {(middle-start)/1000} us, 256 packs in {(finish-middle)/1000} us."

def main (args : List String) : IO Unit := do
  if args.any (fun arg => !["check","graph","time"].contains arg) then
    throw (IO.userError "Choose check, graph, time or omit arguments for all three.")
  if args.isEmpty || args.contains "check" then regression
  if args.isEmpty || args.contains "graph" then graphCheck
  if args.isEmpty || args.contains "time" then timings
