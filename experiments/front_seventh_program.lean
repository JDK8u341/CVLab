import CVLab.FrontSeventhProgram

open CVLab.FrontSeventh
open CVLab.FrontStream (span)
open Tail (Input)

/-- Materialization is only allowed in this small-case oracle. -/
private def small (e : Recipe) : IO Nat := do
  let literal := e.expand
  let stored := e.compile
  unless stored.length ≤ 6 && span stored == span literal do
    throw (IO.userError "Size/span mismatch")
  let mut calls := 0
  for high in [false,true] do
    for t in ([77,78,79,80,82,106] : List Nat) do
      for off in ([0,1,3,7,8,9] : List Nat) do
        let x := (off : Int)-t
        unless Blocks.jump high stored t x == Blocks.jump high literal t x do
          throw (IO.userError s!"Jump mismatch at {high}, t={t}, off={off}")
        calls := calls+1
  return calls

private def huge (i n : Nat) : IO Nat := do
  let w := 143+8*i
  let t := 78+4*i
  have late : 77 ≤ t := by unfold t; omega
  let atom : Input := [⟨false,1⟩,⟨true,1⟩,⟨false,0⟩,⟨true,w-1⟩,⟨false,8⟩]
  let repeated := Recipe.times (.atom atom) n
  -- The live run in the suffix is built by repetition and crosses an append.
  -- Seven trailing zeros put the pulse one position to the right of the cut.
  let tail := Recipe.append (.times (.atom [⟨true,1⟩]) (w-1))
    (.atom [⟨true,1⟩,⟨false,7⟩])
  let nested := Recipe.append (.times repeated n) tail
  let short := Recipe.times (.atom [⟨false,1⟩,⟨true,w-8⟩,⟨false,8⟩]) n
  unless span repeated.compile == n*(w+9) &&
      span nested.compile == n*n*(w+9)+w+7 &&
      span short.compile == n*(w+1) do
    throw (IO.userError "Huge span mismatch")
  for high in [false,true] do
    unless repeated.jump high t 0 late && nested.jump high t 1 late &&
        !(short.jump high t 0 late) && !(repeated.jump high t 1 late) do
      throw (IO.userError s!"Huge positive/negative control failed: {high}")
  IO.println s!"Huge case: {nested.compile.length} stored blocks; {(toString (span nested.compile)).length} digits of span."
  return 8

def main : IO Unit := do
  let mut calls := 0
  let mut cases := 0
  for m in [0,1,2,7,8,9,10,17] do
    for u in ([[],[⟨false,0⟩],[⟨true,1⟩],[⟨false,1⟩],
        [⟨false,1⟩,⟨true,143⟩,⟨false,8⟩],
        [⟨true,151⟩,⟨false,7⟩],
        [⟨true,1⟩,⟨false,0⟩,⟨true,142⟩,⟨false,8⟩],
        [⟨false,0⟩,⟨true,14⟩,⟨false,1⟩,⟨true,4⟩]] : List Input) do
      let e := Recipe.times (.atom u) m
      let l := Recipe.append (.atom [⟨true,143⟩]) e
      let r := Recipe.append e (.atom [⟨true,1⟩,⟨false,8⟩])
      for test in [e,l,r] do
        calls := calls + (← small test)
        cases := cases+1
  IO.println s!"{cases} expanded recipes; {calls} direct vs compiled point checks."
  let large ← huge (10^100) (10^200)
  IO.println s!"{large} huge checks passed; i=10^100, n=10^200."
