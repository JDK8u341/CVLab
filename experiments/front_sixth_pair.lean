import CVLab.FrontSixthPairInputs

open CVLab CVLab.SharedProgram CVLab.FrontSixth.History
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open Relative Relative.PairMeasure
open Universal (distance forget)
open NaturalGraph (runPlaced runRelative)

private abbrev PairGraph := Program (ActionProgram.Op false 60) [.action,.action] .action

/-- First share x+y between both operands. Then append the original y. -/
private def weighted : PairGraph :=
  .node .concat (.cons .here (.cons (.there .here) .nil))
    (.node .concat (.cons .here (.cons .here .nil))
      (.node .concat (.cons .here (.cons (.there (.there (.there .here))) .nil)) (.ret .here)))

private def padded : PairGraph :=
  weighted.bind (.node (.block false 5) .nil
    (.node .concat (.cons (.there .here) (.cons .here .nil)) (.ret .here)))

private def widths (answer : Option (Nat × Nat)) :=
  answer.map (fun xy => (distance xy.1,distance xy.2))

/-- Validate the two codes and their actual composition, also checking
    literal expansion when the DAG is small. -/
private def check (g : PairGraph) (p : Plan) (a b target : Nat)
    (expected : Option (Nat × Nat)) : IO Unit := do
  let answer := solve? g .nil a b target
  unless plan g .nil == p && answer == p.solve? a b target && widths answer == expected do
    throw (IO.userError s!"For {repr p}, inputs {(a,b)}, target {target}, expected {expected}, got {widths answer}.")
  let raw := synthesize g .nil a b target
  unless raw.map (fun uv => (Dense.Layout.compile uv.1,Dense.Layout.compile uv.2)) == answer do
    throw (IO.userError "Physical synthesis and layout codes disagree.")
  if let some (u,v) := raw then
    unless u.length ≤ 9 && v.length ≤ 9 do throw (IO.userError "Too many replay blocks.")
  if let some (x,y) := answer then
    let placed := runPlaced g (.cons x (.cons y .nil))
    let relative := runRelative g (.cons a (.cons b .nil))
    unless forget x == a && forget y == b && distance placed == target &&
        forget placed == relative && Universal.lift? relative target == some placed do
      throw (IO.userError s!"Incompatible placement at {target}.")
    if g.nodes ≤ 8 then
      let blocks := Graph.expand g (.cons (Dense.Layout.restore x).word.replay
        (.cons (Dense.Layout.restore y).word.replay .nil))
      unless FrontStream.span blocks == target && Dense.Layout.compile blocks == placed &&
          Universal.compile blocks == relative do
        throw (IO.userError s!"Expanded input disagrees at {target}.")

/-- Independent enumeration in lexicographic order. For each target up
    to 96, a least pair if one exists lies in the square [0,96]^2.
    An unused variable can always be set to zero. -/
private def arithmetic : IO Unit := do
  let mut feasible := 0
  for a in [:13] do
    for b in [:13] do
      let mut brute : Array (Option (Nat × Nat)) := Array.replicate 97 none
      for x in [:97] do
        for y in [:97] do
          let t := a*x+b*y
          if t < 97 && brute[t]!.isNone then
            brute := brute.set! t (some (x,y))
      for t in [:97] do
        let got := NonnegativePair.solve? a b t
        unless got == brute[t]! do
          throw (IO.userError s!"Equation {(a,b,t)} expected {brute[t]!}, got {got}.")
        if got.isSome then feasible := feasible+1
  let a := 2^192+1
  let b := 2*a+1
  let x := a+2
  let y := 10^100+7
  unless NonnegativePair.solve? a b (a*x+b*y) == some (x,y) &&
      NonnegativePair.solve? a b (a*b-a-b) == none do
    throw (IO.userError "Large coprime pair regression.")
  IO.println s!"{13*13*97} small equations match enumeration, {feasible} feasible. Large coprime pair and Frobenius gap checked."

private def sharing (z : Nat) : IO Unit := do
  let diagonalGraph := weighted.rename diagonal
  let p : Plan := ⟨0,2,3⟩
  unless weighted.nodes == 3 && weighted.edges == 6 && plan weighted .nil == p &&
      Multiplicity.plan diagonalGraph .nil == ⟨0,5⟩ &&
      runRelative weighted (.cons z (.cons z .nil)) == runRelative diagonalGraph (.cons z .nil) do
    throw (IO.userError "Wrong projection of the diagonal.")
  for target in [39:51] do
    let mut expected := none
    for u in [8:13] do
      for v in [8:13] do
        if expected.isNone && 2*u+3*v == target then expected := some (u,v)
    check weighted p z z target expected
    let joint := Multiplicity.solve? diagonalGraph .nil z target
    let want := if 40 ≤ target && target%5 == 0 then some (target/5) else none
    unless joint.map distance == want do
      throw (IO.userError s!"Wrong diagonal placement at {target}.")
  check padded ⟨5,2,3⟩ z z 47 (some (9,8))
  check padded ⟨5,2,3⟩ z z 46 none
  IO.println "2x+3y and its diagonal 5x checked at widths 39..50. Width 42 permits (9,8) only with independent slots. Padding by five checked."

private def rigid (z : Nat) : IO Unit := do
  let run := Universal.compile [⟨true,7⟩]
  let tip := Universal.compile [⟨true,2⟩,⟨false,1⟩]
  let p : Plan := ⟨0,2,3⟩
  check weighted p run z 40 none
  check weighted p run z 41 (some (7,9))
  check weighted p z run 39 (some (9,7))
  check weighted p z run 40 none
  check weighted p tip run 27 (some (3,7))
  check weighted p tip run 28 none
  check (.ret .here) ⟨0,1,0⟩ z z 12 (some (12,8))
  check (.ret (.there .here)) ⟨0,0,1⟩ z z 12 (some (8,12))
  let literal : PairGraph := .node (.block false 5) .nil (.ret .here)
  check literal ⟨5,0,0⟩ z z 5 (some (8,8))
  check literal ⟨5,0,0⟩ z z 6 none
  IO.println "Rigid run and tip, unused left or right, and constant-output cases checked."

/-- The fixed tail shares the first input's relative code, but has a
    separately prescribed placement of width 19. -/
private def fixedTail (z : Nat) : IO Unit := do
  let g : Program (ActionProgram.Op false 60) [.action,.action,.action] .action :=
    .node .concat (.cons .here (.cons (.there .here) .nil))
      (.node .concat (.cons .here (.cons (.there (.there (.there .here))) .nil)) (.ret .here))
  let b := Universal.compile [⟨false,1⟩,⟨true,7⟩]
  let fixed := Dense.Layout.compile [⟨false,19⟩]
  let some (x,y) := solve? g (.cons fixed .nil) z b 37 | throw (IO.userError "Missing solution with a fixed tail.")
  let placed := runPlaced g (.cons x (.cons y (.cons fixed .nil)))
  let relative := runRelative g (.cons z (.cons b (.cons z .nil)))
  unless z != b && forget fixed == z && distance fixed == 19 &&
      plan g (.cons fixed .nil) == ⟨19,1,1⟩ && forget x == z && forget y == b &&
      (distance x,distance y) == (8,10) && distance placed == 37 &&
      forget placed == relative && solve? g (.cons fixed .nil) z b 34 == none do
    throw (IO.userError "Fixed placement was replaced or merged with a variable.")
  IO.println "Fixed tail kept width 19 while its relative code agrees with the width-8 first slot."

/-- The large test never constructs the expanded word. Check the full
    placed graph and compare with direct powers of its three-node seed. -/
private def huge (z : Nat) : IO Unit := do
  let e := 128
  let scale := 2^e
  let extra := 2^140+11
  let target := scale * (42+3*extra)
  let g := weighted.bind (ActionProgram.double false 60 e)
  let p : Plan := ⟨0,2*scale,3*scale⟩
  check g p z z target (some (9,8+extra))
  check g p z z (target+1) none
  check g p z z (41*scale) none
  let some (x,y) := p.solve? z z target | throw (IO.userError "Missing large pair.")
  let codes := SharedProgram.Env.cons (Value := Graph.Value Nat) (s := .action) x
    (.cons (s := .action) y .nil)
  unless g.nodes == e+3 && g.edges == 2*e+6 &&
      runPlaced g codes == Dense.Layout.power (runPlaced weighted codes) scale do
    throw (IO.userError "Large placement disagrees with the direct power.")
  IO.println s!"{g.nodes} nodes, {g.edges} edges, weights 2 and 3 times 2^{e}, {target.log2+1}-bit target. Checked a witness, a residue failure, and a divisible gap."

def main : IO Unit := do
  let z := Universal.compile [⟨false,8⟩]
  unless Universal.locate z == 8 do throw (IO.userError "Expected a minimal width of eight.")
  arithmetic
  sharing z
  rigid z
  fixedTail z
  huge z
